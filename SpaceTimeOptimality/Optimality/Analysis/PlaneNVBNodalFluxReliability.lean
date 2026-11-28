module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNodalResidualReliability
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBoundMass
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleSmoothGreen
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualPairingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceSumInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SmoothDensity
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestPairingIntegral
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetJumpZeroInternal

/-! The spatial weak residual paired with a smooth Dirichlet test on the
active triangulation, and its coarse-parent trace estimate. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "H₂" => SpatialL2 n₂ Ω

/-- Pairing directed normal jumps with a smooth Dirichlet test counts
every interior flux twice, and every exterior flux is zero. -/
theorem PlaneNVBMeshV2.smooth_flux_pairing (M : Mesh) (p : {d : ℕ // 1≤d})
    (u : planeNVBConformingFESubmoduleInternal p M) (φ : TestFunction Ω ℝ ⊤) :
    let t n := a.nodeTriangle (M.val.leafNodes.get n)
    let q n := (M.cellPolynomialLinear_internal p _ (List.get_mem _ n) u).val
    let μ n i := (μH[1]).restrict ((t n).triangle.faceOpposite i).closedInterior
    (∑ n,planeNVBFacetFluxCellIntegralInternal (t n) (q n) φ) =
      (1/2 : ℝ)* ∑ e : M.directedFacetIndexInternal,∫ x,φ x*M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u x ∂μ e.1 e.2.1 := by
  classical
  intro t q μ
  let N n i := (t n).facetOutwardNormalInternal i
  let v n i (x : NVBPlane) := MvPolynomial.eval (fun l => x l) (planeNVBNormalPolynomialInternal (N n i) (q n))
  let side n i := ∫ x,φ x*v n i x ∂μ n i
  let owner (e : M.directedFacetIndexInternal) := side e.1 e.2.1
  let rev := M.directedFacetReverseInternal
  let flux (e : M.directedFacetIndexInternal) := ∫ x,φ x*M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u x ∂μ e.1 e.2.1
  have both (e : M.directedFacetIndexInternal) : flux e = owner e+owner (rev e) := by
    let n := e.1
    let i := e.2.1
    let k := e.2.2
    let m := k.val.1
    let j := k.val.2
    have same : μ n i=μ m j := congrArg (Measure.restrict (μH[1])) (M.facetNeighbors_intersection_internal n i k.val k.property).2
    have normal : N m j= -N n i := M.facetNeighbors_normals_internal n i k
    have ae := M.facetFluxJump_ae_internal p n i k u
    let left n i := fun x : NVBPlane => φ x*v n i x
    have hi n i : Integrable (left n i) (μ n i) :=
      TwoDimNVBTriangle.integrable_facet_of_continuous (t n) i _ (φ.continuous.mul (TwoDimNVBTriangle.cellBubble_eval_smooth_internal _).continuous)
    change (∫ x,φ x*M.facetFluxJumpInternal p n i k u x ∂μ n i)=(∫ x,left n i x ∂μ n i)+(∫ x,left m j x ∂μ m j)
    rw [←same,←integral_add (hi n i) (same.symm ▸ hi m j)]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    change M.facetFluxJumpInternal p n i k u x=_ at hx
    rw [hx]
    simp only [left,v,normal,planeNVBNormalPolynomial_negNormal_internal,map_neg,
      planeNVBNormalPolynomial_deriv_internal]
    ring
  have regroup (n : Fin M.val.leafNodes.length) (i : Fin 3) : side n i =
      ∑ _ : M.facetNeighborsInternal n i,side n i := by
    by_cases ex : (M.facetNeighborsInternal n i).Nonempty
    · have h := M.facetNeighbors_card_le_one_internal n i
      have pos := Finset.card_pos.mpr ex
      have one : (M.facetNeighborsInternal n i).card=1 := by omega
      simp [one]
    · have h := M.smooth_trace_zero_on_boundary_facet n i ex φ
      have zero : side n i=0 := integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx])
      simp [zero]
  have lhs : (∑ n,planeNVBFacetFluxCellIntegralInternal (t n) (q n) φ) = ∑ e,owner e := by
    rw [M.directedFacet_sum_eq_nested_internal]
    apply Finset.sum_congr rfl
    intro n _
    exact ((t n).smooth_polynomial_green (q n) φ (φ.contDiff.of_le (by simp))).trans (Finset.sum_congr rfl fun i _ => regroup n i)
  have swap : (∑ e,owner (rev e))=∑ e,owner e :=
    Equiv.sum_comp (Function.Involutive.toPerm rev M.directedFacetReverse_involutive_internal) owner
  change _=(1/2 : ℝ)*∑ e,flux e
  rw [lhs]
  simp only [both,Finset.sum_add_distrib,swap]
  ring

/-- Integration by parts for the genuine weak residual: each cell
residual is paired with the physical test, and every directed flux jump
contributes one half of its arclength pairing. -/
theorem PlaneNVBMeshV2.smooth_residual_formula (M : Mesh) (p : {q : ℕ // 1≤q})
    (b : planeNVBConformingFESubmoduleInternal p M) (f d : H₂) (w : SpatialH10 n₂ Ω)
    (φ : TestFunction Ω ℝ ⊤) (smooth : (w.value.val,SpatialH10.gradient n₂ Ω w)=spatialSmoothGraph n₂ Ω φ) :
    let R n := M.facetCellResidualInternal p n b f d
    let μ (e : M.directedFacetIndexInternal) := (μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior
    let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
    L w =
      (∑ n,inner ℝ (R n) (M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val)) -
      (1/2 : ℝ)*∑ e : M.directedFacetIndexInternal,∫ x,φ x*M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b x ∂μ e := by
  intro R μ L
  let η := volume.restrict (Ω : Set NVBPlane)
  let F : Lp ℝ 2 η := f
  let D : Lp ℝ 2 η := d
  let W : Lp ℝ 2 η := w.value.val
  let B : Lp NVBPlane 2 η := SpatialH10.gradient n₂ Ω b.val
  let G : Lp NVBPlane 2 η := SpatialH10.gradient n₂ Ω w
  let term x := (F x-D x)*W x-inner ℝ (B x) (G x)
  let t n := a.nodeTriangle (M.val.leafNodes.get n)
  let q n := (M.cellPolynomialLinear_internal p _ (List.get_mem _ n) b).val
  let K n := (t n).triangle.closedInterior
  let ibp n := planeNVBFacetFluxCellIntegralInternal (t n) (q n) φ
  have iw := ((Lp.memLp F).sub (Lp.memLp D)).integrable_mul (Lp.memLp W)
  have ig := L2.integrable_inner (𝕜:=ℝ) B G
  have total : (∑ n,∫ x in K n,term x)=L w := by
    rw [M.sum_cell_integrals term (iw.sub ig)]
    have weak := planeNVBGlobalResidual_action_eq_integrals_internal Ω f d b.val w
    change L w=(∫ x,F x*W x ∂η)-(∫ x,D x*W x ∂η)-∫ x,inner ℝ (B x) (G x) ∂η at weak
    rw [weak]
    change (∫ x,(F x-D x)*W x-inner ℝ (B x) (G x) ∂η)=_
    simp_rw [sub_mul]
    have hF : Integrable (fun x => F x*W x) η := (Lp.memLp F).integrable_mul (Lp.memLp W)
    have hD : Integrable (fun x => D x*W x) η := (Lp.memLp D).integrable_mul (Lp.memLp W)
    have hFD : Integrable (fun x => F x*W x-D x*W x) η := hF.sub hD
    exact (integral_sub hFD ig).trans (congrArg (fun v => v-∫ x,inner ℝ (B x) (G x) ∂η) (integral_sub hF hD))
  have value : ⇑W =ᵐ[η] φ := by
    change ⇑(show Lp ℝ 2 η from w.value.val) =ᵐ[η] _
    rw [show w.value.val=(spatialSmoothGraph n₂ Ω φ).1 from congrArg Prod.fst smooth]
    exact (φ.continuous.memLp_of_hasCompactSupport (μ:=volume.restrict (Ω : Set NVBPlane)) (p:=2) φ.hasCompactSupport).coeFn_toLp
  have gradientValue : ⇑G =ᵐ[η] gradient φ := by
    change ⇑(show Lp NVBPlane 2 η from SpatialH10.gradient n₂ Ω w) =ᵐ[η] _
    rw [show SpatialH10.gradient n₂ Ω w=(spatialSmoothGraph n₂ Ω φ).2 from congrArg Prod.snd smooth]
    have c : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
    have k : HasCompactSupport (gradient φ) := by
      unfold gradient
      exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    exact (c.memLp_of_hasCompactSupport (μ:=η) (p:=2) k).coeFn_toLp
  have cell n :
      inner ℝ (R n) (M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val) = ibp n + ∫ x in K n,term x := by
    let hμ := a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get n)
    have hand := M.facetResidual_cellBalance_internal p n b f d w φ
      (value.filter_mono (ae_mono hμ)) (gradientValue.filter_mono (ae_mono hμ))
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans hand
    filter_upwards [M.cellL2Restriction_ae_internal _ (List.get_mem _ n) w.value.val,value.filter_mono (ae_mono hμ)] with x h₁ h₂
    change inner ℝ (R n x) (M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val x)=R n x*φ x
    rw [Real.inner_apply,show M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val x=φ x from h₁.trans h₂]
  have jump := M.smooth_flux_pairing p b φ
  change (∑ n,ibp n)=(1/2 : ℝ)*∑ e : M.directedFacetIndexInternal,∫ x,φ x*M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b x ∂μ e at jump
  simp only [cell,Finset.sum_add_distrib,jump,total]
  ring

/-- The inverse-length-weighted trace on the whole interpolation mesh is
bounded by its inverse-area mass and global Sobolev seminorm. -/
theorem planeNVB_shape_smooth_mesh_trace (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ K : ℝ,0<K ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (w : SpatialH10 n₂ Ω)
      (φ : TestFunction Ω ℝ ⊤), (w.value.val,SpatialH10.gradient n₂ Ω w)=spatialSmoothGraph n₂ Ω φ →
      (∑ n : Fin M.val.leafNodes.length,∑ i : Fin 3,
        ((a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal)⁻¹*
        ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior) ≤
        K*((M.fullInvAreaMassNormInternal w.value.val)^2+‖w‖^2) := by
  let c := 3*σ+σ^2
  have p : 0<σ := zero_lt_one.trans_le hσ
  refine ⟨3*c,by dsimp [c];positivity,?_⟩
  intro Ω r a bounded shape M w φ smooth
  let t n := a.nodeTriangle (M.val.leafNodes.get n)
  let A n := volume.real (t n).triangle.closedInterior
  let V n := ∫ x in (t n).triangle.closedInterior,‖gradient φ x‖^2
  let U n := ‖M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val‖^2
  let W : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
  have valae : ⇑W =ᵐ[volume.restrict (Ω : Set NVBPlane)] φ := by
    change ⇑(show Lp ℝ 2 _ from w.value.val)=ᵐ[_] _
    rw [show w.value.val=(spatialSmoothGraph n₂ Ω φ).1 from congrArg Prod.fst smooth]
    exact (φ.continuous.memLp_of_hasCompactSupport (μ:=volume.restrict (Ω : Set NVBPlane)) (p:=2) φ.hasCompactSupport).coeFn_toLp
  have cu n : U n=(∫ x in (t n).triangle.closedInterior,φ x ^2) := by
    change ‖M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val‖^2=_
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.cellL2Restriction_ae_internal _ (List.get_mem _ n) w.value.val,
      valae.filter_mono (ae_mono (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get n)))] with x hc hv
    have rep : M.cellL2RestrictionInternal _ (List.get_mem _ n) w.value.val x=φ x := hc.trans hv
    rw [real_inner_self_eq_norm_sq,rep,Real.norm_eq_abs,sq_abs]
  have ha : (∑ n,(A n)⁻¹*U n)=(M.fullInvAreaMassNormInternal w.value.val)^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun n _ => mul_nonneg
      (inv_nonneg.mpr (t n).area_pos_internal.le) (sq_nonneg _))).symm
  have grad := congrArg Prod.snd smooth
  change SpatialH10.gradient n₂ Ω w=(spatialSmoothGraph n₂ Ω φ).2 at grad
  have cg : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have compact : HasCompactSupport (gradient φ) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hm : MemLp (gradient φ) 2 (volume.restrict (Ω : Set NVBPlane)) := cg.memLp_of_hasCompactSupport compact
  have hv : (∑ n,V n)=‖w‖^2 := by
    calc
      _ = ∫ x in (Ω : Set NVBPlane),‖gradient φ x‖^2 :=
        M.sum_cell_integrals _ ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      _ = ‖(spatialSmoothGraph n₂ Ω φ).2‖^2 := by
        simpa only [real_inner_self_eq_norm_sq] using (spatialSmoothGraph_gradient_inner_eq_integral n₂ Ω φ φ).symm
      _ = ‖w‖^2 := by rw [spatialH10_norm_eq_gradientNorm n₂ Ω w,SpatialH10.gradientNorm,grad]
  have per n i := (t n).smooth_trace_scaled i σ hσ (shape (M.val.leafNodes.get n)) φ (φ.contDiff.of_le (by simp))
  calc
    _ ≤ ∑ n : Fin M.val.leafNodes.length,∑ _ : Fin 3,c*((A n)⁻¹*U n+V n) := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro i _
      rw [cu n]
      exact per n i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
        ←mul_assoc,←Finset.mul_sum,Finset.sum_add_distrib,ha,hv]


/-- Whole-mesh trace estimate on a fixed planar refinement family. -/
theorem PlaneNVBInitialV2.smooth_mesh_trace (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) :
    ∃ K : ℝ,0<K ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (w : SpatialH10 n₂ Ω)
      (φ : TestFunction Ω ℝ ⊤), (w.value.val,SpatialH10.gradient n₂ Ω w)=spatialSmoothGraph n₂ Ω φ →
      (∑ n : Fin M.val.leafNodes.length,∑ i : Fin 3,
        ((a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal)⁻¹*
        ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior) ≤
        K*((M.fullInvAreaMassNormInternal w.value.val)^2+‖w‖^2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := planeNVB_shape_smooth_mesh_trace σ hσ
  exact ⟨C,hC,h a shape⟩


/-- For a finite-element function lifted from the interpolation mesh,
only its coarse interfaces contribute to the directed flux pairing. -/
theorem PlaneNVBMeshV2.nodal_smooth_jump_pairing (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
    PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path → PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {d : ℕ // 1≤d}) (u : planeNVBConformingFESubmoduleInternal p M) (φ : TestFunction Ω ℝ ⊤) :
    let owner := M.fineCell_coarseParentInternal N history
    let U := M.coreFEFineLiftInternal N p history u
    let jump (e : N.directedFacetIndexInternal) := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U
    let size m := (a.nodeTriangle (M.val.leafNodes.get m)).estimatorSizeInternal
    let μ (e : N.directedFacetIndexInternal) := (μH[1]).restrict
      ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior
    |∑ e : N.directedFacetIndexInternal,∫ x,φ x*jump e x ∂μ e| ≤
      Real.sqrt (∑ e : N.directedFacetIndexInternal,size (owner e.1)*‖jump e‖^2) *
      Real.sqrt (∑ m : Fin M.val.leafNodes.length, ∑ i : Fin 3,(size m)⁻¹*∫ x,φ x^2 ∂(μH[1]).restrict
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite i).closedInterior) := by
  classical
  intro owner U jump size μ
  let h (e : N.directedFacetIndexInternal) := size (owner e.1)
  let cross := fun e : N.directedFacetIndexInternal => owner e.1≠owner e.2.2.val.1
  have pos e : 0<h e := Real.sqrt_pos.mpr (a.nodeTriangle (M.val.leafNodes.get (owner e.1))).area_pos_internal
  have ht e : MemLp (φ : NVBPlane→ℝ) 2 (μ e) := by
    let : IsFiniteMeasure (μ e) := ⟨((a.nodeTriangle (N.val.leafNodes.get e.1)).facet_measure_internal e.2.1).2.2.2⟩
    exact φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let V e := (ht e).toLp (φ : NVBPlane→ℝ)
  let f (e : N.directedFacetIndexInternal) := ∫ x,φ x*jump e x ∂μ e
  let J (z : Subtype cross) := Real.sqrt (h z.val)*‖jump z.val‖
  let W (z : Subtype cross) := (Real.sqrt (h z.val))⁻¹*‖V z.val‖
  have zero (e : N.directedFacetIndexInternal) (hn : ¬cross e) : jump e=0 :=
    M.coreFEFineFacetJump_zero_of_sameParent_internal N history p u e.1 e.2.1 e.2.2 (not_ne_iff.mp hn)
  have restrict (b : N.directedFacetIndexInternal→ℝ) (hb : ∀ e,¬cross e → b e=0) :
      (∑ e,b e)=∑ z : Subtype cross,b z.val := by
    have h := Fintype.sum_subtype_add_sum_subtype cross b
    have hh : (∑ z : {e // ¬cross e},b z.val)=0 := Finset.sum_eq_zero (fun z _ => hb z.val z.property)
    rw [hh,add_zero] at h
    exact h.symm
  have fsub : (∑ e,f e)=∑ z : Subtype cross,f z.val := restrict f fun e he => by
    rw [show f e=∫ x,φ x*jump e x ∂μ e from rfl,zero e he]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ e)] with x hx
    exact (congrArg (φ x*·) (show (0 : Lp ℝ 2 (μ e)) x=0 from hx)).trans (mul_zero _)
  have jsub : (∑ z : Subtype cross,(J z)^2)=∑ e : N.directedFacetIndexInternal,h e*‖jump e‖^2 := by
    rw [restrict _ (fun e he => by simp [zero e he])]
    exact Finset.sum_congr rfl fun z _ => by simp only [J,mul_pow,Real.sq_sqrt (pos z.val).le]
  have vsub (e : N.directedFacetIndexInternal) : ‖V e‖^2=∫ x,φ x^2 ∂μ e := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ht e).coeFn_toLp] with x hx
    change inner ℝ (V e x) (V e x)=φ x^2
    simp only [show V e x=φ x from hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have areaSub (z : Subtype cross) : (W z)^2=(h z.val)⁻¹* ∫ x,φ x^2 ∂μ z.val := by
    simp only [W,mul_pow,inv_pow,Real.sq_sqrt (pos z.val).le,vsub]
  have pair (z : Subtype cross) : |f z.val|≤J z*W z := by
    have e : f z.val=inner ℝ (jump z.val) (V z.val) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(ht z.val).coeFn_toLp] with x hx
      change φ x*jump z.val x=inner ℝ (jump z.val x) (V z.val x)
      rw [show V z.val x=φ x from hx,Real.inner_apply,mul_comm]
    rw [e]
    refine (abs_real_inner_le_norm ..).trans_eq ?_
    dsimp only [J,W]
    field_simp [(Real.sqrt_pos.mpr (pos z.val)).ne']
  change |∑ e,f e|≤_
  rw [fsub]
  calc
    _ ≤ ∑ z : Subtype cross,|f z.val| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ z : Subtype cross,J z*W z := Finset.sum_le_sum fun z _ => pair z
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ J W).trans (by
      rw [jsub]
      simp only [areaSub]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (M.nodal_trace_charge_refined N history φ)) (Real.sqrt_nonneg _))


/-- The weak elliptic residual of a finite-element stage is bounded on
arbitrary Dirichlet tests by the volume residuals and physical jumps,
with the inverse area mass on the node's interpolation mesh. -/
theorem planeNVB_shape_nodal_weak_residual_bound (σ : ℝ) (hσ : 1 ≤ σ)
    (p : {d : ℕ // 1≤d}) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ → ∀ (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 n₂ Ω),
      let owner := M.fineCell_coarseParentInternal N history
      let U := M.coreFEFineLiftInternal N p history b
      let R n := N.facetCellResidualInternal p n U f d
      let jump (e : N.directedFacetIndexInternal) := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U
      let h n := (a.nodeTriangle (M.val.leafNodes.get (owner n))).estimatorSizeInternal
      let E := (∑ n,(h n)^2*‖R n‖^2) + ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2
      let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      ∀ w, |L w| ≤ C*Real.sqrt E*(M.fullInvAreaMassNormInternal w.value.val+‖w‖) := by
  obtain ⟨K,pK,tr⟩ := planeNVB_shape_smooth_mesh_trace σ hσ
  refine ⟨1+Real.sqrt K,by positivity,?_⟩
  intro Ω r a bounded shape M N hist b f d owner U R jump h E L w
  let m := fun w : SpatialH10 n₂ Ω => M.fullInvAreaMassNormInternal w.value.val
  let RV := ∑ n,(h n)^2*‖R n‖^2
  let JF := ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2
  have vr : 0≤RV := Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have vj : 0≤JF := Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have rvE : Real.sqrt RV≤Real.sqrt E := Real.sqrt_le_sqrt (le_add_of_nonneg_right vj)
  have jfE : Real.sqrt JF≤Real.sqrt E := Real.sqrt_le_sqrt (le_add_of_nonneg_left vr)
  have cont : Continuous m := by
    let V := spatialH10ValueContinuousInternal n₂ Ω
    change Continuous (fun w => Real.sqrt (∑ n : Fin M.val.leafNodes.length,
      (volume.real (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)⁻¹*
      ‖M.cellL2RestrictionInternal _ (List.get_mem _ n) (V w)‖ ^2))
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (((M.cellL2RestrictionInternal _ (List.get_mem _ n)).continuous.comp V.continuous).norm.pow 2))
  have closed : IsClosed {z : SpatialH10 n₂ Ω | |L z| ≤ (1+Real.sqrt K)*Real.sqrt E*(m z+‖z‖)} :=
    isClosed_le L.continuous.abs (continuous_const.mul (cont.add continuous_norm))
  apply (spatialH10_smoothGraph_dense n₂ Ω).induction (P:=fun z => |L z|≤(1+Real.sqrt K)*Real.sqrt E*(m z+‖z‖)) _ closed w
  intro z hz
  obtain ⟨ψ,hφ⟩ := hz
  let φ : TestFunction Ω ℝ ⊤ := ψ
  let m0 := m z
  let n0 := ‖z‖
  have pm : 0≤m0 := Real.sqrt_nonneg _
  have pn : 0≤n0 := norm_nonneg _
  have vol := M.nodal_volume_pairing N owner (fun n => M.fineCell_coarseParent_contains_internal N hist n) R z.value.val
  have area (n : Fin N.val.leafNodes.length) : (h n)^2 =
      volume.real (a.nodeTriangle (M.val.leafNodes.get (owner n))).triangle.closedInterior :=
    Real.sq_sqrt (a.nodeTriangle (M.val.leafNodes.get (owner n))).area_pos_internal.le
  simp_rw [←area] at vol
  let flux := ∑ e : N.directedFacetIndexInternal,∫ x,φ x*jump e x ∂(μH[1]).restrict
    ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior
  let volumeTerm := ∑ n,inner ℝ (R n) (N.cellL2RestrictionInternal _ (List.get_mem _ n) z.value.val)
  have Vbound : |volumeTerm|≤Real.sqrt E*m0 := vol.trans (mul_le_mul_of_nonneg_right rvE pm)
  have sq : Real.sqrt (m0^2+n0^2) ≤ m0+n0 :=
    (Real.sqrt_le_iff).mpr ⟨add_nonneg pm pn,by nlinarith only [mul_nonneg pm pn]⟩
  have Fbound : |flux|≤Real.sqrt E*(Real.sqrt K*(m0+n0)) := by
    have s := Real.sqrt_le_sqrt (tr a shape M z φ hφ)
    rw [Real.sqrt_mul pK.le] at s
    exact (M.nodal_smooth_jump_pairing N hist p b φ).trans (mul_le_mul jfE
      (s.trans (mul_le_mul_of_nonneg_left sq (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have eq : L z=volumeTerm-(1/2 : ℝ)*flux := N.smooth_residual_formula p U f d z φ hφ
  rw [eq]
  calc
    _ ≤ |volumeTerm| + |(1/2 : ℝ)*flux| := abs_sub ..
    _ ≤ Real.sqrt E*m0+(1/2 : ℝ)*(Real.sqrt E*(Real.sqrt K*(m0+n0))) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      exact add_le_add Vbound (mul_le_mul_of_nonneg_left Fbound (by norm_num))
    _ ≤ _ := by
      change _≤(1+Real.sqrt K)*Real.sqrt E*(m0+n0)
      have ep := Real.sqrt_nonneg E
      have kp := Real.sqrt_nonneg K
      nlinarith only [mul_nonneg ep pn,mul_nonneg (mul_nonneg ep kp) (add_nonneg pm pn)]


/-- Nodal weak residual estimate on the fixed planar family. -/
theorem PlaneNVBInitialV2.nodal_weak_residual_bound (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {d : ℕ // 1≤d}) :
    ∃ C : ℝ,0<C ∧ ∀ (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 n₂ Ω),
      let owner := M.fineCell_coarseParentInternal N history
      let U := M.coreFEFineLiftInternal N p history b
      let R n := N.facetCellResidualInternal p n U f d
      let jump (e : N.directedFacetIndexInternal) := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U
      let h n := (a.nodeTriangle (M.val.leafNodes.get (owner n))).estimatorSizeInternal
      let E := (∑ n,(h n)^2*‖R n‖^2) + ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2
      let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      ∀ w, |L w| ≤ C*Real.sqrt E*(M.fullInvAreaMassNormInternal w.value.val+‖w‖) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := planeNVB_shape_nodal_weak_residual_bound σ hσ p
  exact ⟨C,hC,h a shape⟩


/-- Nodal spatial reliability for the weak Galerkin residual. The outer
coefficient precedes all active and outgoing meshes, data, and FE stages.
The two sums are over the actual active cells and their directed jumps. -/
theorem planeNVB_shape_nodal_galerkin_reliability
    (σ : ℝ) (hσ : 1 ≤ σ) (p : {d : ℕ // 1≤d})
    (G : ℝ) (hG : 0 < G) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      (∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        ∃ J : SpatialH10 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
          ∀ z, M.fullInvDiameterMassNormInternal (z.value.val-(J z).val.value.val)+‖J z‖ ≤ G*‖z‖) →
      ∀ (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 n₂ Ω),
      let owner := M.fineCell_coarseParentInternal N history
      let U := M.coreFEFineLiftInternal N p history b
      let R n := N.facetCellResidualInternal p n U f d
      let jump (e : N.directedFacetIndexInternal) := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U
      let h n := (a.nodeTriangle (M.val.leafNodes.get (owner n))).estimatorSizeInternal
      let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      (∀ z : planeNVBConformingFESubmoduleInternal p M,L z.val=0) →
      ‖L‖^2 ≤ C*( (∑ n,(h n)^2*‖R n‖^2) + ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2) := by
  obtain ⟨D,hD,raw⟩ := planeNVB_shape_nodal_weak_residual_bound σ hσ p
  let B := Real.sqrt σ*G+(1+G)
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨(D*B)^2,sq_pos_of_pos (mul_pos hD hB),?_⟩
  intro Ω r a bounded shape family M N hist b f d owner U R jump h L orth
  let E := (∑ n,(h n)^2*‖R n‖^2) + ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2
  have pos : 0≤E := add_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  obtain ⟨J,est⟩ := family M
  have op : ‖L‖≤(D*B)*Real.sqrt E := by
    apply L.opNorm_le_bound (mul_nonneg (mul_pos hD hB).le (Real.sqrt_nonneg _))
    intro w
    let v := J w
    let err := w-v.val
    have val : err.value.val=w.value.val-v.val.value.val := rfl
    have mass := M.invAreaMassNorm_le_of_shapeBound ⟨σ,hσ⟩ shape err.value.val
    rw [val] at mass
    have approxW := est w
    have st : ‖v.val‖≤G*‖w‖ := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans approxW
    have near := (le_add_of_nonneg_right (norm_nonneg (J w))).trans approxW
    have m : M.fullInvAreaMassNormInternal err.value.val≤Real.sqrt σ*G*‖w‖ :=
      mass.trans ((mul_le_mul_of_nonneg_left near (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)
    have en : ‖err‖≤(1+G)*‖w‖ :=
      calc
        ‖err‖ ≤ ‖w‖+‖v.val‖ := norm_sub_le w v.val
        _ ≤ ‖w‖+G*‖w‖ := add_le_add (le_refl ‖w‖) st
        _ = _ := by ring
    have both : M.fullInvAreaMassNormInternal err.value.val+‖err‖≤B*‖w‖ :=
      (add_le_add m en).trans_eq (by dsimp [B];ring)
    have equiv : L w=L err := by rw [show err=w-v.val from rfl,map_sub,orth,sub_zero]
    rw [equiv,Real.norm_eq_abs]
    exact (raw a shape M N hist b f d err).trans ((mul_le_mul_of_nonneg_left both (mul_nonneg hD.le (Real.sqrt_nonneg E))).trans_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) op 2).trans_eq (by rw [mul_pow,Real.sq_sqrt pos])


/-- The single-node Galerkin inequality on a fixed initial forest. -/
theorem PlaneNVBInitialV2.nodal_galerkin_spatial_reliability
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {d : ℕ // 1≤d})
    (approx : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ,0<C ∧ ∀ (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 n₂ Ω),
      let owner := M.fineCell_coarseParentInternal N history
      let U := M.coreFEFineLiftInternal N p history b
      let R n := N.facetCellResidualInternal p n U f d
      let jump (e : N.directedFacetIndexInternal) := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U
      let h n := (a.nodeTriangle (M.val.leafNodes.get (owner n))).estimatorSizeInternal
      let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      (∀ z : planeNVBConformingFESubmoduleInternal p M,L z.val=0) →
      ‖L‖^2 ≤ C*( (∑ n,(h n)^2*‖R n‖^2) + ∑ e : N.directedFacetIndexInternal,h e.1*‖jump e‖^2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨G,hG,family⟩ := approx
  obtain ⟨C,hC,estimate⟩ := planeNVB_shape_nodal_galerkin_reliability σ hσ p G hG
  refine ⟨C,hC,estimate a shape (fun M => ?_)⟩
  obtain ⟨J,hJ⟩ := family M
  exact ⟨J,fun z => by rw [M.fullInvDiameterMassNorm_eq_internal]; exact hJ z⟩

end SpaceTimeOptimality.Optimality
