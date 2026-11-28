module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetGreenPatchInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleScalingInternal

/-! Physical signed normal jump identity against the same two-cell
Dirichlet face representative used in the scaled mass estimate. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology NNReal RealInnerProductSpace Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The cell contribution to Green's identity in the physical Euclidean
coordinates. Each integrand is ψ times the corresponding second partial
plus its weak gradient component times the first partial. -/
noncomputable def planeNVBFacetFluxCellIntegralInternal (t : TwoDimNVBTriangle)
    (q : MvPolynomial (Fin 2) ℝ) (ψ : NVBPlane→ℝ) : ℝ :=
  ∑ m : Fin 2,∫ x in t.triangle.closedInterior,
    ψ x * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv m (MvPolynomial.pderiv m q)) +
      MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv m q) * (gradient ψ x) m

private theorem pderiv_coord (q : MvPolynomial (Fin 2) ℝ) (m : Fin 2) (x : NVBPlane) :
    fderiv ℝ (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q) x (EuclideanSpace.single m 1)=
      MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv m q) := by
  let e : NVBPlane := EuclideanSpace.single m 1
  have h := ((TwoDimNVBTriangle.cellBubble_eval_smooth_internal q).differentiable (by simp) x).lineDeriv_eq_fderiv (v:=e)
  rw [←h]
  change deriv (fun s : ℝ => MvPolynomial.eval (fun j => x j+s*e j) q) 0=_
  rw [planeNVBNormalPolynomial_deriv_internal]
  simp [e,planeNVBNormalPolynomialInternal,EuclideanSpace.single]

private theorem edge_integrable (t : TwoDimNVBTriangle) (i : Fin 3) (F : NVBPlane→ℝ) (hF : Continuous F) :
    Integrable F ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) := by
  let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
  let : IsFiniteMeasure μ := ⟨(t.facet_measure_internal i).2.2.2⟩
  obtain ⟨C,hC⟩ := (t.triangle.faceOpposite i).isCompact_closedInterior.exists_bound_of_continuousOn hF.continuousOn
  apply (memLp_one_iff_integrable (μ:=μ)).mp
  exact MemLp.of_bound hF.aestronglyMeasurable C ((ae_restrict_mem (μ:=μH[1]) (t.triangle.faceOpposite i).isClosed_closedInterior.measurableSet).mono hC)

private theorem cell_green (t v : TwoDimNVBTriangle) (i j : Fin 3)
    (hm : range (t.triangle.faceOpposite i).points=range (v.triangle.faceOpposite j).points)
    (hi : t.triangle.closedInterior∩v.triangle.closedInterior=(t.triangle.faceOpposite i).closedInterior)
    {D : Opens NVBPlane} (φ : ℕ→TestFunction D ℝ ⊤) (ψ : NVBPlane→ℝ) (hψ : Continuous ψ)
    (hs : ∀ n,tsupport (φ n)⊆interior (t.triangle.closedInterior∪v.triangle.closedInterior))
    {A : ℝ} {K : ℝ≥0} (ha : ∀ n x,‖φ n x‖≤A) (hk : ∀ n,LipschitzWith K (φ n))
    (hl : ∀ᵐ x ∂volume,∀ᶠ n : ℕ in atTop,⇑(φ n)=ᶠ[𝓝 x] ψ)
    (q : MvPolynomial (Fin 2) ℝ) :
    let N := t.facetOutwardNormalInternal i
    let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
    planeNVBFacetFluxCellIntegralInternal t q ψ = ∫ x,ψ x*MvPolynomial.eval (fun j => x j) (planeNVBNormalPolynomialInternal N q) ∂μ := by
  intro N μ
  let F (m : Fin 2) (x : NVBPlane) := MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv m q)
  have fc (m : Fin 2) : ContDiff ℝ 1 (F m) := (TwoDimNVBTriangle.cellBubble_eval_smooth_internal _).of_le (by simp)
  have hd (m : Fin 2) (x : NVBPlane) : fderiv ℝ ψ x (EuclideanSpace.single m 1)=(gradient ψ x) m := by
    rw [←inner_gradient_left,EuclideanSpace.inner_single_right]
    simp
  have hi' (m : Fin 2) :
      (∫ x in t.triangle.closedInterior,ψ x*MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv m (MvPolynomial.pderiv m q))+
        F m x*(gradient ψ x) m) = ∫ x,ψ x*(N m*F m x) ∂μ := by
    have h := t.facetFlux_approxScalar_internal v i j hm hi φ ψ hψ hs ha hk hl (F m) (fc m) (EuclideanSpace.single m 1)
    have hf (x : NVBPlane) : fderiv ℝ (F m) x (EuclideanSpace.single m 1)=_ := pderiv_coord _ m x
    simp only [hf,hd,EuclideanSpace.inner_single_right,one_mul] at h
    have he (x : NVBPlane) : ψ x*(N m*F m x)=N m*(ψ x*F m x) := by ring
    simp_rw [he]
    rw [integral_const_mul]
    simpa only [RCLike.conj_to_real] using h
  change (∑ m : Fin 2,_) = _
  rw [Finset.sum_congr rfl (fun m _ => hi' m)]
  simp_rw [planeNVBNormalPolynomial_eval_internal,Finset.mul_sum]
  exact (integral_finsetSum _ (fun m _ => edge_integrable t i _ (hψ.mul (continuous_const.mul (fc m).continuous)))).symm

/-- The outward convention is first owner minus second owner in the
first normal. This identity holds for every continuous face-bubble
representative with the two already-constructed weighted extensions.
In particular it applies directly to the scaled Dirichlet witness. -/
theorem PlaneNVBMeshV2.facetFluxJump_IBP_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {d : ℕ // 1≤d}) (n : Fin M.val.leafNodes.length) (i : Fin 3) (k : M.facetNeighborsInternal n i)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let μ := (μH[1]).restrict edge.closedInterior
    let qt := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u).val
    let qv := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u).val
    let jump := M.facetFluxJumpInternal p n i k u
    ∀ (P : ℝ[X]) (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P) (ψ : NVBPlane→ℝ), Continuous ψ →
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior →
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior →
      EqOn ψ 0 (t.triangle.closedInterior∪v.triangle.closedInterior)ᶜ →
      (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal t qt ψ + planeNVBFacetFluxCellIntegralInternal v qv ψ := by
  intro t v edge μ qt qv jump P left right ψ hψ ht hv ho
  obtain ⟨φ,A,K,hs,ha,hk,hl⟩ := M.facetBubble_smoothPatch_internal n i k P left right ψ ht hv ho
  let j := k.val.2
  let N := t.facetOutwardNormalInternal i
  have hm := ((M.facetNeighbors_mem_internal n i k.val).mp k.property).2
  have hI := M.facetNeighbors_intersection_internal n i k.val k.property
  have e₁ := cell_green t v i j hm hI.1 φ ψ hψ hs ha hk hl qt
  have hv' : v.triangle.closedInterior∩t.triangle.closedInterior=(v.triangle.faceOpposite j).closedInterior :=
    (inter_comm ..).trans (hI.1.trans hI.2)
  have e₂ := cell_green v t j i hm.symm hv' φ ψ hψ (fun n => (union_comm ..) ▸ hs n) ha hk hl qv
  let Ft (q : MvPolynomial (Fin 2) ℝ) := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (planeNVBNormalPolynomialInternal N q)
  have hc q : Continuous (Ft q) := (TwoDimNVBTriangle.cellBubble_eval_smooth_internal _).continuous
  have h₁ : planeNVBFacetFluxCellIntegralInternal t qt ψ = ∫ x,ψ x*Ft qt x ∂μ := e₁
  have h₂ : planeNVBFacetFluxCellIntegralInternal v qv ψ = -(∫ x,ψ x*Ft qv x ∂μ) := by
    change _=∫ x,ψ x*MvPolynomial.eval (fun j => x j) (planeNVBNormalPolynomialInternal (v.facetOutwardNormalInternal j) qv)
      ∂(μH[1]).restrict (v.triangle.faceOpposite j).closedInterior at e₂
    have en : v.facetOutwardNormalInternal j= -N := M.facetNeighbors_normals_internal n i k
    have es : (v.triangle.faceOpposite j).closedInterior=edge.closedInterior := hI.2.symm
    simp only [en,es,planeNVBNormalPolynomial_negNormal_internal,map_neg,mul_neg,integral_neg] at e₂
    exact e₂
  have hJ : ⇑jump =ᵐ[μ] fun x => Ft qt x-Ft qv x := by
    filter_upwards [M.facetFluxJump_ae_internal p n i k u] with x hx
    simpa only [planeNVBNormalPolynomial_deriv_internal] using hx
  rw [h₁,h₂,←sub_eq_add_neg]
  have hit : Integrable (fun x => ψ x * Ft qt x) μ := edge_integrable t i _ (hψ.mul (hc qt))
  have hiv : Integrable (fun x => ψ x * Ft qv x) μ := edge_integrable t i _ (hψ.mul (hc qv))
  refine Eq.trans ?_ (integral_sub hit hiv)
  exact integral_congr_ae (hJ.mono fun x hx => by dsimp only; rw [hx]; ring)


/-- The signed two-cell identity, positive lower edge pairing and both
Dirichlet scaling estimates hold for one physical representative. The
constant is fixed before the actual mesh, facet and finite-element data. -/
theorem exists_shape_uniform_facetFluxJump_signedScaling (p : {d : ℕ // 1≤d}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let patch := t.triangle.closedInterior∪v.triangle.closedInterior
      let h := Real.sqrt (volume.real t.triangle.closedInterior)
      let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
      let qt := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u).val
      let qv := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u).val
      let jump := M.facetFluxJumpInternal p n i k u
      ∃ ψ : NVBPlane→ℝ, Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal t qt ψ+planeNVBFacetFluxCellIntegralInternal v qv ψ ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ (∫ x,jump x*ψ x ∂μ) ∧
        ∀ D : Opens NVBPlane,(D=Ω ∨ D=⟨interior patch,isOpen_interior⟩) →
          ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
            (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
            w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
            (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
            (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ) ∧
            ‖value‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2 ≤ C*‖jump‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_scaling p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a hb hshape
  specialize h a hshape
  intro M n i k u t v patch hh μ qt qv jump
  obtain ⟨P,left,right,ψ,_,hc,hs,ho,ht,hv,_,hp,hD⟩ := h M n i k u
  exact ⟨ψ,hc,hs,ho,M.facetFluxJump_IBP_internal p n i k u P left right ψ hc ht hv ho,hp,hD⟩

theorem PlaneNVBInitialV2.facetFluxJump_h10_signedScaling_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {d : ℕ // 1≤d}) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let patch := t.triangle.closedInterior∪v.triangle.closedInterior
      let h := Real.sqrt (volume.real t.triangle.closedInterior)
      let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
      let qt := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u).val
      let qv := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u).val
      let jump := M.facetFluxJumpInternal p n i k u
      ∃ ψ : NVBPlane→ℝ, Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal t qt ψ+planeNVBFacetFluxCellIntegralInternal v qv ψ ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ (∫ x,jump x*ψ x ∂μ) ∧
        ∀ D : Opens NVBPlane,(D=Ω ∨ D=⟨interior patch,isOpen_interior⟩) →
          ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
            (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
            w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
            (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
            (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ) ∧
            ‖value‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2 ≤ C*‖jump‖^2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_signedScaling p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
