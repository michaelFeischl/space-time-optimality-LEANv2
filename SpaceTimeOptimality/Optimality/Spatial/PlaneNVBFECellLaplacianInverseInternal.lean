module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellWeakGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalMassPartitionInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances

/-! Uniform cell and mesh inverse estimates on true conforming planar
finite-element fields, with the physical Sobolev gradient. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem normSqIntegral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) (v : X→E)
    (he : ⇑g=ᵐ[μ] v) : ‖g‖^2=∫ x, ‖v x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq g,L2.inner_def]
  exact integral_congr_ae (he.mono fun x h => (real_inner_self_eq_norm_sq (g x)).trans (congrArg (fun y : E => ‖y‖^2) h))

/-- Every actual spatial vector L² field has exactly its global squared
mass when restricted to and summed over the physical leaf triangles. -/
theorem PlaneNVBMeshV2.vectorMassPartition_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane))) :
    (∑ l : Fin M.val.leafNodes.length, ‖planeNVBSearchCellRestrictLpInternal
      (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get l)) NVBPlane G‖^2)=‖G‖^2 := by
  let v : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := (Lp.memLp G).norm.toLp (fun x => ‖G x‖)
  have hv : (v : NVBPlane → ℝ)=ᵐ[volume.restrict (Ω : Set NVBPlane)] fun x => ‖G x‖ :=
    (Lp.memLp G).norm.coeFn_toLp
  have normv : ‖v‖=‖G‖ := by
    change ‖(Lp.memLp G).norm.toLp (fun x => ‖G x‖)‖=‖G‖
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp G).aestronglyMeasurable,Lp.norm_def]
  have partition := (M.localMassPartition_internal v).trans (congrArg (fun x : ℝ => x^2) normv)
  apply Eq.trans _ partition
  apply Finset.sum_congr rfl
  intro l _
  let n := M.val.leafNodes.get l
  let h := a.searchCellMeasure_le_domain_internal n
  let V := M.cellL2RestrictionInternal n (List.get_mem _ l) v
  let W := planeNVBSearchCellRestrictLpInternal h NVBPlane G
  have e : ∀ᵐ x ∂volume.restrict (a.nodeTriangle n).triangle.closedInterior, ‖W x‖=‖V x‖ := by
    filter_upwards [planeNVBSearchCellRestrictLp_ae_internal h G,
      M.cellL2Restriction_ae_internal n (List.get_mem _ l) v,hv.filter_mono (ae_mono h)] with x hw hs hval
    rw [show W x=G x from hw,show V x=v x from hs,hval,norm_norm]
  change ‖W‖^2=‖V‖^2
  rw [Lp.norm_def W,Lp.norm_def V,eLpNorm_congr_norm_ae (Lp.memLp W).aestronglyMeasurable (Lp.memLp V).aestronglyMeasurable e]

private theorem selectedGradient {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (n : PlaneNVBNode r)
    (hn : n∈M.val.leafNodes) (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle n
    let q := M.cellPolynomialLinear_internal p n hn u
    let g := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q.val
    let G := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane G
    ⇑R =ᵐ[volume.restrict t.triangle.closedInterior] gradient g := by
  intro t q g G R
  have h : R=t.searchGradientMapInternal p.val q := M.searchCellGradient_eq_polynomial_internal p n hn u
  have ae : ⇑(t.searchGradientMapInternal p.val q) =ᵐ[volume.restrict t.triangle.closedInterior]
      TwoDimNVBTriangle.searchCellGradientValueInternal q.val :=
    (t.searchCellGradientValue_memLp_internal q.val).coeFn_toLp
  have coord (x : NVBPlane) : TwoDimNVBTriangle.searchCellGradientValueInternal q.val x=gradient g x :=
    PiLp.ext (fun k => (planeNVBPolynomial_gradient_coord_internal q.val k x).symm)
  rw [h]
  exact ae.trans (.of_forall coord)

private theorem convertCellBound {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (n : PlaneNVBNode r)
    (hn : n∈M.val.leafNodes) (u : planeNVBConformingFESubmoduleInternal p M) (C : ℝ) :
    let t := a.nodeTriangle n
    let K := t.triangle.closedInterior
    let q := M.cellPolynomialLinear_internal p n hn u
    let g := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q.val
    let lap := fun x : NVBPlane => MvPolynomial.eval (fun i => x i) (heatCellCoordinateLaplacianInternal 2 q.val)
    let G := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane G
    volume.real K*(∫ x in K,(lap x)^2) ≤ C*(∫ x in K,‖gradient g x‖^2) →
    volume.real K*‖M.cellCoordinateLaplacianLp_internal p n hn u‖^2 ≤ C*‖R‖^2 := by
  intro t K q g lap G R bound
  let L := M.cellCoordinateLaplacianLp_internal p n hn u
  have hL := normSqIntegral L lap (M.cellCoordinateLaplacianLp_ae_internal p n hn u)
  simp only [Real.norm_eq_abs,sq_abs] at hL
  have hG := normSqIntegral R (gradient g) (selectedGradient M p n hn u)
  exact (congrArg (volume.real K*·) hL).trans_le (bound.trans_eq (congrArg (C*·) hG.symm))

/-- The same constant bounds all actual Laplacian classes by the local
Sobolev gradient energy and their leaf sum by the global V norm. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feCellLaplacianInverse
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (u : planeNVBConformingFESubmoduleInternal p M),
      let G := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
      let mass (i : Fin M.val.leafNodes.length) :=
        let n := M.val.leafNodes.get i
        volume.real (a.nodeTriangle n).triangle.closedInterior *
          ‖M.cellCoordinateLaplacianLp_internal p n (List.get_mem _ i) u‖^2
      (∀ i, mass i ≤ C*‖planeNVBSearchCellRestrictLpInternal
          (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get i)) NVBPlane G‖^2) ∧
        ∑ i,mass i ≤ C*‖u.val‖^2 := by
  let bounds := exists_shape_uniform_polynomialLaplacianInverse p.val σ hσ
  let C := bounds.choose
  apply Exists.intro C
  apply And.intro bounds.choose_spec.1
  intro Ω r a bounded shape M u G mass
  have inv := bounds.choose_spec.2 a shape
  let R (i : Fin M.val.leafNodes.length) := planeNVBSearchCellRestrictLpInternal
    (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get i)) NVBPlane G
  have localBound (i : Fin M.val.leafNodes.length) : mass i ≤ C*‖R i‖^2 := by
    let n := M.val.leafNodes.get i
    have hn : n∈M.val.leafNodes := List.get_mem _ i
    let q := M.cellPolynomialLinear_internal p n hn u
    exact convertCellBound M p n hn u C (inv n q.val ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property))
  apply And.intro localBound
  have eqv : ‖G‖=‖u.val‖ := (spatialH10_norm_eq_gradientNorm ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val).symm
  calc
    ∑ i,mass i ≤ ∑ i,C*‖R i‖^2 := Finset.sum_le_sum fun i _ => localBound i
    _ = C*∑ i,‖R i‖^2 := (Finset.mul_sum ..).symm
    _ = C*‖G‖^2 := congrArg (C*·) (M.vectorMassPartition_internal G)
    _ = _ := by rw [eqv]

/-- The same constant bounds all actual Laplacian classes by the local
Sobolev gradient energy and their leaf sum by the global V norm. -/
theorem PlaneNVBInitialV2.feCellLaplacianInverse_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (u : planeNVBConformingFESubmoduleInternal p M),
      let G := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
      let mass (i : Fin M.val.leafNodes.length) :=
        let n := M.val.leafNodes.get i
        volume.real (a.nodeTriangle n).triangle.closedInterior *
          ‖M.cellCoordinateLaplacianLp_internal p n (List.get_mem _ i) u‖^2
      (∀ i, mass i ≤ C*‖planeNVBSearchCellRestrictLpInternal
          (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get i)) NVBPlane G‖^2) ∧
        ∑ i,mass i ≤ C*‖u.val‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feCellLaplacianInverse p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
