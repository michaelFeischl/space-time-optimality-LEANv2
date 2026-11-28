module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellWeakGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceFixedInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphPoincareNorm
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SmoothDensity
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDiameterWeightedApproximation

/-! Exact partition of the Dirichlet energy into physical closed-triangle
energies, including its classical polynomial expression for conforming fields. -/

public section

open MeasureTheory Filter TopologicalSpace Set Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

theorem gradient_norm_sq_partition [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (u : SpatialH10 n₂ Ω) :
    let G := (show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from u.gradient n₂ Ω)
    ‖u‖^2=∑ i : Fin M.val.leafNodes.length, ∫ x in (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior,‖G x‖^2 := by
  intro G
  rw [spatialH10_norm_eq_gradientNorm]
  change ‖G‖^2=_
  rw [←M.vectorMassPartition_internal G]
  apply Finset.sum_congr rfl
  intro i _
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get i)) NVBPlane G
  change ‖R‖^2=_
  rw [←real_inner_self_eq_norm_sq R,L2.inner_def]
  exact integral_congr_ae ((planeNVBSearchCellRestrictLp_ae_internal
    (a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get i)) G).mono fun x h =>
      (real_inner_self_eq_norm_sq (R x)).trans (congrArg (fun y : NVBPlane => ‖y‖^2) h))

/-- The weak gradient on a physical leaf is the classical gradient of
any degree-bounded representative of that finite element on the leaf. -/
theorem gradient_ae_of_fe_polynomial
    (p : {d : ℕ // 1≤d}) (v : planeNVBConformingFESubmoduleInternal p M) (t : PlaneNVBNode r) (ht : t∈M.val.leafNodes)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val)
    (hq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from v.val.value.val) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior] fun x => MvPolynomial.eval (fun j => x j) q.val) :
    (fun x => (show Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) from v.val.gradient n₂ Ω) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior] gradient (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q.val) := by
  let μ := volume.restrict (Ω : Set NVBPlane)
  let B := a.nodeTriangle t
  let K := B.triangle.closedInterior
  let q' := M.cellPolynomialLinear_internal p t ht v
  let V := (show Lp ℝ 2 μ from v.val.value.val)
  let G := (show Lp NVBPlane 2 μ from v.val.gradient n₂ Ω)
  have eqμ : μ.restrict K = volume.restrict K := by
    rw [Measure.restrict_comm B.triangle.isClosed_closedInterior.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem Ω.isOpen.measurableSet).filter_mono
      (ae_mono (M.leaf_volume_restrict_le_domain_internal t ht)))
  have old : ⇑V =ᵐ[μ.restrict K] fun x => MvPolynomial.eval (fun j => x j) q'.val :=
    Germ.coe_eq.mp (M.cellPolynomialLinear_germ_internal p t ht v).symm
  rw [eqμ] at old
  have e : q'=q := by
    apply B.searchPolynomialMap_injective_internal p.val
    apply Lp.ext
    exact (B.searchPolynomialMap_ae_internal p.val q').trans
      (old.symm.trans (hq.trans (B.searchPolynomialMap_ae_internal p.val q).symm))
  have h := M.searchCellGradient_eq_polynomial_internal p t ht v
  have hr := planeNVBSearchCellRestrictLp_ae_internal (a.searchCellMeasure_le_domain_internal t) G
  rw [h] at hr
  apply hr.symm.trans
  change ⇑(B.searchGradientMapInternal p.val q') =ᵐ[_] _
  rw [e]
  apply (B.searchCellGradientValue_memLp_internal q.val).coeFn_toLp.trans
  apply ae_of_all
  intro x
  ext j
  exact (planeNVBPolynomial_gradient_coord_internal q.val j x).symm

private theorem continuous_weighted_mass {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : Continuous M.fullInvDiameterMassNormInternal := by
  unfold PlaneNVBMeshV2.fullInvDiameterMassNormInternal
  apply Real.continuous_sqrt.comp
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((M.cellL2RestrictionInternal _ (List.get_mem _ i)).continuous.norm.pow 2)

/-- A leafwise weighted approximation and gradient estimate for smooth input
extends to every Dirichlet field by continuity of the given interpolant. -/
theorem bound_of_smooth_leaf_energy [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {d : ℕ // 1≤d})
    (J : SpatialH10 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M)
    (H : ℝ) (hH : 0 ≤ H)
    (estimate : ∀ (w : SpatialH10 n₂ Ω) (φ : SpatialTestFunction n₂ Ω),
      (w.value.val,w.gradient n₂ Ω)=spatialSmoothGraph n₂ Ω φ →
      let f : TestFunction Ω ℝ ⊤ := φ
      let K := fun i : Fin M.val.leafNodes.length => (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
      ∃ q : Fin M.val.leafNodes.length → MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val,
        let P := fun i (x : NVBPlane) => MvPolynomial.eval (fun j => x j) (q i).val
        (∀ i, (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from (J w).val.value.val) x)
          =ᵐ[volume.restrict (K i)] P i) ∧
        (∑ i, ((diam (K i))⁻¹^2 * (∫ x in K i,(f x-P i x)^2) + ∫ x in K i,‖gradient (P i) x‖^2)) ≤
          H*(∑ i,∫ x in K i,‖fderiv ℝ (f : NVBPlane → ℝ) x‖^2)) :
    ∀ w : SpatialH10 n₂ Ω, M.fullInvDiameterMassNormInternal (w.value.val-(J w).val.value.val)+‖J w‖ ≤
      Real.sqrt (2*H)*‖w‖ := by
  let C := Real.sqrt (2*H)
  let V := spatialH10ValueContinuousInternal n₂ Ω
  let E := planeNVBConformingFESubmoduleInternal p M
  let Y := SpatialH10 n₂ Ω
  let μ := volume.restrict (Ω : Set NVBPlane)
  let err := V-(V.comp E.subtypeL).comp J
  have closed : IsClosed {w : Y | M.fullInvDiameterMassNormInternal (err w)+‖J w‖≤C*‖w‖} :=
    isClosed_le (((continuous_weighted_mass M).comp err.continuous).add J.continuous.norm)
      (continuous_const.mul continuous_norm)
  have smooth (w : Y) (φ : SpatialTestFunction n₂ Ω) (hw : (w.value.val,w.gradient n₂ Ω) = spatialSmoothGraph n₂ Ω φ) :
      M.fullInvDiameterMassNormInternal (err w)+‖J w‖≤C*‖w‖ := by
    let f : TestFunction Ω ℝ ⊤ := φ
    let B := fun i : Fin M.val.leafNodes.length => a.nodeTriangle (M.val.leafNodes.get i)
    let K := fun i => (B i).triangle.closedInterior
    let g := fun i => ∫ x in K i,‖fderiv ℝ (f : NVBPlane → ℝ) x‖^2
    obtain ⟨q,polys,total⟩ := estimate w φ hw
    let P := fun i (x : NVBPlane) => MvPolynomial.eval (fun j => x j) (q i).val
    let d i := diam (K i)
    have cf : Continuous (gradient (f : NVBPlane → ℝ)) :=
      (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (f.contDiff.continuous_fderiv (by simp))
    have cs : HasCompactSupport (gradient (f : NVBPlane → ℝ)) :=
      (f.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    have hp : (fun x => (show Lp ℝ 2 μ from w.value.val) x) =ᵐ[μ] f := by
      rw [show w.value.val=(spatialSmoothGraph n₂ Ω φ).1 from congrArg Prod.fst hw]
      exact (f.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) f.hasCompactSupport).coeFn_toLp
    have grad : (fun x => (show Lp NVBPlane 2 μ from w.gradient n₂ Ω) x) =ᵐ[μ] gradient (f : NVBPlane → ℝ) := by
      rw [show w.gradient n₂ Ω=(spatialSmoothGraph n₂ Ω φ).2 from congrArg Prod.snd hw]
      exact (cf.memLp_of_hasCompactSupport (μ:=μ) (p:=2) cs).coeFn_toLp
    have input : ∑ k,g k = ‖w‖^2 := by
      rw [M.gradient_norm_sq_partition]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [grad.filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal _ (List.get_mem _ i)))] with x eq
      rw [eq,gradient,LinearIsometryEquiv.norm_map]
    have output : ‖J w‖^2 = ∑ i, ∫ x in K i,‖gradient (P i) x‖^2 := by
      rw [show ‖J w‖=‖(J w).val‖ from rfl,M.gradient_norm_sq_partition]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      exact (M.gradient_ae_of_fe_polynomial p (J w) _ (List.get_mem _ i) (q i) (polys i)).mono fun _ h => congrArg (fun x => ‖x‖^2) h
    have mass (i) : ‖M.cellL2RestrictionInternal _ (List.get_mem _ i) (err w)‖^2 = ∫ x in K i,(f x - P i x)^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      have global := Lp.coeFn_sub (show Lp ℝ 2 μ from w.value.val) (show Lp ℝ 2 μ from (J w).val.value.val)
      have eq := (M.cellL2Restriction_ae_internal _ (List.get_mem _ i) (err w)).trans
        (global.filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal _ (List.get_mem _ i))))
      filter_upwards [eq,hp.filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal _ (List.get_mem _ i))),polys i] with x e l r
      rw [Real.inner_apply,e,Pi.sub_apply,l,r,sq]
    have mw : (M.fullInvDiameterMassNormInternal (err w))^2 = ∑ i,(d i)⁻¹^2*(∫ x in K i,(f x - P i x)^2) := by
      unfold PlaneNVBMeshV2.fullInvDiameterMassNormInternal
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (_*·) (mass i)
    change (∑ i, ((d i)⁻¹^2*(∫ x in K i,(f x-P i x)^2)+(∫ x in K i, ‖gradient (P i) x‖^2))) ≤ H*∑ i,g i at total
    rw [Finset.sum_add_distrib, ← mw, ← output, input] at total
    let t := M.fullInvDiameterMassNormInternal (err w)
    let b := ‖J w‖
    have sq : (t+b)^2 ≤ (Real.sqrt (2*H)*‖w‖)^2 := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg zero_le_two hH)]
      change t^2+b^2 ≤ H*‖w‖^2 at total
      nlinarith only [total,sq_nonneg (t-b)]
    exact le_of_sq_le_sq sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro w
  change w ∈ {w : Y | M.fullInvDiameterMassNormInternal (err w)+‖J w‖≤C*‖w‖}
  have incl : {u : Y | ∃ φ : SpatialTestFunction n₂ Ω,
      (u.value.val,u.gradient n₂ Ω)=spatialSmoothGraph n₂ Ω φ} ⊆
      {u : Y | M.fullInvDiameterMassNormInternal (err u)+‖J u‖≤C*‖u‖} := by
    rintro u ⟨φ,hφ⟩
    exact smooth u φ hφ
  exact closed.closure_eq ▸ closure_mono incl (spatialH10_smoothGraph_dense n₂ Ω w)

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
