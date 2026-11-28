module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal

/-! The complementary reduced-mesh projection in the dual norm argument of
the Radau companion paper:551–589. Reverse CFL bounds the diameter of every reduced cell. -/

public section
open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₂ Ω

/-- First-order approximation on all meshes of a forest with a specified coefficient. -/
@[expose] def PlaneNVBFirstOrderApproximation (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {q : ℕ // 1 ≤ q}) (A : ℝ) : Prop :=
  ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (H : ℝ), 0 ≤ H →
    (∀ l : Fin M.val.leafNodes.length,
      Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior ≤ H) →
    ∀ z : V, ∃ v : planeNVBConformingFESubmoduleInternal p M,
      ‖z.value.val-v.val.value.val‖ ≤ A*H*‖z‖

/-- Squaring the first-order mass approximation factor by pivot duality gives
a diameter-squared bound for the complementary mass projection in V*. -/
private theorem massProjectionComplement_dual_bound_with
    (p : {q : ℕ // 1 ≤ q}) {A : ℝ} (hA : 0 < A)
    (near : PlaneNVBFirstOrderApproximation a p A) :
    ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (H : ℝ), 0 ≤ H →
      (∀ l : Fin M.val.leafNodes.length,
        Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior ≤ H) →
      ∀ w : V, ‖spatialGelfandPivotCLMInternal n₂ Ω
        (w.value.val-(M.fullMassProjectorInternal p w.value.val).val.value.val)‖ ≤
          A^2*H^2*‖w‖ := by
  intro M H hH diam
  let P (w : V) := M.fullMassProjectorInternal p w.value.val
  let e (w : V) := w.value.val-(P w).val.value.val
  have orth (w : V) (s : planeNVBConformingFESubmoduleInternal p M) :
      inner ℝ (e w) s.val.value.val = 0 := by
    rw [real_inner_comm]
    exact (inner_sub_right ..).trans (sub_eq_zero.mpr (M.fullMassProjector_pair_internal p _ s).symm)
  have mass (w : V) : ‖e w‖ ≤ A*H*‖w‖ := by
    obtain ⟨b,hb⟩ := near M H hH diam w
    have he : ‖e w‖^2 = inner ℝ (e w) (w.value.val-b.val.value.val) := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (e w) (w.value.val-(P w).val.value.val) = _
      simp only [inner_sub_right,orth,sub_zero]
    have h := he.le.trans (real_inner_le_norm ..)
    by_cases hz : ‖e w‖ = 0
    · rw [hz]
      positivity
    · exact (le_of_mul_le_mul_left (by simpa only [sq] using h)
        ((norm_nonneg _).lt_of_ne (Ne.symm hz))).trans hb
  intro w
  change ‖(show V →L[ℝ] ℝ from spatialGelfandPivotCLMInternal n₂ Ω (e w))‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [spatialGelfandPivotCLMInternal_apply_apply,Real.norm_eq_abs]
  have pairing : inner ℝ (e w) v.value.val = inner ℝ (e w) (e v) := by
    dsimp only [e]
    rw [inner_sub_right,orth,sub_zero]
  rw [pairing]
  exact (abs_real_inner_le_norm ..).trans
    ((mul_le_mul (mass w) (mass v) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Squaring the first-order mass approximation factor by pivot duality gives
a diameter-squared bound for the complementary mass projection in V*. -/
theorem planeNVB_massProjectionComplement_dual_bound
    (p : {q : ℕ // 1 ≤ q}) (approx : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (H : ℝ), 0 ≤ H →
      (∀ l : Fin M.val.leafNodes.length,
        Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior ≤ H) →
      ∀ w : V, ‖spatialGelfandPivotCLMInternal n₂ Ω
        (w.value.val-(M.fullMassProjectorInternal p w.value.val).val.value.val)‖ ≤
          C*H^2*‖w‖ := by
  obtain ⟨A,hA,near⟩ := planeNVBLocalScottZhang_firstOrder_internal a p approx
  exact ⟨A^2,sq_pos_of_pos hA,massProjectionComplement_dual_bound_with p hA near⟩

/-- On each actual slab the reverse-CFL bound cancels the inverse temporal
scale of the derivative. The squared coefficient precedes the horizon and every
admissible mesh, and no ratio of active to outgoing diameters occurs. -/
theorem planeNVB_reducedDerivativeComplement_bound_with
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c})
    {A : ℝ} (hA : 0 < A) (near : PlaneNVBFirstOrderApproximation a p A) :
    ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (Cg : {c : ℝ // 1 ≤ c}),
      Q.IsAdmissibleInternal Cg Cr → ∀ (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount),
      let left := Q.time.cut i.castSucc
      let right := Q.time.cut i.succ
      let hab := Q.time.cut_strictMono i.castSucc_lt_succ
      let U := heatPolynomialModule_evalLp_Ioc_internal left right hab (P.val i)
      let dU := heatPolynomialModule_evalLp_Ioc_internal left right hab (heatPolynomialModuleDerivativeInternal (P.val i))
      let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
      let M := planeNVBReducedSpatialInternal Q.time Q.spatial i
      ‖J.compLp dU - (J.comp (M.localAmbientMassProjectorInternal p)).compLp dU‖^2 ≤ ((A^2*Cr.val)^2*heatTemporalInverseSquaredConstantInternal k.val)*‖U‖^2 := by
  have mass := massProjectionComplement_dual_bound_with p hA near
  intro T Q Cg adm P i left right hab U dU J M
  let τ := Q.time.slabLength i
  let H := Real.sqrt (Cr.val*τ)
  have pos : 0 ≤ Cr.val*τ := mul_nonneg Cr.property.le (Q.time.slabLength_pos i).le
  have diam (l : Fin M.val.leafNodes.length) :
      Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior ≤ H := by
    apply Real.le_sqrt_of_sq_le
    exact adm.2 i _ (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)
  let B := J - J.comp (M.localAmbientMassProjectorInternal p)
  have bounded : ‖B‖ ≤ (A^2*Cr.val)*τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (sq_nonneg A) Cr.property.le) (Q.time.slabLength_pos i).le)
    intro w
    have h := mass M H (Real.sqrt_nonneg _) diam w
    rw [show H^2 = Cr.val*τ from Real.sq_sqrt pos,M.fullMassProjector_energy_agree_internal] at h
    rw [map_sub] at h
    exact h.trans_eq (by ring)
  have identify : J.compLp dU - (J.comp (M.localAmbientMassProjectorInternal p)).compLp dU = B.compLp dU := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (J.compLp dU) ((J.comp (M.localAmbientMassProjectorInternal p)).compLp dU),
      J.coeFn_compLp dU,(J.comp (M.localAmbientMassProjectorInternal p)).coeFn_compLp dU,B.coeFn_compLp dU]
      with t hs hj hp hb
    rw [hs,Pi.sub_apply,hj,hp,hb]
    rfl
  have h := (B.norm_compLp_le dU).trans (mul_le_mul_of_nonneg_right bounded (norm_nonneg _))
  have inv := heatPolynomialModule_derivative_L2_inverse_internal left right hab k.val (P.val i)
    (P.property.1 i)
  rw [identify]
  calc
    _ ≤ ((A^2*Cr.val)*τ*‖dU‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (A^2*Cr.val)^2 * (τ^2*‖dU‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left inv (sq_nonneg (A^2*Cr.val))).trans_eq (mul_assoc ..).symm

/-- On each actual slab the reverse-CFL bound cancels the inverse temporal
scale of the derivative. The squared coefficient precedes the horizon and every
admissible mesh, and no ratio of active to outgoing diameters occurs. -/
theorem planeNVB_reducedDerivativeComplement_bound
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c})
    (approx : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (Cg : {c : ℝ // 1 ≤ c}),
      Q.IsAdmissibleInternal Cg Cr → ∀ (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount),
      let left := Q.time.cut i.castSucc
      let right := Q.time.cut i.succ
      let hab := Q.time.cut_strictMono i.castSucc_lt_succ
      let U := heatPolynomialModule_evalLp_Ioc_internal left right hab (P.val i)
      let dU := heatPolynomialModule_evalLp_Ioc_internal left right hab (heatPolynomialModuleDerivativeInternal (P.val i))
      let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
      let M := planeNVBReducedSpatialInternal Q.time Q.spatial i
      ‖J.compLp dU - (J.comp (M.localAmbientMassProjectorInternal p)).compLp dU‖^2 ≤ K*‖U‖^2 := by
  obtain ⟨A,hA,near⟩ := planeNVBLocalScottZhang_firstOrder_internal a p approx
  exact ⟨(A^2*Cr.val)^2*heatTemporalInverseSquaredConstantInternal k.val,
    mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos hA) Cr.property))
      (heatTemporalInverseSquaredConstantInternal_pos _),
    planeNVB_reducedDerivativeComplement_bound_with p k Cr hA near⟩

end SpaceTimeOptimality.Optimality
