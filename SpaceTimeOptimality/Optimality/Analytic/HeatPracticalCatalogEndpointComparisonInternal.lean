module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentInternal

/-! Practical initial and adjacent endpoint penalties for the actual catalog moments. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem heatPracticalCatalogNode_leftComparison_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (I : {x : ℝ × ℝ // x ∈ C}) :
    let B := fun w => heatTemporalPolynomial_ofCoeffs k.val
      (heatPracticalCatalogNodeDataInternal hC w f hf I).1
    ∀ x : SpatialH10 n Ω,
      (I.val.2-I.val.1) * ‖x-PolynomialModule.eval I.val.1 (B u)‖^2 ≤
      2 * ((I.val.2-I.val.1) * ‖x-PolynomialModule.eval I.val.1 (B v)‖^2) +
      2 * ((k.val : ℝ)+1)^2 * (∫ t in Ioo I.val.1 I.val.2, ‖u t-v t‖^2) := by
  intro B x
  let e := fun w => PolynomialModule.eval I.val.1 (B w)
  have hs : 0 ≤ I.val.2-I.val.1 :=
    sub_nonneg.mpr (hC.node_left_lt_right_internal I.val I.property).le
  have he := heatPracticalCatalogNode_endpointDifference_internal hC u v f hf I I.val.1 (by simp)
  change (I.val.2-I.val.1)*‖e u-e v‖^2 ≤ _ at he
  have ht := norm_sub_le_norm_sub_add_norm_sub x (e v) (e u)
  rw [norm_sub_rev (e v) (e u)] at ht
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hb : ‖x-e u‖^2 ≤ 2*‖x-e v‖^2+2*‖e u-e v‖^2 := by
    nlinarith only [h2,sq_nonneg (‖x-e v‖-‖e u-e v‖)]
  change (I.val.2-I.val.1)*‖x-e u‖^2 ≤ 2*((I.val.2-I.val.1)*‖x-e v‖^2)+_
  linarith only [mul_le_mul_of_nonneg_left hb hs,he]

theorem heatPracticalCatalogNode_interfaceComparison_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (I J : {x : ℝ × ℝ // x ∈ C}) (hIJ : I.val.2 = J.val.1) :
    let B := fun (Q : {x : ℝ × ℝ // x ∈ C}) w => heatTemporalPolynomial_ofCoeffs k.val
      (heatPracticalCatalogNodeDataInternal hC w f hf Q).1
    let s := min (I.val.2-I.val.1) (J.val.2-J.val.1)
    s * ‖PolynomialModule.eval I.val.2 (B I u)-PolynomialModule.eval I.val.2 (B J u)‖^2 ≤
      3 * (s * ‖PolynomialModule.eval I.val.2 (B I v)-PolynomialModule.eval I.val.2 (B J v)‖^2) +
      3 * ((k.val : ℝ)+1)^2 *
        ((∫ t in Ioo I.val.1 I.val.2, ‖u t-v t‖^2) +
         (∫ t in Ioo J.val.1 J.val.2, ‖u t-v t‖^2)) := by
  intro B s
  let e := fun Q w => PolynomialModule.eval I.val.2 (B Q w)
  have hs : 0 ≤ s := le_min
    (sub_nonneg.mpr (hC.node_left_lt_right_internal I.val I.property).le)
    (sub_nonneg.mpr (hC.node_left_lt_right_internal J.val J.property).le)
  have hi := heatPracticalCatalogNode_endpointDifference_internal hC u v f hf I I.val.2 (by simp)
  have hj := heatPracticalCatalogNode_endpointDifference_internal hC u v f hf J I.val.2 (by simp [hIJ])
  have hi' : s*‖e I u-e I v‖^2 ≤ _ :=
    (mul_le_mul_of_nonneg_right (min_le_left (I.val.2-I.val.1) (J.val.2-J.val.1)) (sq_nonneg _)).trans hi
  have hj' : s*‖e J u-e J v‖^2 ≤ _ :=
    (mul_le_mul_of_nonneg_right (min_le_right (I.val.2-I.val.1) (J.val.2-J.val.1)) (sq_nonneg _)).trans hj
  have h1 := norm_sub_le_norm_sub_add_norm_sub (e I u) (e I v) (e J u)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (e I v) (e J v) (e J u)
  rw [norm_sub_rev (e J v) (e J u)] at h2
  have h3 : ‖e I u-e J u‖ ≤ ‖e I u-e I v‖+‖e I v-e J v‖+‖e J u-e J v‖ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hb : ‖e I u-e J u‖^2 ≤ 3*(‖e I u-e I v‖^2+‖e I v-e J v‖^2+‖e J u-e J v‖^2) := by
    nlinarith only [hsq,sq_nonneg (‖e I u-e I v‖-‖e I v-e J v‖),
      sq_nonneg (‖e I v-e J v‖-‖e J u-e J v‖),sq_nonneg (‖e I u-e I v‖-‖e J u-e J v‖)]
  change s*‖e I u-e J u‖^2 ≤ 3*(s*‖e I v-e J v‖^2)+_
  linarith only [mul_le_mul_of_nonneg_left hb hs,hi',hj']

end SpaceTimeOptimality.Optimality
