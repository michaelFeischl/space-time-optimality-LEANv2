module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalMomentEndpointDistanceInternal

/-! Dependence of the practical initial and interface prices on the
global field used for the local time moments. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
variable (hC : TimePartition.IsTimeForestCatalog k P F C) (u v : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)

theorem oneDimPracticalInitialPrice_comparison_internal (x : V) (b : ℝ) (hI : (0,b)∈C) :
    (oneDimPracticalInitialPriceInternal hC u f hf x (0,b):ℝ)≤
      2*(oneDimPracticalInitialPriceInternal hC v f hf x (0,b):ℝ)+
      2*((k.val:ℝ)+1)^2*(∫ t in Ioo 0 b, ‖u t-v t‖^2) := by
  let endpt := fun w => PolynomialModule.eval 0 (heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC w f hf (0,b)).1)
  have hb : 0≤b := (hC.node_left_lt_right_internal (0,b) hI).le
  have he := oneDimPracticalTimeMoment_endpointDifference_internal hC u v f hf 0 b hI 0 (by simp)
  simp only [sub_zero] at he
  change b*‖endpt u-endpt v‖^2≤_ at he
  have ht := norm_sub_le_norm_sub_add_norm_sub x (endpt v) (endpt u)
  rw [norm_sub_rev (endpt v) (endpt u)] at ht
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hs : ‖x-endpt u‖^2≤2*‖x-endpt v‖^2+2*‖endpt u-endpt v‖^2 := by
    nlinarith only [h2,sq_nonneg (‖x-endpt v‖-‖endpt u-endpt v‖)]
  rw [oneDimPracticalInitialPriceInternal_eq hC u f hf x b hI,oneDimPracticalInitialPriceInternal_eq hC v f hf x b hI]
  change b*‖x-endpt u‖^2≤2*(b*‖x-endpt v‖^2)+_
  linarith only [mul_le_mul_of_nonneg_left hs hb,he]

theorem oneDimPracticalInterfacePrice_comparison_internal (a b c : ℝ) (hI : (a,b)∈C) (hJ : (b,c)∈C) :
    (oneDimPracticalInterfacePriceInternal hC u f hf (a,b) (b,c):ℝ)≤
      3*(oneDimPracticalInterfacePriceInternal hC v f hf (a,b) (b,c):ℝ)+
      3*((k.val:ℝ)+1)^2*((∫ t in Ioo a b, ‖u t-v t‖^2)+(∫ t in Ioo b c, ‖u t-v t‖^2)) := by
  let e := fun w I => PolynomialModule.eval b (heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC w f hf I).1)
  let I := (a,b)
  let J := (b,c)
  let m := min (b-a) (c-b)
  have hm : 0≤m := le_min (sub_nonneg.mpr (hC.node_left_lt_right_internal I hI).le)
    (sub_nonneg.mpr (hC.node_left_lt_right_internal J hJ).le)
  have hi := oneDimPracticalTimeMoment_endpointDifference_internal hC u v f hf a b hI b (by simp)
  have hj := oneDimPracticalTimeMoment_endpointDifference_internal hC u v f hf b c hJ b (by simp)
  have hi' : m*‖e u I-e v I‖^2≤_ := (mul_le_mul_of_nonneg_right (min_le_left (b-a) (c-b)) (sq_nonneg _)).trans hi
  have hj' : m*‖e u J-e v J‖^2≤_ := (mul_le_mul_of_nonneg_right (min_le_right (b-a) (c-b)) (sq_nonneg _)).trans hj
  have h1 := norm_sub_le_norm_sub_add_norm_sub (e u I) (e v I) (e u J)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (e v I) (e v J) (e u J)
  rw [norm_sub_rev (e v J) (e u J)] at h2
  have h3 : ‖e u I-e u J‖≤‖e u I-e v I‖+‖e v I-e v J‖+‖e u J-e v J‖ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hs : ‖e u I-e u J‖^2≤3*(‖e u I-e v I‖^2+‖e v I-e v J‖^2+‖e u J-e v J‖^2) := by
    nlinarith only [hsq,sq_nonneg (‖e u I-e v I‖-‖e v I-e v J‖),sq_nonneg (‖e v I-e v J‖-‖e u J-e v J‖),sq_nonneg (‖e u I-e v I‖-‖e u J-e v J‖)]
  rw [oneDimPracticalInterfacePriceInternal_eq hC u f hf a b c hI hJ,oneDimPracticalInterfacePriceInternal_eq hC v f hf a b c hI hJ]
  change m*‖e u I-e u J‖^2≤3*(m*‖e v I-e v J‖^2)+_
  linarith only [mul_le_mul_of_nonneg_left hs hm,hi',hj']

end SpaceTimeOptimality.Optimality
