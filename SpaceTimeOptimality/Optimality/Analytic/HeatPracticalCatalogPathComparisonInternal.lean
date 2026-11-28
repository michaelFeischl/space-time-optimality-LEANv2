module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogEndpointComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogPriceComparisonInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingTemporalPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! Whole practical temporal-score comparison on genuine catalog tilings. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem heatPracticalCatalogPath_perturbation_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (A : TimePartition T) (hA : ∀ i : Fin A.slabCount, (A.cut i.castSucc,A.cut i.succ) ∈ C)
    (u v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (x : SpatialH10 n Ω) :
    let node := fun i : Fin A.slabCount =>
      (⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩ : {q : ℝ × ℝ // q ∈ C})
    let data := fun (w : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (i : Fin A.slabCount) => heatPracticalCatalogNodeDataInternal hC w f hf (node i)
    let value := fun w (i : Fin A.slabCount) (t : ℝ) =>
      ∑ q : Fin (k.val+1), t^q.val • (data w i).1 q
    let duration : Fin A.slabCount → NNReal := fun i =>
      ⟨A.cut i.succ-A.cut i.castSucc,
        sub_nonneg.mpr (A.cut_strictMono i.castSucc_lt_succ).le⟩
    let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
    let score : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) → NNReal := fun w =>
      duration first * ‖x-value w first 0‖₊^2 +
      (∑ i : Fin A.slabCount, (data w i).2) +
      ∑ i : Fin A.slabCount,
        if hi : i.val+1 < A.slabCount then
          let next : Fin A.slabCount := ⟨i.val+1,hi⟩
          min (duration i) (duration next) *
            ‖value w i (A.cut i.succ)-value w next (A.cut i.succ)‖₊^2
        else 0
    (score u : ℝ) ≤ 3*(score v : ℝ) + (2+8*((k.val : ℝ)+1)^2)*‖u-v‖^2 := by

  classical
  intro node data value duration first score
  let E := fun i : Fin A.slabCount =>
    ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖u t-v t‖^2
  let c : ℝ := ((k.val : ℝ)+1)^2
  have hc : 0 ≤ c := sq_nonneg _
  have hE (i : Fin A.slabCount) : 0 ≤ E i := integral_nonneg fun _ => sq_nonneg _
  have hμ i : volume.restrict (A.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T A i]
    exact heatTimeSlabMeasure_le_global_internal T A i
  have he : (∑ i,E i) = ‖u-v‖^2 := by
    refine Eq.trans ?_ (A.sum_slab_energy_of_ae_internal (u-v) (fun _ t => u t-v t)
      (fun i => (Lp.coeFn_sub u v).filter_mono (ae_mono (hμ i))))
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (A.cut_strictMono i.castSucc_lt_succ).le,
      integral_Ioc_eq_integral_Ioo]
  have eval_eq (w : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (i : Fin A.slabCount) (t : ℝ) :
      PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val (data w i).1) =
        value w i t := heatTemporalPolynomial_ofCoeffs_eval ..
  let initial := fun w => duration first * ‖x-value w first 0‖₊^2
  let localPrice := fun w (i : Fin A.slabCount) => (data w i).2
  let jump := fun w (i : Fin A.slabCount) =>
    if hi : i.val+1 < A.slabCount then
      let next : Fin A.slabCount := ⟨i.val+1,hi⟩
      min (duration i) (duration next) *
        ‖value w i (A.cut i.succ)-value w next (A.cut i.succ)‖₊^2
    else 0
  have hinit : (initial u : ℝ) ≤ 2*(initial v : ℝ)+2*c*E first := by
    have h := heatPracticalCatalogNode_leftComparison_internal hC u v f hf (node first) x
    change (A.cut first.succ-A.cut first.castSucc)*
      ‖x-PolynomialModule.eval (A.cut first.castSucc)
        (heatTemporalPolynomial_ofCoeffs k.val (data u first).1)‖^2 ≤
        2*((A.cut first.succ-A.cut first.castSucc)*
          ‖x-PolynomialModule.eval (A.cut first.castSucc)
            (heatTemporalPolynomial_ofCoeffs k.val (data v first).1)‖^2)+2*c*E first at h
    simp only [eval_eq] at h
    have hz : A.cut first.castSucc = 0 := A.cut_zero
    rw [hz] at h
    simp only [initial, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
    change (A.cut first.succ-A.cut first.castSucc)*‖x-value u first 0‖^2 ≤
      2*((A.cut first.succ-A.cut first.castSucc)*‖x-value v first 0‖^2)+2*c*E first
    simpa only [hz] using h
  have hlocal (i : Fin A.slabCount) :
      (localPrice u i : ℝ) ≤ 2*(localPrice v i : ℝ)+2*E i := by
    have h := heatPracticalCatalogNode_localComparison_internal hC u v f hf (node i)
    change (localPrice u i : ℝ) ≤ 2*E i+2*(localPrice v i : ℝ) at h
    linarith only [h]
  let nextEnergy := fun i : Fin A.slabCount => (A.successor i).elim 0 E
  have hjump (i : Fin A.slabCount) :
      (jump u i : ℝ) ≤ 3*(jump v i : ℝ)+3*c*(E i+nextEnergy i) := by
    by_cases hi : i.val+1 < A.slabCount
    · let j : Fin A.slabCount := ⟨i.val+1,hi⟩
      have hij : (node i).val.2 = (node j).val.1 := rfl
      have h := heatPracticalCatalogNode_interfaceComparison_internal hC u v f hf
        (node i) (node j) hij
      change min (A.cut i.succ-A.cut i.castSucc) (A.cut j.succ-A.cut j.castSucc)*
        ‖PolynomialModule.eval (A.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data u i).1)-
          PolynomialModule.eval (A.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data u j).1)‖^2 ≤
          3*(min (A.cut i.succ-A.cut i.castSucc) (A.cut j.succ-A.cut j.castSucc)*
            ‖PolynomialModule.eval (A.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data v i).1)-
              PolynomialModule.eval (A.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data v j).1)‖^2)+
          3*c*(E i+E j) at h
      simp only [eval_eq] at h
      simp only [jump, hi, dite_true, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_min,
        coe_nnNorm, nextEnergy, TimePartition.successor, Option.elim_some]
      exact h
    · simp only [jump, hi, dite_false, NNReal.coe_zero, mul_zero, zero_add,
        nextEnergy, TimePartition.successor, Option.elim_none, add_zero]
      exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc) (hE i)
  have hsums := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
  have hjumps := Finset.sum_le_sum (s := Finset.univ) fun i _ => hjump i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsums
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hjumps
  have hn : (∑ i,nextEnergy i) ≤ ∑ i,E i := A.sum_successor_energy_le_internal E hE
  have h0 : E first ≤ ∑ i,E i :=
    Finset.single_le_sum (fun i _ => hE i) (Finset.mem_univ first)
  have hscore w : (score w : ℝ) =
      (initial w : ℝ)+(∑ i,(localPrice w i : ℝ))+(∑ i,(jump w i : ℝ)) := by
    simp only [score, initial, localPrice, jump, NNReal.coe_add, NNReal.coe_sum]
  rw [hscore, hscore, ← he]
  change _ ≤ _+(2+8*c)*(∑ i,E i)
  linarith only [hinit, hsums, hjumps, NNReal.coe_nonneg (initial v),
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => NNReal.coe_nonneg (localPrice v i)),
    mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc),
    mul_le_mul_of_nonneg_left h0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc)]

end SpaceTimeOptimality.Optimality
