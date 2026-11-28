module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PriceComparisonInternal

/-! Physical first-budget and failed-previous-budget implications in the
last paragraph of gen:instance. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (p : {t : ℕ // 1≤t}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
local notation "Comp" => ComparisonMeshInternal (Subtype.mk (j+2) (Nat.le_add_left 2 j)) Cg Cr P

theorem bestMeasured_lt_top_iff_internal (adm : P.IsAdmissibleInternal Cg Cr) (C : NNReal) (N : ℕ) :
    P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C N<⊤ ↔ (C:ℝ)*P.prismCount≤N := by
  constructor
  · intro ht
    by_contra! small
    unfold bestMeasuredEstimatorInternal at ht
    rw [P.comparison_empty_of_small_budget_internal _ _ _ C C.property N small,image_empty,sInf_empty] at ht
    exact ht.false
  · intro affordable
    let init : Comp := ⟨P,.refl,adm⟩
    have le : P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C N ≤ P.comparisonEstimatorInternal j Cg Cr p x hx f hf init :=
      sInf_le ⟨init,affordable,rfl⟩
    exact le.trans_lt ENNReal.ofReal_lt_top

theorem measuredComparison_firstBudget_internal (U : Comp) (C : NNReal) (hC : 3<C)
    (size : U.val.prismCount≤3*P.prismCount) :
    P.comparisonEstimatorInternal j Cg Cr p x hx f hf U ≤
      (C:ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C U.val.prismCount := by
  have initpos : 0<(P.prismCount:ℝ) := by exact_mod_cast P.prismCount_pos_internal
  have hs : (U.val.prismCount:ℝ)≤3*P.prismCount := by exact_mod_cast size
  have h : (U.val.prismCount:ℝ)<(C:ℝ)*P.prismCount := hs.trans_lt (mul_lt_mul_of_pos_right (show (3:ℝ)<C from hC) initpos)
  have pos : 0<C := lt_trans (by norm_num) hC
  unfold bestMeasuredEstimatorInternal
  rw [P.comparison_empty_of_small_budget_internal _ Cg Cr C C.property _ h,image_empty,sInf_empty,ENNReal.mul_top (by exact_mod_cast pos.ne')]
  exact le_top

/-- Conditioned on the failure implication from the previous budget,
apply the counting bound to the original measured estimator and every
affordable mesh. The proof of that failure implication belongs to the
price and measured-acceptance estimates. -/
theorem measuredComparison_of_previousFailure_internal (U : Comp) (Λ K C B τ : NNReal)
    (hΛ : 0<Λ) (hK : 0<K) (hC : 0<C) (scale : 6*Λ*K≤C) (hKC : K≤C)
    (size : (U.val.prismCount:NNReal)≤3*Λ*B)
    (accept : P.comparisonEstimatorInternal j Cg Cr p x hx f hf U≤(τ:ENNReal))
    (failed : ∀ Q : Comp,2*K*(Q.val.prismCount:NNReal)≤B →
      (τ:ENNReal)≤(K:ENNReal)*P.comparisonEstimatorInternal j Cg Cr p x hx f hf Q) :
    P.comparisonEstimatorInternal j Cg Cr p x hx f hf U ≤
      (C:ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C U.val.prismCount := by
  have c0 : (C:ENNReal)≠0 := by exact_mod_cast hC.ne'
  apply (ENNReal.div_le_iff' c0 ENNReal.coe_ne_top).mp
  apply le_sInf
  rintro _ ⟨Q,aff,rfl⟩
  have affordable : C*(Q.val.prismCount:NNReal)≤(U.val.prismCount:NNReal) := by exact_mod_cast aff
  have half := priceComparison_competitor_halfBudget_internal (fun R : Comp => R.val.prismCount) U Q Λ K C B hΛ scale size affordable
  apply (ENNReal.div_le_iff' c0 ENNReal.coe_ne_top).mpr
  exact (accept.trans (failed Q half)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKC) (by positivity))

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
