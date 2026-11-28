module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- A zero-mean smooth test on an open interval has a smooth primitive
whose compact support remains in that same interval. -/
theorem heatZeroMeanTestPrimitiveInternal
    (a b : ℝ) (hab : a < b) (q : ℝ → ℝ)
    (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) (hqc : HasCompactSupport q)
    (hqs : tsupport q ⊆ Ioo a b)
    (hzero : (∫ x : ℝ, q x) = 0) :
    ∃ Q : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∀ t : ℝ, Q t = ∫ x in a..t, q x) ∧
      (∀ t : ℝ, deriv Q t = q t) := by
  let Q : ℝ → ℝ := fun t => ∫ x in a..t, q x
  have hqcont : Continuous q := hq.continuous
  have hQderiv (t : ℝ) : deriv Q t = q t := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hqcont.intervalIntegrable a t)
      hqcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hqcont.continuousAt
    exact h.deriv
  have hQdifferentiable : Differentiable ℝ Q :=
    intervalIntegral.differentiable_integral_of_continuous hqcont
  have hQdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) Q := by
    have heq : deriv Q = q := funext hQderiv
    apply contDiff_iff_forall_nat_le.mpr
    intro j hj
    cases j with
    | zero => exact contDiff_zero.mpr hQdifferentiable.continuous
    | succ j =>
      have hqj : ContDiff ℝ (j : ℕ) q := hq.of_le (by simp)
      have hQj : ContDiff ℝ ((j : ℕ) + 1) Q :=
        contDiff_succ_iff_deriv.mpr ⟨hQdifferentiable, by simp, by simpa [heq] using hqj⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hQj
  let k : ℝ := (a + b) / 2
  have hk : k ∈ Ioo a b := by dsimp [k]; constructor <;> linarith
  let K : Set ℝ := tsupport q ∪ {k}
  have hKcomp : IsCompact K := hqc.union isCompact_singleton
  have hKne : K.Nonempty := ⟨k, Or.inr rfl⟩
  have hKU : K ⊆ Ioo a b := by
    intro x hx
    rcases hx with hx | hx
    · exact hqs hx
    · simpa only [mem_singleton_iff] using hx ▸ hk
  obtain ⟨m, hm, hmin⟩ := hKcomp.exists_isMinOn hKne continuous_id.continuousOn
  obtain ⟨M, hM, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_id.continuousOn
  have ham : a < m := (hKU hm).1
  have hMb : M < b := (hKU hM).2
  have hmM : m ≤ M := hmin hM
  have hqleft (x : ℝ) (hx : x < m) : q x = 0 := by
    by_contra hne
    have hxK : x ∈ K := Or.inl (subset_closure (show x ∈ Function.support q from hne))
    exact (not_lt_of_ge (hmin hxK)) hx
  have hqright (x : ℝ) (hx : M < x) : q x = 0 := by
    by_contra hne
    have hxK : x ∈ K := Or.inl (subset_closure (show x ∈ Function.support q from hne))
    exact (not_lt_of_ge (hmax hxK)) hx
  have hzeroLeft (t : ℝ) (ht : t ≤ m) : Q t = 0 := by
    have hqzero : EqOn q (fun _ => 0) (uIoo a t) := by
      intro x hx
      have hxlt : x < m :=
        lt_of_lt_of_le hx.2 (max_le ham.le ht)
      exact hqleft x hxlt
    change (∫ x in a..t, q x) = 0
    rw [intervalIntegral.integral_congr_uIoo hqzero]
    simp
  have hsupport : Function.support q ⊆ Ioc a b := by
    intro x hx
    have hxt : x ∈ tsupport q := subset_closure hx
    exact ⟨(hqs hxt).1, (hqs hxt).2.le⟩
  have htotal : (∫ x in a..b, q x) = 0 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupport]
    exact hzero
  have hzeroMb : (∫ x in M..b, q x) = 0 := by
    have hqzero : EqOn q (fun _ => 0) (uIoo M b) := by
      intro x hx
      have hxlt : M < x :=
        (show x ∈ Ioo M b by simpa only [uIoo_of_le hMb.le] using hx).1
      exact hqright x hxlt
    rw [intervalIntegral.integral_congr_uIoo hqzero]
    simp
  have hzeroaM : (∫ x in a..M, q x) = 0 := by
    have h : (∫ x in a..M, q x) + (∫ x in M..b, q x) =
        ∫ x in a..b, q x := intervalIntegral.integral_add_adjacent_intervals
      (hqcont.intervalIntegrable a M) (hqcont.intervalIntegrable M b)
    rw [hzeroMb, htotal] at h
    simpa using h
  have hzeroRight (t : ℝ) (ht : M ≤ t) : Q t = 0 := by
    have hzeroMt : (∫ x in M..t, q x) = 0 := by
      have hqzero : EqOn q (fun _ => 0) (uIoo M t) := by
        intro x hx
        have hxlt : M < x :=
          (show x ∈ Ioo M t by simpa only [uIoo_of_le ht] using hx).1
        exact hqright x hxlt
      rw [intervalIntegral.integral_congr_uIoo hqzero]
      simp
    have h : (∫ x in a..M, q x) + (∫ x in M..t, q x) =
        ∫ x in a..t, q x := intervalIntegral.integral_add_adjacent_intervals
      (hqcont.intervalIntegrable a M) (hqcont.intervalIntegrable M t)
    rw [hzeroaM, hzeroMt] at h
    simpa only [zero_add] using h.symm
  have hQsupport : Function.support Q ⊆ Icc m M := by
    intro x hx
    by_contra hnot
    have hxcase : x < m ∨ M < x := by
      simpa only [mem_Icc, not_and_or, not_le] using hnot
    have hz : Q x = 0 := hxcase.elim
      (fun h => hzeroLeft x h.le) (fun h => hzeroRight x h.le)
    exact hx hz
  have hQtsupport : tsupport Q ⊆ Ioo a b := by
    have hclosed : tsupport Q ⊆ Icc m M := closure_minimal hQsupport isClosed_Icc
    exact hclosed.trans (fun x hx =>
      ⟨lt_of_lt_of_le ham hx.1, lt_of_le_of_lt hx.2 hMb⟩)
  have hQcompact : HasCompactSupport Q := by
    have hclosed : tsupport Q ⊆ Icc m M := closure_minimal hQsupport isClosed_Icc
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hclosed
  refine ⟨⟨Q, hQdiff, hQcompact, hQtsupport⟩, ?_, ?_⟩
  · intro t
    rfl
  · intro t
    exact hQderiv t

end SpaceTimeOptimality.Optimality
