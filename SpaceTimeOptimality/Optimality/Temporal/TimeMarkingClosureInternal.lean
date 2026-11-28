module

public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import SpaceTimeOptimality.Optimality.Semantics.TemporalSubdivisionCount
import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Basic
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The forward closure of requested time refinements in the nested algorithm.
It concerns the planned child lengths at each old interface. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
  (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c})

/-- An old interface forces refinement of its right slab if subdividing only
the left slab would violate the one-sided grading bound. -/
@[expose] def forcesSuccessorInternal (i j : Fin P.slabCount) : Prop :=
  P.successor i = some j ∧ Cgrad.val * P.slabLength i <
    (temporalSubdivisionCount k : ℝ) * P.slabLength j

/-- The least finite set obtained by adding forced successors to the initial
time marks. Every member has a finite forcing path from an initial mark. -/
noncomputable def closedTimeMarksInternal (M : Finset (Fin P.slabCount)) :
    Finset (Fin P.slabCount) := by
  classical
  exact Finset.univ.filter fun j => ∃ i ∈ M,
    Relation.ReflTransGen (P.forcesSuccessorInternal k Cgrad) i j

theorem closedTimeMarksInternal_spec (M : Finset (Fin P.slabCount)) :
    let S := P.closedTimeMarksInternal k Cgrad M
    M ⊆ S ∧
    (∀ i ∈ S, ∀ j, P.forcesSuccessorInternal k Cgrad i j → j ∈ S) ∧
    ∀ S' : Finset (Fin P.slabCount), M ⊆ S' →
      (∀ i ∈ S', ∀ j, P.forcesSuccessorInternal k Cgrad i j → j ∈ S') → S ⊆ S' := by
  classical
  intro S
  have hmem (j : Fin P.slabCount) :
      j ∈ S ↔ ∃ i ∈ M, Relation.ReflTransGen (P.forcesSuccessorInternal k Cgrad) i j := by
    simp only [S, closedTimeMarksInternal, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i hi => (hmem i).2 ⟨i, hi, .refl⟩, ?_, ?_⟩
  · intro i hi j hstep
    obtain ⟨r, hr, hpath⟩ := (hmem i).1 hi
    exact (hmem j).2 ⟨r, hr, hpath.tail hstep⟩
  · intro S' hmark hclosed j hj
    obtain ⟨i, hi, hpath⟩ := (hmem j).1 hj
    clear hj
    induction hpath with
    | refl => exact hmark hi
    | tail _ hstep ih => exact hclosed _ ih _ hstep

/-- On an initially forward-graded partition, a proposed set of time
subdivisions is closed under precisely the source forcing rule if and only
if the child lengths satisfy forward grading across every old interface. -/
theorem plannedLengths_graded_iff_closed_internal
    (hgrad : P.IsForwardGraded Cgrad) (S : Finset (Fin P.slabCount)) :
    let len := fun i => if i ∈ S then P.slabLength i / (temporalSubdivisionCount k : ℝ)
      else P.slabLength i
    (∀ i j, P.successor i = some j → len j ≤ Cgrad.val * len i) ↔
      ∀ i ∈ S, ∀ j, P.forcesSuccessorInternal k Cgrad i j → j ∈ S := by
  intro len
  let m : ℝ := temporalSubdivisionCount k
  have hm : 1 ≤ m := by
    have hn : 2 ≤ temporalSubdivisionCount k := le_max_left _ _
    dsimp [m]
    exact_mod_cast (show 1 ≤ temporalSubdivisionCount k from le_trans (by decide) hn)
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hiPos (i : Fin P.slabCount) := P.slabLength_pos i
  constructor
  · intro h i hi j hj
    by_contra hnot
    have H := h i j hj.1
    change (if j ∈ S then P.slabLength j / m else P.slabLength j) ≤
      Cgrad.val * (if i ∈ S then P.slabLength i / m else P.slabLength i) at H
    rw [ite_eq_right hnot, ite_eq_left hi, ← mul_div_assoc, le_div_iff₀ hm0] at H
    exact (not_lt_of_ge (by simpa only [mul_comm] using H)) hj.2
  · intro h i j hsucc
    have hg := hgrad i j hsucc
    change (if j ∈ S then P.slabLength j / m else P.slabLength j) ≤
      Cgrad.val * (if i ∈ S then P.slabLength i / m else P.slabLength i)
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ← mul_div_assoc]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        exact div_le_div_of_nonneg_right hg hm0.le
      · rw [ite_eq_right hj, le_div_iff₀ hm0]
        by_contra! hh
        exact hj (h i hi j ⟨hsucc, by simpa only [mul_comm] using hh⟩)
    · rw [ite_eq_right hi]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        exact (div_le_self (hiPos j).le hm).trans hg
      · rwa [ite_eq_right hj]

end SpaceTimeOptimality.Optimality.TimePartition
