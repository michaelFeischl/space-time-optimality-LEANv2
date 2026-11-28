module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimModelTemporalStabilityReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismParentSumsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedMarkedOutputInternal

/-! Physical time-parent accounting for a one-dimensional nested step. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- Dividing a sum on the fine time mesh by its unique physical old owners
preserves the complete fine time mass. -/
theorem oneDimTemporalDescendantSum_total_internal (k : {q : ℕ // 2 ≤ q}) (href : P.Reachable k U)
    (F : Fin U.time.slabCount → ℝ) :
    (∑ i : Fin P.time.slabCount, ∑ s : U.time.descendantSlabsInternal P.time i, F s.val) = ∑ s, F s := by
  classical
  simp_rw [Finset.sum_coe_sort,TimePartition.descendantSlabsInternal,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i,hi,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P U href).2 j
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left hi
  · intro t _ hne
    apply ite_eq_right
    intro h
    obtain ⟨x,hx⟩ := U.time.slab_nonempty j
    exact (P.time.slabs_disjoint t i hne).le_bot ⟨h hx,hi hx⟩
  · simp

/-- The time marks of a nested algorithm output are all removed original
slabs. This includes any extra splits forced by forward grading. -/
theorem OneDimSpaceTimeMesh.nestedOutput_timeMarks_absent_internal (P : OneDimSpaceTimeMesh domain roots tEnd)
    (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag) {U : OneDimSpaceTimeMesh domain roots tEnd}
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U) :
    ∀ i ∈ Mt, ∀ s, P.time.slab i ≠ U.time.slab s := by
  classical
  obtain ⟨R,z,hR,_,rfl⟩ := hOut
  intro i hi
  have hc := (P.time.closedTimeMarksInternal_spec k Cgrad Mt).1 hi
  have hdiff := (P.time.markedSection_difference_union_internal R k _ hR).1
  rw [← hdiff] at hc
  exact (Finset.mem_filter.mp hc).2

/-- Given the fixed-trial estimates on each actual temporal parent, their
sum loses at least half the mass on the original time marks, since m≥2. -/
theorem oneDimNestedTemporalMass_of_parent_estimates_internal (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (Mt : Finset (Fin P.time.slabCount))
    (hmark : ∀ i ∈ Mt, ∀ s, P.time.slab i ≠ U.time.slab s)
    (F : Fin U.time.slabCount → ℝ) (G : Fin P.time.slabCount → NNReal)
    (hlocal : ∀ i,
      ((∀ s, P.time.slab i ≠ U.time.slab s) →
        (∑ s : U.time.descendantSlabsInternal P.time i, F s.val) ≤ (G i).val/(temporalSubdivisionCount k:ℝ)^2) ∧
      ((∃ s, P.time.slab i = U.time.slab s) →
        (∑ s : U.time.descendantSlabsInternal P.time i, F s.val) = (G i).val)) :
    (∑ s, F s) + (1/2:ℝ)*(∑ i ∈ Mt, (G i).val) ≤ ∑ i, (G i).val := by
  classical
  let after (i : Fin P.time.slabCount) := ∑ s : U.time.descendantSlabsInternal P.time i, F s.val
  have hm : (2:ℝ) ≤ temporalSubdivisionCount k := by exact_mod_cast (le_max_left 2 (6-k.val))
  have hden : (2:ℝ) ≤ (temporalSubdivisionCount k:ℝ)^2 := by nlinarith
  have red (i) (h : ∀ s, P.time.slab i ≠ U.time.slab s) : after i ≤ (G i).val / 2 :=
    ((hlocal i).1 h).trans (div_le_div_of_nonneg_left (G i).property (by norm_num) hden)
  have hpoint (i : Fin P.time.slabCount) : after i + (if i ∈ Mt then (G i).val/2 else 0) ≤ (G i).val := by
    by_cases hi : i ∈ Mt
    · rw [ite_eq_left hi]
      linarith only [red i (hmark i hi)]
    · rw [ite_eq_right hi,add_zero]
      by_cases hs : ∃ s, P.time.slab i = U.time.slab s
      · exact ((hlocal i).2 hs).le
      · have hl := red i (fun s h => hs ⟨s,h⟩)
        linarith only [hl,(G i).property]
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,← Finset.sum_div] at hall
  rw [← oneDimTemporalDescendantSum_total_internal k href F]
  change (∑ i, after i) + _ ≤ _
  linarith only [hall]

end SpaceTimeOptimality.Optimality
