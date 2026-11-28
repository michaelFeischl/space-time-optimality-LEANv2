module

public import SpaceTimeOptimality.Optimality.Temporal.PartitionFromCutSetInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
import Mathlib.Data.Finset.Card

/-! Physical equal subdivisions can be executed on any requested slab.
Their actual interval count follows from the cut range. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
  (i : Fin P.slabCount) (k : {d : ℕ // 2 ≤ d})

private theorem cut_mem_global (q : Fin (P.slabCount+1)) : P.cut q ∈ Icc 0 tEnd.val := by
  constructor
  · rw [← P.cut_zero]
    exact P.cut_strictMono.monotone (Fin.zero_le _)
  · rw [← P.cut_last]
    exact P.cut_strictMono.monotone (Fin.le_last _)

private theorem child_mem_parent (q : Fin (temporalSubdivisionCount k+1)) :
    P.equalChildCut i k q ∈ Icc (P.cut i.castSucc) (P.cut i.succ) := by
  constructor
  · rw [← P.equalChildCut_zero i k]
    exact (P.equalChildCut_strictMono i k).monotone (Fin.zero_le _)
  · rw [← P.equalChildCut_last i k]
    exact (P.equalChildCut_strictMono i k).monotone (Fin.le_last _)

/-- Retaining all old cuts and inserting exactly the equal-child cuts forces
the required count of the new partition. This recovers an actual indexed step. -/
theorem isEqualMSectionStep_of_cutRange_internal (Q : TimePartition tEnd)
    (hrange : Set.range Q.cut = Set.range P.cut ∪ Set.range (P.equalChildCut i k)) :
    P.IsEqualMSectionStep Q k := by
  classical
  let O := Finset.univ.image P.cut
  let K := Finset.univ.image (P.equalChildCut i k)
  have hO : O.card = P.slabCount+1 := by
    rw [Finset.card_image_of_injective _ P.cut_strictMono.injective]; simp
  have hK : K.card = temporalSubdivisionCount k+1 := by
    rw [Finset.card_image_of_injective _ (P.equalChildCut_strictMono i k).injective]; simp
  have hq : (Finset.univ.image Q.cut).card = Q.slabCount+1 := by
    rw [Finset.card_image_of_injective _ Q.cut_strictMono.injective]; simp
  have hunion : Finset.univ.image Q.cut = O ∪ K := by
    ext x
    simpa only [O,K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_range, mem_union] using Set.ext_iff.mp hrange x
  have hinter : O ∩ K = {P.cut i.castSucc, P.cut i.succ} := by
    ext x
    simp only [O, K, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j,rfl⟩,⟨l,hl⟩⟩
      have h := child_mem_parent P i k l
      rw [hl] at h
      have hleft := P.cut_strictMono.le_iff_le.mp h.1
      have hright := P.cut_strictMono.le_iff_le.mp h.2
      have hj : j.val = i.val ∨ j.val = i.val+1 := by
        change i.val ≤ j.val at hleft
        change j.val ≤ i.val+1 at hright
        omega
      rcases hj with hj|hj
      · exact Or.inl (congrArg P.cut (Fin.ext hj))
      · exact Or.inr (congrArg P.cut (Fin.ext hj))
    · rintro (rfl|rfl)
      · exact ⟨⟨_,rfl⟩,⟨0,P.equalChildCut_zero i k⟩⟩
      · exact ⟨⟨_,rfl⟩,⟨Fin.last _,P.equalChildCut_last i k⟩⟩
  have htwo : (O ∩ K).card = 2 := by
    rw [hinter]
    simp [(P.cut_strictMono i.castSucc_lt_succ).ne]
  have h := Finset.card_union_add_card_inter O K
  rw [← hunion, hq, htwo, hO,hK] at h
  exact ⟨i, by omega, hrange⟩

/-- Executing one equal section of the specified original slab always gives
a genuine partition with exactly those cuts and the source step relation. -/
theorem exists_equalMSectionStep_at_internal :
    ∃ Q : TimePartition tEnd, P.IsEqualMSectionStep Q k ∧
      Set.range Q.cut = Set.range P.cut ∪ Set.range (P.equalChildCut i k) := by
  classical
  let C := Finset.univ.image P.cut ∪ Finset.univ.image (P.equalChildCut i k)
  have hC (x : ℝ) : x ∈ C ↔ x ∈ Set.range P.cut ∪ Set.range (P.equalChildCut i k) := by
    simp [C, Set.mem_range]
  have h0 : 0 ∈ C := (hC _).2 (Or.inl ⟨_, P.cut_zero⟩)
  have hT : tEnd.val ∈ C := (hC _).2 (Or.inl ⟨_, P.cut_last⟩)
  have hbound (x : ℝ) (hx : x ∈ C) : x ∈ Icc 0 tEnd.val := by
    rcases (hC x).1 hx with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact cut_mem_global P j
    · exact Icc_subset_Icc (cut_mem_global P i.castSucc).1 (cut_mem_global P i.succ).2 (child_mem_parent P i k j)
  obtain ⟨Q,hQ,_⟩ := existsUnique_of_cutFinset_internal tEnd C h0 hT hbound
  have hRange : Set.range Q.cut = Set.range P.cut ∪ Set.range (P.equalChildCut i k) := by
    ext x
    rw [← hC, ← hQ, List.mem_toFinset, List.mem_ofFn, Set.mem_range]
  exact ⟨Q,isEqualMSectionStep_of_cutRange_internal P i k Q hRange,hRange⟩

end SpaceTimeOptimality.Optimality.TimePartition
