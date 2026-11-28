module

public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionsInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeMarkingClosureInternal

/-! Actual graded time meshes for arbitrary initial markings, with exactly
one equal section of every original slab in the forced successor closure. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {tEnd : {t : ℝ // 0 < t}}

/-- Every point of an original slab lies in one of its half-open equal children. -/
theorem mem_equalChildSlab_of_mem_parent (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {v : ℕ // 2 ≤ v}) {x : ℝ} (hx : x ∈ P.slab i) :
    ∃ j : Fin (temporalSubdivisionCount k), x ∈ P.equalChildSlab i k j := by
  let m := temporalSubdivisionCount k
  let cut (s : ℕ) := if h : s ≤ m then P.equalChildCut i k ⟨s, by omega⟩ else P.cut i.succ
  have h0 : cut 0 = P.cut i.castSucc := by
    dsimp only [cut,dite_eq_left (Nat.zero_le m)]
    exact P.equalChildCut_zero i k
  have hlast : cut m = P.cut i.succ := by simp [cut,m,P.equalChildCut_last]
  have hx' : x ∈ Ioc (cut 0) (cut m) := by rw [h0, hlast]; exact hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc m cut hx')
  obtain ⟨hr,hx''⟩ := mem_iUnion.mp hs
  have hslt : s < m := Finset.mem_range.mp hr
  refine ⟨⟨s,hslt⟩,?_⟩
  have hleft : cut s = P.equalChildCut i k (⟨s, hslt⟩ : Fin m).castSucc := by
    simp only [cut,dite_eq_left hslt.le]
    congr 1
  have hright : cut (s+1) = P.equalChildCut i k (⟨s, hslt⟩ : Fin m).succ := by
    simp only [cut,dite_eq_left (Nat.succ_le_of_lt hslt)]
    congr 1
  rw [hleft,hright] at hx''
  exact hx'' 

theorem parents_equal_or_successive (P Q : TimePartition tEnd)
    {q r : Fin Q.slabCount} (hsucc : Q.successor q = some r)
    {i j : Fin P.slabCount} (hq : Q.slab q ⊆ P.slab i) (hr : Q.slab r ⊆ P.slab j) :
    i = j ∨ P.successor i = some j := by
  have hqr : q.succ = r.castSucc := by
    unfold successor at hsucc
    split at hsucc
    · cases hsucc
      rfl
    · contradiction
  have hI := (Ioc_subset_Ioc_iff (Q.cut_strictMono q.castSucc_lt_succ)).mp hq
  have hJ := (Ioc_subset_Ioc_iff (Q.cut_strictMono r.castSucc_lt_succ)).mp hr
  have hupper : j.castSucc ≤ i.succ := P.cut_strictMono.le_iff_le.mp
    (hJ.2.trans (hqr ▸ hI.1))
  have hlower : i.castSucc < j.succ := P.cut_strictMono.lt_iff_lt.mp
    ((hI.2.trans_lt (Q.cut_strictMono q.castSucc_lt_succ)).trans_le ((hqr ▸ (Q.cut_strictMono r.castSucc_lt_succ).le).trans hJ.1))
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    change j.val ≤ i.val+1 at hupper
    change i.val < j.val+1 at hlower
    have he : i.val+1 = j.val := by omega
    have ht : i.val+1 < P.slabCount := he ▸ j.isLt
    simp only [successor,dite_eq_left ht, Option.some.injEq]
    exact Fin.ext he

/-- For an arbitrary time marking of an initially forward-graded mesh,
the source's least forced closure can be realized by actual single-slab
subdivisions and the final partition satisfies the original grading constant. -/
theorem exists_forwardGraded_markedEqualSections_internal
    (P : TimePartition tEnd) (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c})
    (hgrad : P.IsForwardGraded Cgrad) (M : Finset (Fin P.slabCount)) :
    let S := P.closedTimeMarksInternal k Cgrad M
    ∃ Q : TimePartition tEnd, P.IsEqualMSectionRefinement k Q ∧ Q.IsForwardGraded Cgrad ∧
      (∀ i ∈ S, ∀ j : Fin (temporalSubdivisionCount k),
        ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab i k j) ∧
      ∀ i ∉ S, ∃ q : Fin Q.slabCount, Q.slab q = P.slab i := by
  classical
  intro S
  obtain ⟨Q,href,hchild,hrest⟩ := P.exists_markedEqualSections_internal k S
  let len := fun i => if i ∈ S then P.slabLength i / (temporalSubdivisionCount k : ℝ) else P.slabLength i
  have hplan := (P.plannedLengths_graded_iff_closed_internal k Cgrad hgrad S).mpr
    (P.closedTimeMarksInternal_spec k Cgrad M).2.1
  have hparent (q : Fin Q.slabCount) : ∃ i : Fin P.slabCount,
      Q.slab q ⊆ P.slab i ∧ Q.slabLength q = len i := by
    obtain ⟨x,hx⟩ := Q.slab_nonempty q
    have hxall : x ∈ ⋃ i, P.slab i := by
      rw [P.iUnion_slab_eq_Ioc, ← Q.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨q,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxall
    have huniq {r : Fin Q.slabCount} (hr : x ∈ Q.slab r) : q = r := by
      by_contra hne
      exact (Q.slabs_disjoint q r hne).le_bot ⟨hx,hr⟩
    by_cases hm : i ∈ S
    · obtain ⟨j,hj⟩ := mem_equalChildSlab_of_mem_parent P i k hi
      obtain ⟨r,hr⟩ := hchild i hm j
      have hq := huniq (hr.symm ▸ hj)
      have he := (Ioc_eq_Ioc_iff (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp (hq ▸ hr)
      refine ⟨i, ?_, ?_⟩
      · rw [hq,hr]
        exact P.equalChildSlab_subset_parent k i j
      · simp only [TimePartition.slabLength, len, ite_eq_left hm, he.1, he.2]
        exact P.equalChildCut_succ_sub i k j
    · obtain ⟨r,hr⟩ := hrest i hm
      have hq := huniq (hr.symm ▸ hi)
      have he := (Ioc_eq_Ioc_iff (Or.inl (Q.cut_strictMono r.castSucc_lt_succ))).mp hr
      exact ⟨i, by rw [hq,hr], by simp only [hq,len,ite_eq_right hm,slabLength,he.1,he.2]⟩
  refine ⟨Q,href,?_,hchild,hrest⟩
  intro q r hsucc
  obtain ⟨i,hi,hlen⟩ := hparent q
  obtain ⟨j,hj,hjlen⟩ := hparent r
  rw [hjlen,hlen]
  rcases parents_equal_or_successive P Q hsucc hi hj with heq|hs
  · rw [heq]
    exact le_mul_of_one_le_left (hjlen ▸ (Q.slabLength_pos r).le) Cgrad.property
  · exact hplan i j hs

end SpaceTimeOptimality.Optimality.TimePartition
