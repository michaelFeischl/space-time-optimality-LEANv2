module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedPrismGeometryInternal

/-! Nonempty temporal or spatial markings force a genuinely new mesh in
the interval adaptive algorithm. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {Q U : OneDimSpaceTimeMesh domain roots tEnd}

private theorem child_cannot_be_old_slab (k : {d : ℕ // 2 ≤ d})
    (P : TimePartition tEnd) (i v : Fin P.slabCount) (j : Fin (temporalSubdivisionCount k)) :
    P.slab v ≠ P.equalChildSlab i k j := by
  intro he
  have hsub : P.slab v ⊆ P.slab i := he ▸ P.equalChildSlab_subset_parent k i j
  have hvi : v = i := by
    by_contra hne
    obtain ⟨x,hx⟩ := P.slab_nonempty v
    exact (P.slabs_disjoint v i hne).le_bot ⟨hx, hsub hx⟩
  subst v
  have hh := (Set.Ioc_eq_Ioc_iff (Or.inl (P.cut_strictMono i.castSucc_lt_succ))).mp he
  have hlen : P.slabLength i = P.slabLength i / (temporalSubdivisionCount k : ℝ) := by
    conv_lhs => unfold TimePartition.slabLength; rw [hh.1,hh.2]
    exact P.equalChildCut_succ_sub i k j
  have hm : 1 < (temporalSubdivisionCount k : ℝ) := by
    have hm' : 2 ≤ temporalSubdivisionCount k := le_max_left _ _
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm')
  exact (div_lt_self (P.slabLength_pos i) hm).ne' hlen

/-- A nonempty marking changes the actual mesh. Time marks force strictly
shorter children and space marks force a strictly shorter physical leaf. -/
theorem nestedMarkedOutput_ne_of_nonempty_internal (k : {d : ℕ // 2 ≤ d})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (hadm : Q.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin Q.time.slabCount)) (Mx : Finset Q.PrismTag)
    (hout : Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U)
    (hmark : Mt.Nonempty ∨ Mx.Nonempty) : U ≠ Q := by
  obtain ⟨V,hV,_,_,hchild,_,hgeometry⟩ := Q.exists_nestedMarkedRefinement_internal k Cgrad CrCFL hadm Mt Mx
  have he := (Q.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL Mt Mx).unique hV hout
  subst V
  intro hsame
  subst U
  rcases hmark with ⟨i,hi⟩ | ⟨p,hp⟩
  · have hm := (Q.time.closedTimeMarksInternal_spec k Cgrad Mt).1 hi
    let j : Fin (temporalSubdivisionCount k) := ⟨0,temporalSubdivisionCount_pos k⟩
    obtain ⟨v,hv⟩ := hchild i hm j
    exact child_cannot_be_old_slab k Q.time i v j hv
  · obtain ⟨hf,hr,_⟩ := hgeometry p hp p.1 Set.Subset.rfl
    have hlen := (markedPrism_child_bounds_internal p p Set.Subset.rfl hf hr).2.2.1
    let T := (Q.cellAtPrismTagInternal p).val
    change T.right - T.left ≤ (T.right-T.left)/2 at hlen
    linarith [T.left_lt_right]

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
