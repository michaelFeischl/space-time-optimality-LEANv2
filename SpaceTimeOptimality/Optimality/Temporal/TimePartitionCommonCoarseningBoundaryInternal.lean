module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningLaminarInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- If a Q leaf lies inside an F leaf, physical cross-history laminarity
forces the F leaf's left endpoint to be a Q cut. -/
theorem left_cut_mem_of_contained_leaf_internal
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd)
    (hLam : ∀ q : Fin Q.slabCount, ∀ f : Fin F.slabCount,
      Q.slab q ⊆ F.slab f ∨ F.slab f ⊆ Q.slab q ∨
        Disjoint (Q.slab q) (F.slab f))
    (q : Fin Q.slabCount) (f : Fin F.slabCount)
    (hsub : Q.slab q ⊆ F.slab f) :
    F.cut f.castSucc ∈ Set.range Q.cut := by
  classical
  let a := F.cut f.castSucc
  by_cases hz : a = 0
  · exact ⟨0, Q.cut_zero.trans hz.symm⟩
  have ha0 : 0 ≤ a := by
    change 0 ≤ F.cut f.castSucc
    rw [← F.cut_zero]
    exact F.cut_strictMono.monotone (Fin.zero_le _)
  have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hz)
  have haf : a < F.cut f.succ := F.cut_strictMono f.castSucc_lt_succ
  have haT : a ≤ tEnd.val := by
    calc
      a ≤ F.cut (Fin.last F.slabCount) :=
        F.cut_strictMono.monotone (Fin.le_last _)
      _ = tEnd.val := F.cut_last
  have haI : a ∈ Set.Ioc 0 tEnd.val := ⟨ha, haT⟩
  rw [← Q.iUnion_slab_eq_Ioc] at haI
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp haI
  by_contra hnot
  have hpr : a < Q.cut p.succ := by
    apply lt_of_le_of_ne hp.2
    intro he
    exact hnot ⟨p.succ, he.symm⟩
  have hmin : a < min (Q.cut p.succ) (F.cut f.succ) := lt_min hpr haf
  obtain ⟨x,hax,hxmin⟩ := exists_between hmin
  have hxp : x ∈ Q.slab p :=
    ⟨lt_trans hp.1 hax, le_of_lt (lt_of_lt_of_le hxmin (min_le_left _ _))⟩
  have hxf : x ∈ F.slab f :=
    ⟨hax, le_of_lt (lt_of_lt_of_le hxmin (min_le_right _ _))⟩
  rcases hLam p f with hpf | hfp | hdisj
  · exact (lt_irrefl a) (hpf hp).1
  · by_cases hpq : p = q
    · have hfa : a ∈ F.slab f := hsub (hpq ▸ hp)
      exact (lt_irrefl a) hfa.1
    · obtain ⟨y,hy⟩ := Q.slab_nonempty q
      have hyf : y ∈ F.slab f := hsub hy
      exact (Q.slabs_disjoint q p (Ne.symm hpq)).le_bot ⟨hy,hfp hyf⟩
  · exact hdisj.le_bot ⟨hxp,hxf⟩

/-- The corresponding right endpoint of the containing F leaf is also a Q
cut. -/
theorem right_cut_mem_of_contained_leaf_internal
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd)
    (hLam : ∀ q : Fin Q.slabCount, ∀ f : Fin F.slabCount,
      Q.slab q ⊆ F.slab f ∨ F.slab f ⊆ Q.slab q ∨
        Disjoint (Q.slab q) (F.slab f))
    (q : Fin Q.slabCount) (f : Fin F.slabCount)
    (hsub : Q.slab q ⊆ F.slab f) :
    F.cut f.succ ∈ Set.range Q.cut := by
  classical
  let b := F.cut f.succ
  have hbl : F.cut f.castSucc < b := F.cut_strictMono f.castSucc_lt_succ
  have hb0 : 0 < b := by
    have h0l : 0 ≤ F.cut f.castSucc := by
      rw [← F.cut_zero]
      exact F.cut_strictMono.monotone (Fin.zero_le _)
    exact lt_of_le_of_lt h0l hbl
  have hbT : b ≤ tEnd.val := by
    calc
      b ≤ F.cut (Fin.last F.slabCount) :=
        F.cut_strictMono.monotone (Fin.le_last _)
      _ = tEnd.val := F.cut_last
  have hbI : b ∈ Set.Ioc 0 tEnd.val := ⟨hb0,hbT⟩
  rw [← Q.iUnion_slab_eq_Ioc] at hbI
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hbI
  have hbf : b ∈ F.slab f := ⟨hbl, le_refl _⟩
  have hfinish (hpf : Q.slab p ⊆ F.slab f) : b ∈ Set.range Q.cut := by
    have hpr := (Set.Ioc_subset_Ioc_iff
      (Q.cut_strictMono p.castSucc_lt_succ)).mp hpf
    exact ⟨p.succ, le_antisymm hpr.1 hp.2⟩
  rcases hLam p f with hpf | hfp | hdisj
  · exact hfinish hpf
  · by_cases hpq : p = q
    · exact hfinish (hpq ▸ hsub)
    · obtain ⟨y,hy⟩ := Q.slab_nonempty q
      have hyf : y ∈ F.slab f := hsub hy
      exact False.elim ((Q.slabs_disjoint q p (Ne.symm hpq)).le_bot ⟨hy,hfp hyf⟩)
  · exact False.elim (hdisj.le_bot ⟨hp,hbf⟩)

end SpaceTimeOptimality.Optimality.TimePartition
