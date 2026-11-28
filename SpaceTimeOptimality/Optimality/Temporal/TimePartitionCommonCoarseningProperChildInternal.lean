module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningChildAddressInternal
public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A proper fixed-m-ary descendant of a reachable time slab lies inside
one of that slab's immediate equal children, even for independent histories. -/
theorem proper_madic_descendant_inside_child_internal
    {tEnd : {t : ℝ // 0 < t}} (k : {d : ℕ // 2 ≤ d})
    (P₀ Q S : TimePartition tEnd)
    (hQ : P₀.IsEqualMSectionRefinement k Q)
    (hS : P₀.IsEqualMSectionRefinement k S)
    (q : Fin Q.slabCount) (s : Fin S.slabCount)
    (hsub : Q.slab q ⊆ S.slab s)
    (hne : Q.slab q ≠ S.slab s) :
    ∃ j : Fin (temporalSubdivisionCount k),
      Q.slab q ⊆ S.equalChildSlab s k j := by
  obtain ⟨i,dq,nq,hQi,hQL,hQR⟩ := reachable_slab_madic_address_internal k P₀ Q hQ q
  obtain ⟨j,ds,ns,hSj,hSL,hSR⟩ := reachable_slab_madic_address_internal k P₀ S hS s
  obtain ⟨x,hx⟩ := Q.slab_nonempty q
  have hij : i = j := by
    by_contra hneij
    exact (P₀.slabs_disjoint i j hneij).le_bot ⟨hQi hx,hSj (hsub hx)⟩
  subst j
  let m := temporalSubdivisionCount k
  have hm : 0 < m := temporalSubdivisionCount_pos k
  have hlen : 0 < P₀.slabLength i := P₀.slabLength_pos i
  have hQset : Q.slab q = Set.Ioc
      (P₀.cut i.castSucc + ((nq : ℝ)/(m : ℝ)^dq)*P₀.slabLength i)
      (P₀.cut i.castSucc + (((nq+1 : ℕ) : ℝ)/(m : ℝ)^dq)*P₀.slabLength i) := by
    simp only [TimePartition.slab,hQL,hQR]
    rfl
  have hSset : S.slab s = Set.Ioc
      (P₀.cut i.castSucc + ((ns : ℝ)/(m : ℝ)^ds)*P₀.slabLength i)
      (P₀.cut i.castSucc + (((ns+1 : ℕ) : ℝ)/(m : ℝ)^ds)*P₀.slabLength i) := by
    simp only [TimePartition.slab,hSL,hSR]
    rfl
  have hdepth : ds < dq := by
    by_contra hnot
    have hds : dq ≤ ds := by omega
    have hgrid := madic_fine_inside_or_disjoint_internal
      m dq ds nq ns hm (P₀.cut i.castSucc) (P₀.slabLength i) hlen hds
    rw [← hQset, ← hSset] at hgrid
    rcases hgrid with hSsub | hdisj
    · exact hne (Set.Subset.antisymm hsub hSsub)
    · exact hdisj.le_bot ⟨hsub hx,hx⟩
  obtain ⟨child,hxchild⟩ := S.mem_equalChildSlab_of_mem_parent s k (hsub hx)
  have hChildSet := equalChildSlab_madic_address_internal k P₀ S i s ds ns hSL hSR child
  have hgrid := madic_fine_inside_or_disjoint_internal
    m (ds+1) dq (ns*m+child.val) nq hm
    (P₀.cut i.castSucc) (P₀.slabLength i) hlen (by omega)
  rw [← hChildSet, ← hQset] at hgrid
  rcases hgrid with hchild | hdisj
  · exact ⟨child,hchild⟩
  · exact False.elim (hdisj.le_bot ⟨hx,hxchild⟩)

end SpaceTimeOptimality.Optimality.TimePartition
