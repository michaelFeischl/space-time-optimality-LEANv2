module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningBoundaryInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingSiblingCompletenessInternal
import Mathlib.Tactic

/-! Every slab of the genuine intersection-cut partition is a slab of one input, provided the two physical partitions are cross-laminar. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A partition cut strictly before a slab's right endpoint is at or before
its left endpoint. -/
theorem cut_le_slab_left_of_lt_right_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (i : Fin P.slabCount) (x : ℝ)
    (hx : x ∈ Set.range P.cut) (hxr : x < P.cut i.succ) :
    x ≤ P.cut i.castSucc := by
  by_contra hnot
  have hxi : x ∈ P.slab i := ⟨lt_of_not_ge hnot, le_of_lt hxr⟩
  obtain ⟨r,hr⟩ := hx
  have he := P.cut_eq_slab_right_of_mem_internal r i (hr ▸ hxi)
  have hxe : x = P.cut i.succ := by rw [← he]; exact hr.symm
  exact (lt_irrefl x) (hxe ▸ hxr)

private theorem common_leaf_eq_larger_of_contained
    {tEnd : {t : ℝ // 0 < t}} (P R C : TimePartition tEnd)
    (hC : (List.ofFn C.cut).toFinset =
      (List.ofFn P.cut).toFinset ∩ (List.ofFn R.cut).toFinset)
    (hLam : ∀ p : Fin P.slabCount, ∀ r : Fin R.slabCount,
      P.slab p ⊆ R.slab r ∨ R.slab r ⊆ P.slab p ∨
        Disjoint (P.slab p) (R.slab r))
    (c : Fin C.slabCount) (p : Fin P.slabCount) (r : Fin R.slabCount)
    (hsub : P.slab p ⊆ R.slab r)
    (hright : C.cut c.succ = R.cut r.succ) :
    C.slab c = R.slab r := by
  let a := C.cut c.castSucc
  let b := C.cut c.succ
  have hab : a < b := C.cut_strictMono c.castSucc_lt_succ
  have haC : a ∈ (List.ofFn C.cut).toFinset :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨c.castSucc, rfl⟩)
  have haR : a ∈ Set.range R.cut := by
    have hr := (Finset.mem_inter.mp (hC ▸ haC)).2
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hr)
    exact ⟨i,hi⟩
  have hRleftP : R.cut r.castSucc ∈ Set.range P.cut :=
    left_cut_mem_of_contained_leaf_internal P R hLam p r hsub
  have hRleftC : R.cut r.castSucc ∈ Set.range C.cut := by
    have hr : R.cut r.castSucc ∈ (List.ofFn C.cut).toFinset := by
      rw [hC]
      apply Finset.mem_inter.mpr
      constructor
      · obtain ⟨i,hi⟩ := hRleftP
        exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,hi⟩)
      · exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨r.castSucc,rfl⟩)
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hr)
    exact ⟨i,hi⟩
  have ha_le : a ≤ R.cut r.castSucc := by
    apply cut_le_slab_left_of_lt_right_internal R r a haR
    rw [← hright]
    exact hab
  have hleft_le : R.cut r.castSucc ≤ a := by
    apply cut_le_slab_left_of_lt_right_internal C c _ hRleftC
    rw [hright]
    exact R.cut_strictMono r.castSucc_lt_succ
  have hleft : a = R.cut r.castSucc := le_antisymm ha_le hleft_le
  change C.cut c.castSucc = R.cut r.castSucc at hleft
  change Set.Ioc (C.cut c.castSucc) (C.cut c.succ) =
    Set.Ioc (R.cut r.castSucc) (R.cut r.succ)
  rw [hleft, hright]

/-- Each slab of the common-cut partition is an actual slab of one of the
cross-laminar input partitions. -/
theorem common_cut_leaf_supplier_of_laminar_internal
    {tEnd : {t : ℝ // 0 < t}} (P R C : TimePartition tEnd)
    (hC : (List.ofFn C.cut).toFinset =
      (List.ofFn P.cut).toFinset ∩ (List.ofFn R.cut).toFinset)
    (hLam : ∀ p : Fin P.slabCount, ∀ r : Fin R.slabCount,
      P.slab p ⊆ R.slab r ∨ R.slab r ⊆ P.slab p ∨
        Disjoint (P.slab p) (R.slab r))
    (c : Fin C.slabCount) :
    (∃ p : Fin P.slabCount, C.slab c = P.slab p) ∨
      (∃ r : Fin R.slabCount, C.slab c = R.slab r) := by
  let b := C.cut c.succ
  have hb0 : 0 < b := by
    calc
      0 = C.cut 0 := C.cut_zero.symm
      _ < C.cut c.succ := C.cut_strictMono (Fin.lt_def.mpr (by
        change 0 < c.val + 1
        omega))
  have hbT : b ≤ tEnd.val := by
    calc
      b ≤ C.cut (Fin.last C.slabCount) := C.cut_strictMono.monotone (Fin.le_last _)
      _ = tEnd.val := C.cut_last
  have hbC : b ∈ (List.ofFn C.cut).toFinset :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨c.succ,rfl⟩)
  have hbP : b ∈ Set.range P.cut := by
    have hp := (Finset.mem_inter.mp (hC ▸ hbC)).1
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hp)
    exact ⟨i,hi⟩
  have hbR : b ∈ Set.range R.cut := by
    have hr := (Finset.mem_inter.mp (hC ▸ hbC)).2
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hr)
    exact ⟨i,hi⟩
  have hbI : b ∈ Set.Ioc 0 tEnd.val := ⟨hb0,hbT⟩
  have hbIP : b ∈ ⋃ p : Fin P.slabCount, P.slab p := by
    rw [P.iUnion_slab_eq_Ioc]
    exact hbI
  have hbIR : b ∈ ⋃ r : Fin R.slabCount, R.slab r := by
    rw [R.iUnion_slab_eq_Ioc]
    exact hbI
  obtain ⟨p,hbp⟩ := Set.mem_iUnion.mp hbIP
  obtain ⟨r,hbr⟩ := Set.mem_iUnion.mp hbIR
  obtain ⟨ip,hip⟩ := hbP
  obtain ⟨ir,hir⟩ := hbR
  have hipr := P.cut_eq_slab_right_of_mem_internal ip p (hip ▸ hbp)
  have hirr := R.cut_eq_slab_right_of_mem_internal ir r (hir ▸ hbr)
  have hPright : C.cut c.succ = P.cut p.succ := by
    change b = P.cut p.succ
    rw [← hipr]
    exact hip.symm
  have hRright : C.cut c.succ = R.cut r.succ := by
    change b = R.cut r.succ
    rw [← hirr]
    exact hir.symm
  rcases le_total (P.cut p.castSucc) (R.cut r.castSucc) with hPR | hRP
  · have hsub : R.slab r ⊆ P.slab p := by
      intro x hx
      exact ⟨lt_of_le_of_lt hPR hx.1, by
        calc
          x ≤ R.cut r.succ := hx.2
          _ = C.cut c.succ := hRright.symm
          _ = P.cut p.succ := hPright⟩
    have hLamSwap : ∀ r : Fin R.slabCount, ∀ p : Fin P.slabCount,
        R.slab r ⊆ P.slab p ∨ P.slab p ⊆ R.slab r ∨
          Disjoint (R.slab r) (P.slab p) := by
      intro r p
      rcases hLam p r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    have hCswap : (List.ofFn C.cut).toFinset =
        (List.ofFn R.cut).toFinset ∩ (List.ofFn P.cut).toFinset := by
      rw [hC, Finset.inter_comm]
    exact Or.inl ⟨p, common_leaf_eq_larger_of_contained
      R P C hCswap hLamSwap c r p hsub hPright⟩
  · have hsub : P.slab p ⊆ R.slab r := by
      intro x hx
      exact ⟨lt_of_le_of_lt hRP hx.1, by
        calc
          x ≤ P.cut p.succ := hx.2
          _ = C.cut c.succ := hPright.symm
          _ = R.cut r.succ := hRright⟩
    exact Or.inr ⟨r, common_leaf_eq_larger_of_contained
      P R C hC hLam c p r hsub hRright⟩

end SpaceTimeOptimality.Optimality.TimePartition
