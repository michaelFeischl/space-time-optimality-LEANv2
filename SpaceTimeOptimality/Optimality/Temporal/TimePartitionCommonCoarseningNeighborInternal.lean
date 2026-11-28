module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningLeafInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- The predecessor of the source leaf supplying a common right slab lies in
the common left slab, with exact shared physical cuts and length comparison. -/
theorem right_supplier_predecessor_internal
    {tEnd : {t : ℝ // 0 < t}} (C Y : TimePartition tEnd)
    (hcuts : (List.ofFn C.cut).toFinset ⊆ (List.ofFn Y.cut).toFinset)
    (c d : Fin C.slabCount) (hs : C.successor c = some d)
    (y : Fin Y.slabCount) (heq : C.slab d = Y.slab y) :
    ∃ yp : Fin Y.slabCount,
      Y.successor yp = some y ∧
      Y.cut yp.succ = C.cut c.succ ∧
      Y.cut y.succ = C.cut d.succ ∧
      C.cut c.castSucc ≤ Y.cut yp.castSucc ∧
      Y.slab yp ⊆ C.slab c ∧
      Y.slabLength yp ≤ C.slabLength c := by
  have hcd : d.val = c.val + 1 := by
    unfold TimePartition.successor at hs
    split_ifs at hs with h
    · cases hs
      rfl
  have hindex : d.castSucc = c.succ := Fin.ext hcd
  have he := (Ioc_eq_Ioc_iff
    (Or.inl (C.cut_strictMono d.castSucc_lt_succ))).mp heq
  have ht : C.cut c.succ = Y.cut y.castSucc := by
    rw [← hindex]
    exact he.1
  have htc : 0 < C.cut c.succ := by
    rw [← C.cut_zero]
    exact C.cut_strictMono (Fin.lt_def.mpr (by
      change 0 < c.val + 1
      omega))
  have hypos : 0 < y.val := by
    by_contra hnot
    have hyzero : y.castSucc = (0 : Fin (Y.slabCount + 1)) :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
    have hzero : Y.cut y.castSucc = 0 := by
      rw [hyzero]
      exact Y.cut_zero
    linarith
  let yp : Fin Y.slabCount := ⟨y.val - 1, by omega⟩
  have hypSucc : yp.succ = y.castSucc := Fin.ext (by
    simp only [Fin.val_succ, Fin.val_castSucc]
    dsimp [yp]
    omega)
  have hYsucc : Y.successor yp = some y := by
    unfold TimePartition.successor
    split_ifs with h
    · congr 1
      exact Fin.ext (by dsimp [yp]; omega)
    · dsimp [yp] at h
      omega
  have hprevRight : Y.cut yp.succ = C.cut c.succ := by
    rw [hypSucc]
    exact ht.symm
  have hlastRight : Y.cut y.succ = C.cut d.succ := he.2.symm
  have hcutC : C.cut c.castSucc ∈ (List.ofFn C.cut).toFinset :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨c.castSucc,rfl⟩)
  have hcutY : C.cut c.castSucc ∈ Set.range Y.cut := by
    obtain ⟨r,hr⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (hcuts hcutC))
    exact ⟨r,hr⟩
  have hleft : C.cut c.castSucc ≤ Y.cut yp.castSucc := by
    apply cut_le_slab_left_of_lt_right_internal Y yp _ hcutY
    rw [hprevRight]
    exact C.cut_strictMono c.castSucc_lt_succ
  have hsub : Y.slab yp ⊆ C.slab c := by
    intro x hx
    exact ⟨lt_of_le_of_lt hleft hx.1, by rw [← hprevRight]; exact hx.2⟩
  have hlen : Y.slabLength yp ≤ C.slabLength c := by
    rw [TimePartition.slabLength, TimePartition.slabLength, hprevRight]
    linarith
  exact ⟨yp,hYsucc,hprevRight,hlastRight,hleft,hsub,hlen⟩

end SpaceTimeOptimality.Optimality.TimePartition
