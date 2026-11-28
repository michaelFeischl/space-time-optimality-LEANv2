module

public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality

/-- Each slab of a strictly increasing time partition is nonempty. -/
theorem TimePartition.slab_nonempty {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) :
    (P.slab i).Nonempty := by
  have hcut : P.cut i.castSucc < P.cut i.succ :=
    P.cut_strictMono i.castSucc_lt_succ
  refine ⟨(P.cut i.castSucc + P.cut i.succ) / 2, ?_⟩
  change P.cut i.castSucc < _ ∧ _ ≤ P.cut i.succ
  constructor <;> linarith

/-- Different half-open slabs of one time partition are disjoint. -/
theorem TimePartition.slabs_disjoint {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i j : Fin P.slabCount) (hij : i ≠ j) :
    Disjoint (P.slab i) (P.slab j) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  change P.cut i.castSucc < x ∧ x ≤ P.cut i.succ at hxi
  change P.cut j.castSucc < x ∧ x ≤ P.cut j.succ at hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hcut : P.cut i.succ ≤ P.cut j.castSucc :=
      P.cut_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    exact (not_lt_of_ge (le_trans hxi.2 hcut)) hxj.1
  · have hcut : P.cut j.succ ≤ P.cut i.castSucc :=
      P.cut_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    exact (not_lt_of_ge (le_trans hxj.2 hcut)) hxi.1

end SpaceTimeOptimality.Optimality
