module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-! Literal refinement/catalog source owner: SlabEndpointPairs. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

@[expose] noncomputable def slabEndpointPairs {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd) :
    Finset (ℝ × ℝ) :=
  Finset.univ.image fun i : Fin P.slabCount => (P.cut i.castSucc, P.cut i.succ)

end SpaceTimeOptimality.Optimality.TimePartition
