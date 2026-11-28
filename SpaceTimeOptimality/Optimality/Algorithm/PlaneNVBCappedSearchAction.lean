module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier

/-! Literal core of one capped planar spatial search: Action. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Observable choices/events; actual selected and executed node identities
are retained by a labelled finite history. -/
inductive PlaneNVBCappedSearchAction (r : ℕ) where
  | initialize
  | skip
  | select (mark : PlaneNVBNode r)
  | execute (mark terminal : PlaneNVBNode r)
  | cap (mark : PlaneNVBNode r)
  | retain
  | resume

end SpaceTimeOptimality.Optimality
