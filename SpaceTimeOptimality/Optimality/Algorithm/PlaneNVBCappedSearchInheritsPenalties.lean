module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchMarkedPenalty
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2RefinementEdgeStar
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeChild

/-! Literal core of one capped planar spatial search: InheritsPenalties. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The successor mesh's live leaves inherit exactly the updated parent
penalty; surviving leaves keep their updated own penalty. -/
def inherits_penalties (s u : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark terminal : s.LiveLeaf) : Prop :=
  ∀ n : u.LiveLeaf,
    (∃ old : s.LiveLeaf,
      old.val ∉ s.mesh.val.refinementEdgeStar terminal.val ∧
      n.val = old.val ∧ u.penalty n = s.markedPenalty w mark old) ∨
    (∃ old : s.LiveLeaf,
      old.val ∈ s.mesh.val.refinementEdgeStar terminal.val ∧
      ∃ side : Bool, n.val = old.val.child side ∧
        u.penalty n = s.markedPenalty w mark old)

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
