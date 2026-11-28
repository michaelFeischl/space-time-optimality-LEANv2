module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitial
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeChild
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangle

/-!
# Planar NVB forest nodes

A node records its root index and its complete child-choice history. `false`
selects the first Stevenson child and `true` the second. Physical triangles are
evaluated from the initial roots and the child constructors.
-/

public section

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBNode

theorem child_false_ne_child_true {r : ℕ} (node : PlaneNVBNode r) :
    node.child false ≠ node.child true := by
  intro h
  have hp := congrArg PlaneNVBNode.path h
  simp [child] at hp

end PlaneNVBNode

namespace TwoDimNVBTriangle

@[simp] theorem descendant_nil (t : TwoDimNVBTriangle) :
    t.descendant [] = t := rfl

theorem descendant_append_singleton (t : TwoDimNVBTriangle)
    (path : List Bool) (side : Bool) :
    t.descendant (path ++ [side]) = (t.descendant path).selectedChild side := by
  simp [descendant, List.foldl_append]

end TwoDimNVBTriangle

namespace PlaneNVBInitial

@[simp] theorem nodeTriangle_root {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (i : Fin r) :
    a.nodeTriangle ⟨i, []⟩ = a.val i := rfl

theorem nodeTriangle_child {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) (side : Bool) :
    a.nodeTriangle (node.child side) = (a.nodeTriangle node).selectedChild side := by
  exact (a.val node.root).descendant_append_singleton node.path side

@[simp] theorem nodeTriangle_leftChild {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) :
    a.nodeTriangle (node.child false) = (a.nodeTriangle node).leftChild := by
  simpa [TwoDimNVBTriangle.selectedChild] using a.nodeTriangle_child node false

@[simp] theorem nodeTriangle_rightChild {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) :
    a.nodeTriangle (node.child true) = (a.nodeTriangle node).rightChild := by
  simpa [TwoDimNVBTriangle.selectedChild] using a.nodeTriangle_child node true

/-- Either evaluated child closed cell is contained in its evaluated parent. -/
theorem nodeTriangle_child_cell_subset {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) (side : Bool) :
    (a.nodeTriangle (node.child side)).triangle.closedInterior ⊆
      (a.nodeTriangle node).triangle.closedInterior := by
  cases side
  · rw [a.nodeTriangle_leftChild]
    exact (a.nodeTriangle node).leftChild_cell_subset
  · rw [a.nodeTriangle_rightChild]
    exact (a.nodeTriangle node).rightChild_cell_subset

end PlaneNVBInitial
end SpaceTimeOptimality.Optimality
