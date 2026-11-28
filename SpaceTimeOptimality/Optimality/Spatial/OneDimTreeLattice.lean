module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinement
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeMeetAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- The common midpoint refinement of two full binary root trees. -/
@[expose] def OneDimTreeRefines.join :
    BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, B => B
  | .node () left right, .nil => .node () left right
  | .node () left right, .node () left' right' =>
      .node () (join left left') (join right right')

/-- Recursive tree refinement is antisymmetric. -/
theorem OneDimTreeRefines.antisymm {A B : BinaryTree Unit}
    (hAB : OneDimTreeRefines A B) (hBA : OneDimTreeRefines B A) : A = B := by
  induction hAB with
  | leaf fine =>
      cases fine with
      | nil => rfl
      | node _ left right => cases hBA
  | node hLeft hRight ihLeft ihRight =>
      cases hBA with
      | node hBALeft hBARight =>
          congr 1
          · exact ihLeft hBALeft
          · exact ihRight hBARight

/-- Both operands refine into their common refinement. -/
theorem OneDimTreeRefines.le_join_left (A B : BinaryTree Unit) :
    OneDimTreeRefines A (join A B) := by
  induction A generalizing B with
  | nil => exact .leaf _
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => exact OneDimTreeRefines.refl _
      | node _ left' right' => exact .node (ihLeft left') (ihRight right')

theorem OneDimTreeRefines.le_join_right (A B : BinaryTree Unit) :
    OneDimTreeRefines B (join A B) := by
  induction A generalizing B with
  | nil => exact OneDimTreeRefines.refl _
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => exact .leaf _
      | node _ left' right' => exact .node (ihLeft left') (ihRight right')

/-- The common refinement is the least tree above both operands. -/
theorem OneDimTreeRefines.join_least {A B C : BinaryTree Unit}
    (hAC : OneDimTreeRefines A C) (hBC : OneDimTreeRefines B C) :
    OneDimTreeRefines (join A B) C := by
  induction hAC generalizing B with
  | leaf fine => simpa [join] using hBC
  | node hLeft hRight ihLeft ihRight =>
      cases B with
      | nil => simpa [join] using OneDimTreeRefines.node hLeft hRight
      | node _ left right =>
          cases hBC with
          | node hBCLeft hBCRight =>
              exact .node (ihLeft hBCLeft) (ihRight hBCRight)

/-- The common coarsening is below both operands. -/
theorem OneDimTreeRefines.meet_le_left (A B : BinaryTree Unit) :
    OneDimTreeRefines (meet A B) A := by
  induction A generalizing B with
  | nil => exact .leaf _
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => exact .leaf _
      | node _ left' right' => exact .node (ihLeft left') (ihRight right')

theorem OneDimTreeRefines.meet_le_right (A B : BinaryTree Unit) :
    OneDimTreeRefines (meet A B) B := by
  induction A generalizing B with
  | nil => exact .leaf _
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => exact .leaf _
      | node _ left' right' => exact .node (ihLeft left') (ihRight right')

/-- The common coarsening is the greatest tree below both operands. -/
theorem OneDimTreeRefines.meet_greatest {A B C : BinaryTree Unit}
    (hCA : OneDimTreeRefines C A) (hCB : OneDimTreeRefines C B) :
    OneDimTreeRefines C (meet A B) := by
  induction hCA generalizing B with
  | leaf fine => exact .leaf _
  | node hLeft hRight ihLeft ihRight =>
      cases B with
      | nil => cases hCB
      | node _ left right =>
          cases hCB with
          | node hCBLeft hCBRight =>
              exact .node (ihLeft hCBLeft) (ihRight hCBRight)

theorem OneDimTreeRefines.join_comm (A B : BinaryTree Unit) :
    join A B = join B A := by
  apply OneDimTreeRefines.antisymm
  · exact join_least (le_join_right B A) (le_join_left B A)
  · exact join_least (le_join_right A B) (le_join_left A B)

theorem OneDimTreeRefines.meet_comm (A B : BinaryTree Unit) :
    meet A B = meet B A := by
  apply OneDimTreeRefines.antisymm
  · exact meet_greatest (meet_le_right A B) (meet_le_left A B)
  · exact meet_greatest (meet_le_right B A) (meet_le_left B A)

theorem OneDimTreeRefines.join_idem (A : BinaryTree Unit) :
    join A A = A := by
  apply OneDimTreeRefines.antisymm
  · exact join_least (OneDimTreeRefines.refl A) (OneDimTreeRefines.refl A)
  · exact le_join_left A A

theorem OneDimTreeRefines.meet_idem (A : BinaryTree Unit) :
    meet A A = A := by
  apply OneDimTreeRefines.antisymm
  · exact meet_le_left A A
  · exact meet_greatest (OneDimTreeRefines.refl A) (OneDimTreeRefines.refl A)

theorem OneDimTreeRefines.join_assoc (A B C : BinaryTree Unit) :
    join (join A B) C = join A (join B C) := by
  induction A generalizing B C with
  | nil => simp [join]
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => simp [join]
      | node _ left' right' =>
          cases C with
          | nil => simp [join]
          | node _ left'' right'' =>
              simp [join, ihLeft, ihRight]

theorem OneDimTreeRefines.meet_assoc (A B C : BinaryTree Unit) :
    meet (meet A B) C = meet A (meet B C) := by
  induction A generalizing B C with
  | nil => simp [meet]
  | node _ left right ihLeft ihRight =>
      cases B with
      | nil => simp [meet]
      | node _ left' right' =>
          cases C with
          | nil => simp [meet]
          | node _ left'' right'' =>
              simp [meet, ihLeft, ihRight]

theorem OneDimTreeRefines.join_meet_absorb (A B : BinaryTree Unit) :
    join A (meet A B) = A := by
  apply OneDimTreeRefines.antisymm
  · exact join_least (OneDimTreeRefines.refl A) (meet_le_left A B)
  · exact le_join_left A (meet A B)

theorem OneDimTreeRefines.meet_join_absorb (A B : BinaryTree Unit) :
    meet A (join A B) = A := by
  apply OneDimTreeRefines.antisymm
  · exact meet_le_left A (join A B)
  · exact meet_greatest (OneDimTreeRefines.refl A) (le_join_left A B)

end SpaceTimeOptimality.Optimality
