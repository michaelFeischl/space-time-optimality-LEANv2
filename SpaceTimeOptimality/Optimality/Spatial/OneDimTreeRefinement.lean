module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeSplitAnchor
public import Mathlib.Logic.Relation

public section

namespace SpaceTimeOptimality.Optimality

theorem OneDimTreeRefines.refl (tree : BinaryTree Unit) :
    OneDimTreeRefines tree tree := by
  induction tree with
  | nil => exact .leaf _
  | node _ left right ihLeft ihRight => exact .node ihLeft ihRight

theorem OneDimTreeRefines.trans {A B C : BinaryTree Unit}
    (hAB : OneDimTreeRefines A B) (hBC : OneDimTreeRefines B C) :
    OneDimTreeRefines A C := by
  induction hAB generalizing C with
  | leaf _ => exact .leaf _
  | node hLeft hRight ihLeft ihRight =>
      cases hBC with
      | node hBCLeft hBCRight =>
          exact .node (ihLeft hBCLeft) (ihRight hBCRight)

/-- Every one-leaf split expands the recursive tree refinement order. -/
theorem OneDimTreeSplit.refines {A B : BinaryTree Unit}
    (h : OneDimTreeSplit A B) : OneDimTreeRefines A B := by
  induction h with
  | leaf => exact .leaf _
  | left _ ih => exact .node ih (OneDimTreeRefines.refl _)
  | right _ ih => exact .node (OneDimTreeRefines.refl _) ih

/-- A finite sequence of left-subtree splits remains a finite split history. -/
theorem OneDimTreeSplit.reflTransGen_left {A B : BinaryTree Unit}
    (h : Relation.ReflTransGen OneDimTreeSplit A B) (right : BinaryTree Unit) :
    Relation.ReflTransGen OneDimTreeSplit
      (.node () A right) (.node () B right) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.left step)

/-- A finite sequence of right-subtree splits remains a finite split history. -/
theorem OneDimTreeSplit.reflTransGen_right {A B : BinaryTree Unit}
    (h : Relation.ReflTransGen OneDimTreeSplit A B) (left : BinaryTree Unit) :
    Relation.ReflTransGen OneDimTreeSplit
      (.node () left A) (.node () left B) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.right step)

/-- Every finite full binary tree can be built from one unsplit root leaf. -/
theorem OneDimTreeSplit.reflTransGen_nil (tree : BinaryTree Unit) :
    Relation.ReflTransGen OneDimTreeSplit .nil tree := by
  induction tree with
  | nil => exact .refl
  | node _ left right ihLeft ihRight =>
      exact (Relation.ReflTransGen.single OneDimTreeSplit.leaf).trans
        ((OneDimTreeSplit.reflTransGen_left ihLeft .nil).trans
          (OneDimTreeSplit.reflTransGen_right ihRight left))

/-- Recursive expansion is exactly finite one-leaf midpoint-split reachability. -/
theorem OneDimTreeRefines.iff_reflTransGen_split {A B : BinaryTree Unit} :
    OneDimTreeRefines A B ↔ Relation.ReflTransGen OneDimTreeSplit A B := by
  constructor
  · intro h
    induction h with
    | leaf fine => exact OneDimTreeSplit.reflTransGen_nil fine
    | node hLeft hRight ihLeft ihRight =>
        exact (OneDimTreeSplit.reflTransGen_left ihLeft _).trans
          (OneDimTreeSplit.reflTransGen_right ihRight _)
  · intro h
    induction h with
    | refl => exact OneDimTreeRefines.refl _
    | tail _ step ih => exact ih.trans step.refines

end SpaceTimeOptimality.Optimality
