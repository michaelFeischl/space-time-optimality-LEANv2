module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeLattice
public import Mathlib.Data.Finset.Image

public section

namespace SpaceTimeOptimality.Optimality

/-- The finite set of paths of bisected nodes in a full binary root tree. -/
@[expose] def OneDimTreeRefines.internalPaths : BinaryTree Unit → Finset (List Bool)
  | .nil => ∅
  | .node () left right =>
      insert [] ((internalPaths left).image (false :: ·) ∪
        (internalPaths right).image (true :: ·))

theorem OneDimTreeRefines.mem_internalPaths_node_root
    (left right : BinaryTree Unit) :
    ([] : List Bool) ∈ internalPaths (.node () left right) := by
  simp [internalPaths]

theorem OneDimTreeRefines.mem_internalPaths_node_false
    (left right : BinaryTree Unit) (path : List Bool) :
    (false :: path) ∈ internalPaths (.node () left right) ↔
      path ∈ internalPaths left := by
  simp [internalPaths, Finset.mem_image]

theorem OneDimTreeRefines.mem_internalPaths_node_true
    (left right : BinaryTree Unit) (path : List Bool) :
    (true :: path) ∈ internalPaths (.node () left right) ↔
      path ∈ internalPaths right := by
  simp [internalPaths, Finset.mem_image]

theorem OneDimTreeRefines.internalPaths_node_subset_iff
    (left right left' right' : BinaryTree Unit) :
    internalPaths (.node () left right) ⊆
        internalPaths (.node () left' right') ↔
      internalPaths left ⊆ internalPaths left' ∧
        internalPaths right ⊆ internalPaths right' := by
  constructor
  · intro h
    constructor
    · intro path hpath
      exact (mem_internalPaths_node_false left' right' path).mp
        (h ((mem_internalPaths_node_false left right path).mpr hpath))
    · intro path hpath
      exact (mem_internalPaths_node_true left' right' path).mp
        (h ((mem_internalPaths_node_true left right path).mpr hpath))
  · rintro ⟨hleft, hright⟩ path hpath
    cases path with
    | nil => exact mem_internalPaths_node_root left' right'
    | cons side rest =>
        cases side with
        | false =>
            exact (mem_internalPaths_node_false left' right' rest).mpr
              (hleft ((mem_internalPaths_node_false left right rest).mp hpath))
        | true =>
            exact (mem_internalPaths_node_true left' right' rest).mpr
              (hright ((mem_internalPaths_node_true left right rest).mp hpath))

/-- Recursive midpoint refinement is exactly inclusion of bisected-node paths. -/
theorem OneDimTreeRefines.iff_internalPaths_subset (A B : BinaryTree Unit) :
    OneDimTreeRefines A B ↔ internalPaths A ⊆ internalPaths B := by
  induction A generalizing B with
  | nil =>
      constructor
      · intro _
        simp [internalPaths]
      · intro _
        exact .leaf _
  | node value left right ihLeft ihRight =>
      cases value
      cases B with
      | nil =>
          constructor
          · intro h
            cases h
          · intro h
            have hroot := h (mem_internalPaths_node_root left right)
            simp [internalPaths] at hroot
      | node value' left' right' =>
          cases value'
          constructor
          · intro h
            cases h with
            | node hleft hright =>
                exact (internalPaths_node_subset_iff left right left' right').mpr
                  ⟨(ihLeft left').mp hleft, (ihRight right').mp hright⟩
          · intro h
            obtain ⟨hleft, hright⟩ :=
              (internalPaths_node_subset_iff left right left' right').mp h
            exact .node ((ihLeft left').mpr hleft) ((ihRight right').mpr hright)

/-- A tree overlay bisects exactly the nodes bisected by either operand. -/
theorem OneDimTreeRefines.internalPaths_join (A B : BinaryTree Unit) :
    internalPaths (join A B) = internalPaths A ∪ internalPaths B := by
  induction A generalizing B with
  | nil => simp [join, internalPaths]
  | node value left right ihLeft ihRight =>
      cases value
      cases B with
      | nil => simp [join, internalPaths]
      | node value' left' right' =>
          cases value'
          ext path
          cases path with
          | nil => simp [join, internalPaths]
          | cons side rest =>
              cases side with
              | false =>
                  simp only [join, mem_internalPaths_node_false, Finset.mem_union]
                  rw [ihLeft left']
                  simp only [Finset.mem_union]
              | true =>
                  simp only [join, mem_internalPaths_node_true, Finset.mem_union]
                  rw [ihRight right']
                  simp only [Finset.mem_union]

/-- A common tree coarsening bisects exactly the nodes shared by both operands. -/
theorem OneDimTreeRefines.internalPaths_meet (A B : BinaryTree Unit) :
    internalPaths (meet A B) = internalPaths A ∩ internalPaths B := by
  induction A generalizing B with
  | nil => simp [meet, internalPaths]
  | node value left right ihLeft ihRight =>
      cases value
      cases B with
      | nil => simp [meet, internalPaths]
      | node value' left' right' =>
          cases value'
          ext path
          cases path with
          | nil => simp [meet, internalPaths]
          | cons side rest =>
              cases side with
              | false =>
                  simp only [meet, mem_internalPaths_node_false, Finset.mem_inter]
                  rw [ihLeft left']
                  simp only [Finset.mem_inter]
              | true =>
                  simp only [meet, mem_internalPaths_node_true, Finset.mem_inter]
                  rw [ihRight right']
                  simp only [Finset.mem_inter]

end SpaceTimeOptimality.Optimality
