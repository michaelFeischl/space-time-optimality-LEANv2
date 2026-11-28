module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchInvariantV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2Internal

/-!
# Every executable corrected V2 edge-star split strictly increases leaf count
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

private theorem length_le_flatMap_selected
    {r : ℕ} (P : Finset (PlaneNVBNode r))
    (nodes : List (PlaneNVBNode r)) :
    nodes.length ≤
      (nodes.flatMap fun node =>
        if node ∈ P then [node.child false, node.child true] else [node]).length := by
  induction nodes with
  | nil => simp
  | cons node rest ih =>
      by_cases hsel : node ∈ P
      · simp only [List.length_cons, List.flatMap_cons, ite_eq_left hsel,
          List.length_append, List.length_nil]
        omega
      · simp only [List.length_cons, List.flatMap_cons, ite_eq_right hsel,
          List.length_append, List.length_nil]
        omega

private theorem length_lt_flatMap_selected_of_mem
    {r : ℕ} (P : Finset (PlaneNVBNode r))
    (nodes : List (PlaneNVBNode r)) (marked : PlaneNVBNode r)
    (hmem : marked ∈ nodes) (hmarked : marked ∈ P) :
    nodes.length <
      (nodes.flatMap fun node =>
        if node ∈ P then [node.child false, node.child true] else [node]).length := by
  induction nodes with
  | nil => simp at hmem
  | cons node rest ih =>
      by_cases hsel : node ∈ P
      · have hle := length_le_flatMap_selected P rest
        simp only [List.length_cons, List.flatMap_cons, ite_eq_left hsel,
          List.length_append, List.length_nil]
        omega
      · have htail : marked ∈ rest := by
          rcases List.mem_cons.mp hmem with heq | htail
          · exact (hsel (heq ▸ hmarked)).elim
          · exact htail
        have hlt := ih htail
        simp only [List.length_cons, List.flatMap_cons, ite_eq_right hsel,
          List.length_append, List.length_nil]
        omega

/-- The exact finite physical edge-star operation always splits its marked
current leaf, so its raw output has strictly more actual leaves. -/
theorem leafNodes_length_lt_splitRefinementEdgeStar
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (marked : PlaneNVBNode r)
    (hmarked : marked ∈ M.leafNodes) :
    M.leafNodes.length < (M.splitRefinementEdgeStar marked).leafNodes.length := by
  have hsel : marked ∈ M.refinementEdgeStar marked :=
    (mem_refinementEdgeStar_iff M marked marked).mpr
      ⟨hmarked, refinementEdge_subset_nodeCell a marked⟩
  rw [splitRefinementEdgeStar, splitSelected_leafNodes]
  exact length_lt_flatMap_selected_of_mem
    (M.refinementEdgeStar marked) M.leafNodes marked hmarked hsel

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
