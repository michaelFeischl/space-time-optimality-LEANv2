module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplexSelectedChild
public import SpaceTimeOptimality.Optimality.Spatial.HDConformingLeafMeshInternal
public import SpaceTimeOptimality.Optimality.Spatial.HDInitialConformingMeshInternal
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical partition of a tagged simplex under the published Stevenson split. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem segment_midpoint_partition {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (a b : E) :
    segment ℝ a b =
      segment ℝ a (midpoint ℝ a b) ∪
      segment ℝ (midpoint ℝ a b) b := by
  apply Set.Subset.antisymm
  · rw [segment_eq_image_lineMap]
    rintro x ⟨t, ht, rfl⟩
    by_cases h : t ≤ (1 / 2 : ℝ)
    · apply Set.mem_union_left
      have hd : (2 * t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [ht.1, ht.2]
      convert lineMap_mem_segment (𝕜 := ℝ) a (midpoint ℝ a b) hd using 1
      rw [← lineMap_one_half a b,
        AffineMap.lineMap_lineMap_right]
      congr 1
      ring
    · apply Set.mem_union_right
      have hd : (2 * t - 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [ht.1, ht.2]
      convert lineMap_mem_segment (𝕜 := ℝ) (midpoint ℝ a b) b hd using 1
      rw [← lineMap_one_half a b,
        AffineMap.lineMap_lineMap_left]
      congr 1
      ring
  · apply Set.union_subset
    · exact (convex_segment (𝕜 := ℝ) a b).segment_subset
        (left_mem_segment (𝕜 := ℝ) a b) (midpoint_mem_segment (𝕜 := ℝ) a b)
    · exact (convex_segment (𝕜 := ℝ) a b).segment_subset
        (midpoint_mem_segment (𝕜 := ℝ) a b) (right_mem_segment (𝕜 := ℝ) a b)

private theorem convexHull_midpoint_partition {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (B : Set E) (hB : B.Nonempty) (a b : E) :
    convexHull ℝ (B ∪ {a, b}) =
      convexHull ℝ (B ∪ {a, midpoint ℝ a b}) ∪
      convexHull ℝ (B ∪ {midpoint ℝ a b, b}) := by
  rw [convexHull_union hB (by simp : ({a,b} : Set E).Nonempty),
    convexHull_pair]
  rw [convexHull_union hB (by simp : ({a, midpoint ℝ a b} : Set E).Nonempty),
    convexHull_pair]
  rw [convexHull_union hB (by simp : ({midpoint ℝ a b,b} : Set E).Nonempty),
    convexHull_pair]
  rw [segment_midpoint_partition a b, convexJoin_union_right]

private theorem leftUnordered_range {n : ℕ}
    (s : Affine.Simplex ℝ (HDPoint n) n) :
    Set.range (HDStevensonChildInternal.leftUnordered s).points =
      insert (midpoint ℝ (s.points 0) (s.points (Fin.last n)))
        (Set.range s.points \ {s.points (Fin.last n)}) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = Fin.last n
    · left
      subst i
      simp [HDStevensonChildInternal.leftUnordered,
        HDStevensonChildInternal.halfUnit, lineMap_inv_two]
    · right
      have heval : (HDStevensonChildInternal.leftUnordered s).points i =
          s.points i := by
        simp [HDStevensonChildInternal.leftUnordered, hi,
          AffineMap.lineMap_apply_one]
      rw [heval]
      refine ⟨⟨i, rfl⟩, ?_⟩
      intro hb
      exact hi (s.independent.injective hb)
  · rintro (hm | ⟨⟨i, rfl⟩, hi⟩)
    · refine ⟨Fin.last n, ?_⟩
      simp [HDStevensonChildInternal.leftUnordered,
        HDStevensonChildInternal.halfUnit, lineMap_inv_two, hm]
    · have hne : i ≠ Fin.last n := by
        intro h
        subst i
        exact hi rfl
      refine ⟨i, ?_⟩
      simp [HDStevensonChildInternal.leftUnordered, hne,
        AffineMap.lineMap_apply_one]

private theorem rightUnordered_range {n : ℕ}
    (s : Affine.Simplex ℝ (HDPoint n) n) :
    Set.range (HDStevensonChildInternal.rightUnordered s).points =
      insert (midpoint ℝ (s.points 0) (s.points (Fin.last n)))
        (Set.range s.points \ {s.points 0}) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = 0
    · left
      subst i
      simp [HDStevensonChildInternal.rightUnordered,
        HDStevensonChildInternal.halfUnit, midpoint_comm,
        lineMap_inv_two]
    · right
      have heval : (HDStevensonChildInternal.rightUnordered s).points i =
          s.points i := by
        simp [HDStevensonChildInternal.rightUnordered, hi,
          AffineMap.lineMap_apply_one]
      rw [heval]
      refine ⟨⟨i, rfl⟩, ?_⟩
      intro hb
      exact hi (s.independent.injective hb)
  · rintro (hm | ⟨⟨i, rfl⟩, hi⟩)
    · refine ⟨0, ?_⟩
      simp [HDStevensonChildInternal.rightUnordered,
        HDStevensonChildInternal.halfUnit, midpoint_comm,
        lineMap_inv_two, hm]
    · have hne : i ≠ 0 := by
        intro h
        subst i
        exact hi rfl
      refine ⟨i, ?_⟩
      simp [HDStevensonChildInternal.rightUnordered, hne,
        AffineMap.lineMap_apply_one]

private theorem set_midpoint_partition_forms {E : Type*}
    (S : Set E) (a b m : E) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) :
    S = (S \ {a, b}) ∪ {a, b} ∧
    insert m (S \ {b}) = (S \ {a, b}) ∪ {a, m} ∧
    insert m (S \ {a}) = (S \ {a, b}) ∪ {m, b} := by
  constructor
  · ext x
    by_cases hxa : x = a
    · subst x; simp [ha, hab]
    by_cases hxb : x = b
    · subst x; simp [hb, hab.symm]
    simp [hxa, hxb]
  constructor
  · ext x
    by_cases hxa : x = a
    · subst x; simp [ha, hab]
    by_cases hxb : x = b
    · subst x; simp [hb, hab.symm]
    simp [hxa, hxb]
  · ext x
    by_cases hxa : x = a
    · subst x; simp [ha, hab]
    by_cases hxb : x = b
    · subst x; simp [hb, hab.symm]
    simp [hxa, hxb]

/-- The two published ordered Stevenson children partition the physical
closed simplex; the ordering and kind do not change their physical cells. -/
theorem hdTaggedSimplex_children_cover_parent {n : ℕ}
    (hn : 2 ≤ n) (s : HDTaggedSimplex n) :
    s.simplex.closedInterior =
      s.leftChild.simplex.closedInterior ∪
      s.rightChild.simplex.closedInterior := by
  let P := s.simplex
  let a := P.points 0
  let b := P.points (Fin.last n)
  let m := midpoint ℝ a b
  let S := Set.range P.points
  let B := S \ {a, b}
  have habidx : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  have hab : a ≠ b := by
    intro heq
    exact habidx (P.independent.injective heq)
  have ha : a ∈ S := ⟨0, rfl⟩
  have hb : b ∈ S := ⟨Fin.last n, rfl⟩
  let midx : Fin (n + 1) := ⟨1, by omega⟩
  have hmi0 : midx ≠ 0 := by simp [midx]
  have hmilast : midx ≠ Fin.last n := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [midx] at hv
    omega
  have hB : B.Nonempty := by
    refine ⟨P.points midx, ⟨⟨midx, rfl⟩, ?_⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro heq
      exact hmi0 (P.independent.injective heq)
    · intro heq
      exact hmilast (P.independent.injective heq)
  obtain ⟨hS, hL, hR⟩ := set_midpoint_partition_forms S a b m ha hb hab
  have hleft : s.leftChild.simplex.closedInterior =
      convexHull ℝ (B ∪ {a, m}) := by
    change ((HDStevensonChildInternal.leftUnordered P).reindex
      (HDStevensonChildInternal.leftPerm n).symm).closedInterior = _
    rw [Affine.Simplex.closedInterior_reindex]
    rw [← (HDStevensonChildInternal.leftUnordered P).convexHull_eq_closedInterior]
    rw [leftUnordered_range]
    exact congrArg (convexHull ℝ) hL
  have hright : s.rightChild.simplex.closedInterior =
      convexHull ℝ (B ∪ {m, b}) := by
    change ((HDStevensonChildInternal.rightUnordered P).reindex
      (HDStevensonChildInternal.rightPerm s.kind).symm).closedInterior = _
    rw [Affine.Simplex.closedInterior_reindex]
    rw [← (HDStevensonChildInternal.rightUnordered P).convexHull_eq_closedInterior]
    rw [rightUnordered_range]
    exact congrArg (convexHull ℝ) hR
  calc
    P.closedInterior = convexHull ℝ S := (P.convexHull_eq_closedInterior).symm
    _ = convexHull ℝ (B ∪ {a, b}) := by rw [← hS]
    _ = convexHull ℝ (B ∪ {a, m}) ∪
        convexHull ℝ (B ∪ {m, b}) := convexHull_midpoint_partition B hB a b
    _ = _ := by rw [← hleft, ← hright]

/-- Every finite split tree covers its parent simplex by the physical cells
at its reachable leaves, independently of whether those leaves are conforming. -/
theorem hdTree_leafCells_cover_parent {n : ℕ} (hn : 2 ≤ n)
    (s : HDTaggedSimplex n) (tree : BinaryTree Unit) :
    (⋃ path ∈ HDTreeLeafPaths tree,
      (s.descendant path).simplex.closedInterior) =
      s.simplex.closedInterior := by
  induction tree generalizing s with
  | nil =>
      ext x
      simp [HDTreeLeafPaths, HDTaggedSimplex.descendant]
  | node _ left right hleft hright =>
      have hsplit :
          (⋃ path ∈ HDTreeLeafPaths (BinaryTree.node () left right),
            (s.descendant path).simplex.closedInterior) =
            (⋃ path ∈ HDTreeLeafPaths left,
              (s.leftChild.descendant path).simplex.closedInterior) ∪
            (⋃ path ∈ HDTreeLeafPaths right,
              (s.rightChild.descendant path).simplex.closedInterior) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, HDTreeLeafPaths, List.mem_append,
          List.mem_map]
        constructor
        · rintro ⟨path, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), hx⟩
          · left
            refine ⟨a, ha, ?_⟩
            simpa [HDTaggedSimplex.descendant,
              HDTaggedSimplex.selectedChild] using hx
          · right
            refine ⟨b, hb, ?_⟩
            simpa [HDTaggedSimplex.descendant,
              HDTaggedSimplex.selectedChild] using hx
        · rintro (⟨a, ha, hx⟩ | ⟨b, hb, hx⟩)
          · refine ⟨false :: a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
            simpa [HDTaggedSimplex.descendant,
              HDTaggedSimplex.selectedChild] using hx
          · refine ⟨true :: b, Or.inr ⟨b, hb, rfl⟩, ?_⟩
            simpa [HDTaggedSimplex.descendant,
              HDTaggedSimplex.selectedChild] using hx
      rw [hsplit, hleft s.leftChild, hright s.rightChild]
      exact (hdTaggedSimplex_children_cover_parent hn s).symm

/-- The physical cells at the leaves of every finite raw selection still
cover the same closed polyhedral domain. Conformity is a separate condition. -/
theorem hdRawForestMesh_leafCells_cover_domain {n r : ℕ}
    (hn : 2 ≤ n) {Ω : Set (HDPoint n)} (F : HDInitial n r Ω)
    (M : HDRawForestMesh F) :
    (⋃ node ∈ M.leafNodes, (F.evalNode node).simplex.closedInterior) =
      closure Ω := by
  calc
    (⋃ node ∈ M.leafNodes, (F.evalNode node).simplex.closedInterior) =
        ⋃ i : Fin r, ⋃ path ∈ HDTreeLeafPaths (M.refinement i),
          ((F.val i).descendant path).simplex.closedInterior := by
        ext x
        simp [HDRawForestMesh.leafNodes, HDInitial.evalNode]
    _ = ⋃ i : Fin r, (F.val i).simplex.closedInterior := by
        simp_rw [hdTree_leafCells_cover_parent hn]
    _ = closure Ω := F.rootCells_eq_closure

end SpaceTimeOptimality.Optimality
