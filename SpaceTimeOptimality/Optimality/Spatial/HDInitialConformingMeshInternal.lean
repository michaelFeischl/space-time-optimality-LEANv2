module

public import SpaceTimeOptimality.Optimality.Spatial.HDConformingLeafMeshInternal
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Initial finite tagged roots form an actual conforming leaf selection. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem hd_simplex_closedInterior_eq_closure_interior {n : ℕ}
    (s : Affine.Simplex ℝ (HDPoint n) n) :
    s.closedInterior = closure (interior s.closedInterior) := by
  have hconv : Convex ℝ s.closedInterior := by
    rw [← s.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hnonempty : (interior s.closedInterior).Nonempty := by
    rw [← s.convexHull_eq_closedInterior]
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact s.affineSpan_eq_top (by simp [HDPoint])
  have h := hconv.closure_interior_eq_closure_of_nonempty_interior hnonempty
  rw [s.isClosed_closedInterior.closure_eq] at h
  exact h.symm

namespace HDInitial

/-- The finite closed root cells equal the closure of the open polyhedral domain. -/
theorem rootCells_eq_closure {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) :
    (⋃ i : Fin r, (F.val i).simplex.closedInterior) = closure Ω := by
  obtain ⟨_, _, _, _, hΩ, _, _⟩ := F.property
  let U : Set (HDPoint n) := ⋃ i : Fin r, (F.val i).simplex.closedInterior
  have hclosedU : IsClosed U := by
    dsimp [U]
    apply isClosed_iUnion_of_finite
    intro i
    exact (F.val i).simplex.isClosed_closedInterior
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ U at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hsub : interior (F.val i).simplex.closedInterior ⊆ Ω := by
      intro y hy
      have hU : y ∈ interior U :=
        interior_mono (by
          intro z hz
          exact Set.mem_iUnion.mpr ⟨i, hz⟩) hy
      exact (Set.ext_iff.mp hΩ y).2 hU
    rw [hd_simplex_closedInterior_eq_closure_interior] at hi
    exact closure_mono hsub hi
  · change closure Ω ⊆ U
    apply closure_minimal
    · intro x hx
      exact interior_subset ((Set.ext_iff.mp hΩ x).1 hx)
    · exact hclosedU

/-- The raw forest selection with no root bisected. -/
def rawRootMesh {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) : HDRawForestMesh F :=
  ⟨fun _ => .nil⟩

/-- Its enumerated leaves are exactly the original tagged root addresses. -/
theorem rawRootMesh_leafNodes {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) :
    (F.rawRootMesh).leafNodes =
      Finset.univ.image (fun i : Fin r => HDNode.mk i []) := by
  ext node
  simp [HDRawForestMesh.leafNodes, rawRootMesh, HDTreeLeafPaths, eq_comm]

/-- The original tagged triangulation is a genuine conforming leaf mesh.
No uniform-generation, shape, star, or patch conclusion is used here. -/
theorem rawRootMesh_isConforming {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) : F.rawRootMesh.IsConforming := by
  unfold HDRawForestMesh.IsConforming
  constructor
  · simpa [F.rawRootMesh_leafNodes, HDInitial.evalNode,
      HDTaggedSimplex.descendant] using F.rootCells_eq_closure
  · intro node hnode other hother hne
    rw [F.rawRootMesh_leafNodes] at hnode hother
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hnode
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hother
    have hij : i ≠ j := by
      intro heq
      subst j
      exact hne rfl
    obtain ⟨_, _, _, _, _, hface, hdistinct⟩ := F.property
    constructor
    · simpa [HDInitial.evalNode, HDTaggedSimplex.descendant] using
        hdistinct i j hij
    · simpa [HDInitial.evalNode, HDTaggedSimplex.descendant] using
        hface i j hij

/-- Inhabitedness of the exact conforming finite-leaf subtype follows from
the installed initial triangulation, rather than a new mesh assumption. -/
noncomputable def conformingRootMesh {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) : HDConformingLeafMesh F :=
  ⟨F.rawRootMesh, F.rawRootMesh_isConforming⟩

end HDInitial

end SpaceTimeOptimality.Optimality
