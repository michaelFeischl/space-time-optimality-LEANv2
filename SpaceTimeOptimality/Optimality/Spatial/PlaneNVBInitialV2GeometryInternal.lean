module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Closed root coverage and disjoint interiors for a planar NVB V2 initial triangulation
-/

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

private theorem TwoDimNVBTriangle.closedInterior_regularClosed
    (t : TwoDimNVBTriangle) :
    closure (interior t.triangle.closedInterior) = t.triangle.closedInterior := by
  have hc : Convex ℝ t.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hi : (interior t.triangle.closedInterior).Nonempty := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact t.triangle.isClosed_closedInterior.closure_eq

private noncomputable def TwoDimNVBTriangle.rootBasis
    (t : TwoDimNVBTriangle) : AffineBasis (Fin 3) ℝ NVBPlane :=
  ⟨t.triangle.points, t.triangle.independent,
    t.triangle.affineSpan_eq_top (by simp [NVBPlane])⟩

private theorem TwoDimNVBTriangle.rootBasis_coord_vertex
    (t : TwoDimNVBTriangle) (i j : Fin 3) :
    t.rootBasis.coord i (t.triangle.points j) = if i = j then 1 else 0 := by
  change t.rootBasis.coord i (t.rootBasis j) = _
  exact t.rootBasis.coord_apply i j

private theorem TwoDimNVBTriangle.rootBasis_coord_pos_of_mem_interior
    (t : TwoDimNVBTriangle) (i : Fin 3) {x : NVBPlane}
    (hx : x ∈ t.triangle.interior) : 0 < t.rootBasis.coord i x := by
  obtain ⟨w, hw, hI, hrep⟩ := hx
  have hcoord : t.rootBasis.coord i x = w i := by
    rw [← hrep]
    change t.rootBasis.coord i
      (Finset.univ.affineCombination ℝ t.rootBasis w) = w i
    exact t.rootBasis.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  rw [hcoord]
  exact (hI i).1

/-- The finite closed initial triangles cover exactly the closure of the domain. -/
theorem PlaneNVBInitialV2.closed_root_cells_eq_closure_domain
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    (⋃ i : Fin r, (a.val i).triangle.closedInterior) = closure Ω := by
  let U : Set NVBPlane := ⋃ i : Fin r, (a.val i).triangle.closedInterior
  have hΩ : Ω = interior U := a.property.2.1
  have hclosed : IsClosed U :=
    isClosed_iUnion_of_finite (fun i : Fin r => (a.val i).triangle.isClosed_closedInterior)
  have hforward : closure Ω ⊆ U := by
    rw [hΩ]
    exact (closure_mono interior_subset).trans_eq hclosed.closure_eq
  have hreverse : U ⊆ closure Ω := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hΩ]
    have hcell : x ∈ closure (interior (a.val i).triangle.closedInterior) := by
      rw [(a.val i).closedInterior_regularClosed]
      exact hi
    exact closure_mono (interior_mono (subset_iUnion _ i)) hcell
  exact Set.Subset.antisymm hreverse hforward

/-- Distinct initial roots have disjoint open simplex interiors. -/
theorem PlaneNVBInitialV2.roots_interior_disjoint
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    {i j : Fin r} (hij : i ≠ j) :
    Disjoint (a.val i).triangle.interior (a.val j).triangle.interior := by
  let t := a.val i
  let u := a.val j
  have hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ (Set.range t.triangle.points ∩ Set.range u.triangle.points) :=
    a.property.2.2.1 i j hij
  have hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior :=
    a.property.2.2.2.1 i j hij
  have hrange : Set.range t.triangle.points ≠ Set.range u.triangle.points := by
    intro heq
    apply hdistinct
    rw [← Affine.Simplex.convexHull_eq_closedInterior,
      ← Affine.Simplex.convexHull_eq_closedInterior, heq]
  have hnotSub : ¬ Set.range t.triangle.points ⊆ Set.range u.triangle.points := by
    intro hsub
    exact hrange
      (t.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub)
  obtain ⟨z, ⟨k, rfl⟩, hmissing⟩ := Set.not_subset.mp hnotSub
  have hzeroConvex : Convex ℝ {x : NVBPlane | t.rootBasis.coord k x = 0} :=
    (convex_singleton (0 : ℝ)).affine_preimage (t.rootBasis.coord k)
  have hzeroVertices :
      Set.range t.triangle.points ∩ Set.range u.triangle.points ⊆
        {x : NVBPlane | t.rootBasis.coord k x = 0} := by
    intro x hx
    obtain ⟨m, rfl⟩ := hx.1
    have hmk : m ≠ k := by
      intro h
      subst m
      exact hmissing hx.2
    simp [t.rootBasis_coord_vertex, hmk.symm]
  have hzeroHull := convexHull_min hzeroVertices hzeroConvex
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hxface : x ∈ t.triangle.closedInterior ∩ u.triangle.closedInterior :=
    ⟨t.triangle.interior_subset_closedInterior hxi,
      u.triangle.interior_subset_closedInterior hxj⟩
  have hz : t.rootBasis.coord k x = 0 := hzeroHull (hface ▸ hxface)
  exact (ne_of_gt (t.rootBasis_coord_pos_of_mem_interior k hxi)) hz

/-- Distinct initial physical root cells have disjoint topological interiors. -/
theorem PlaneNVBInitialV2.root_cell_interiors_disjoint
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    {i j : Fin r} (hij : i ≠ j) :
    Disjoint (interior (a.val i).triangle.closedInterior)
      (interior (a.val j).triangle.closedInterior) := by
  let t := a.val i
  let u := a.val j
  have hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ (Set.range t.triangle.points ∩ Set.range u.triangle.points) :=
    a.property.2.2.1 i j hij
  have hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior :=
    a.property.2.2.2.1 i j hij
  have hrange : Set.range t.triangle.points ≠ Set.range u.triangle.points := by
    intro heq
    apply hdistinct
    rw [← Affine.Simplex.convexHull_eq_closedInterior,
      ← Affine.Simplex.convexHull_eq_closedInterior, heq]
  have hnotSub : ¬ Set.range t.triangle.points ⊆ Set.range u.triangle.points := by
    intro hsub
    exact hrange
      (t.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub)
  obtain ⟨z, ⟨k, rfl⟩, hmissing⟩ := Set.not_subset.mp hnotSub
  have hzeroConvex : Convex ℝ {x : NVBPlane | t.rootBasis.coord k x = 0} :=
    (convex_singleton (0 : ℝ)).affine_preimage (t.rootBasis.coord k)
  have hzeroVertices :
      Set.range t.triangle.points ∩ Set.range u.triangle.points ⊆
        {x : NVBPlane | t.rootBasis.coord k x = 0} := by
    intro x hx
    obtain ⟨m, rfl⟩ := hx.1
    have hmk : m ≠ k := by
      intro h
      subst m
      exact hmissing hx.2
    simp [t.rootBasis_coord_vertex, hmk.symm]
  have hzeroHull := convexHull_min hzeroVertices hzeroConvex
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hxface : x ∈ t.triangle.closedInterior ∩ u.triangle.closedInterior :=
    ⟨interior_subset hxi, interior_subset hxj⟩
  have hz : t.rootBasis.coord k x = 0 := hzeroHull (hface ▸ hxface)
  have hcellEq : t.triangle.closedInterior =
      convexHull ℝ (Set.range t.rootBasis) := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    rfl
  have hpos : 0 < t.rootBasis.coord k x := by
    rw [hcellEq, t.rootBasis.interior_convexHull] at hxi
    exact hxi k
  exact (ne_of_gt hpos) hz

/-- The unsplit V2 roots satisfy exactly the physical face-to-face condition
used by the planar mesh conformity predicate, without constructing a V2 mesh. -/
theorem PlaneNVBInitialV2.initial_roots_physically_conforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) :
    (a.val i).triangle.closedInterior ≠ (a.val j).triangle.closedInterior ∧
      (a.val i).triangle.closedInterior ∩
          (a.val j).triangle.closedInterior =
        convexHull ℝ
          (Set.range (a.val i).triangle.points ∩
            Set.range (a.val j).triangle.points) := by
  exact ⟨a.property.2.2.2.1 i j hij, a.property.2.2.1 i j hij⟩

end SpaceTimeOptimality.Optimality
