module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2UntaggedMatchingInternal

/-!
# One simultaneous planar NVB generation preserves matching labels

This is a generic two-parent geometric step. Its premises are the exact
conformity and matching properties of the current generation, to be supplied
by induction from the corrected V2 initial data.
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset_parent_step
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

private theorem common_vertices_ncard_lt_three
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior) :
    (Set.range t.triangle.points ∩ Set.range u.triangle.points).ncard < 3 := by
  let E := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hproper : E ⊂ Set.range t.triangle.points := by
    apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · exact Set.inter_subset_left
    · intro heq
      have hsub : Set.range t.triangle.points ⊆ Set.range u.triangle.points := by
        rw [← heq]
        exact Set.inter_subset_right
      have hrange : Set.range t.triangle.points = Set.range u.triangle.points :=
        t.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
      apply hdistinct
      rw [← Affine.Simplex.convexHull_eq_closedInterior,
        ← Affine.Simplex.convexHull_eq_closedInterior, hrange]
  have hcard : (Set.range t.triangle.points).ncard = 3 := by
    rw [Set.ncard_range_of_injective t.triangle.independent.injective]
    norm_num
  simpa only [hcard] using Set.ncard_lt_ncard hproper

private theorem two_vertices_are_parent_edge
    (t : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hsub : E ⊆ Set.range t.triangle.points) (hcard : E.ncard = 2) :
    E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 0, t.triangle.points 2} ∨
      E = {t.triangle.points 1, t.triangle.points 2} := by
  obtain ⟨x, y, hxy, hE⟩ := Set.ncard_eq_two.mp hcard
  rw [hE] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub (by simp : x ∈ ({x, y} : Set NVBPlane))
  obtain ⟨j, hj⟩ := hsub (by simp : y ∈ ({x, y} : Set NVBPlane))
  subst x
  subst y
  fin_cases i <;> fin_cases j <;> simp_all [Set.pair_comm]
  all_goals exact Or.inl (Set.pair_comm _ _)

private theorem midpoint_eq_of_refinement_pair_eq (t u : TwoDimNVBTriangle)
    (hpair : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
      {u.triangle.points 0, u.triangle.points 2}) :
    t.edgeMidpoint = u.edgeMidpoint := by
  rw [t.edgeMidpoint_eq_midpoint, u.edgeMidpoint_eq_midpoint]
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨h0, h2⟩ | ⟨h02, h20⟩
  · rw [h0, h2]
  · rw [h02, h20]
    exact midpoint_comm _ _

/-- Exact matching-label preservation for one pair of selected children
from two distinct conforming, matching parents. -/
theorem matching_of_selectedChildren_of_matching_parents
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hmatch :
      (Set.range t.triangle.points ∩ Set.range u.triangle.points).ncard = 2 →
        (({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
          (Set.range t.triangle.points ∩ Set.range u.triangle.points) ↔
         ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) =
          (Set.range t.triangle.points ∩ Set.range u.triangle.points)))
    (side otherSide : Bool)
    (hchildcard : (Set.range (t.selectedChild side).triangle.points ∩
      Set.range (u.selectedChild otherSide).triangle.points).ncard = 2) :
    (({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) =
      (Set.range (t.selectedChild side).triangle.points ∩
        Set.range (u.selectedChild otherSide).triangle.points) ↔
     ({(u.selectedChild otherSide).triangle.points 0,
        (u.selectedChild otherSide).triangle.points 2} : Set NVBPlane) =
      (Set.range (t.selectedChild side).triangle.points ∩
        Set.range (u.selectedChild otherSide).triangle.points)) := by
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  let C : Set NVBPlane := Set.range (t.selectedChild side).triangle.points ∩
    Set.range (u.selectedChild otherSide).triangle.points
  have hlt : E.ncard < 3 := t.common_vertices_ncard_lt_three u hdistinct
  have hCF : C ⊆ convexHull ℝ E := by
    intro x hx
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hx
    have hpCell : x ∈ (t.selectedChild side).triangle.closedInterior := by
      rw [← hp]
      exact (t.selectedChild side).triangle.point_mem_closedInterior p
    have hqCell : x ∈ (u.selectedChild otherSide).triangle.closedInterior := by
      rw [← hq]
      exact (u.selectedChild otherSide).triangle.point_mem_closedInterior q
    rw [← hface]
    exact ⟨t.selectedChild_cell_subset_parent_step side hpCell,
      u.selectedChild_cell_subset_parent_step otherSide hqCell⟩
  have hfin : E.Finite := (Set.finite_range _).inter_of_left _
  have hcard : E.ncard = 2 := by
    interval_cases hEcard : E.ncard
    · have hEempty : E = ∅ := (Set.ncard_eq_zero hfin).mp hEcard
      have hCempty : C = ∅ := by
        apply Set.Subset.antisymm
        · simpa [hEempty] using hCF
        · exact Set.empty_subset _
      have hCcard : C.ncard = 0 := by rw [hCempty]; simp
      change C.ncard = 2 at hchildcard
      omega
    · obtain ⟨v, hEsingle⟩ := Set.ncard_eq_one.mp hEcard
      have hCsub : C ⊆ ({v} : Set NVBPlane) := by
        simpa [hEsingle] using hCF
      have hCle : C.ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hCsub (Set.finite_singleton v)
      change C.ncard = 2 at hchildcard
      omega
    · rfl
  by_cases ht : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) = E
  · have hu := (hmatch hcard).mp ht
    have hmid := midpoint_eq_of_refinement_pair_eq t u (ht.trans hu.symm)
    exact iff_of_false
      (t.selectedChildren_matching_of_shared_parent_midpoint u hmid side otherSide).1
      (t.selectedChildren_matching_of_shared_parent_midpoint u hmid side otherSide).2
  · have hu : ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) ≠ E := by
      intro h
      exact ht ((hmatch hcard).mpr h)
    have hEtAll := t.two_vertices_are_parent_edge E Set.inter_subset_left hcard
    have hEuAll := u.two_vertices_are_parent_edge E Set.inter_subset_right hcard
    have hEt : E = {t.triangle.points 0, t.triangle.points 1} ∨
        E = {t.triangle.points 1, t.triangle.points 2} := by
      rcases hEtAll with h | h | h
      · exact Or.inl h
      · exact (ht h.symm).elim
      · exact Or.inr h
    have hEu : E = {u.triangle.points 0, u.triangle.points 1} ∨
        E = {u.triangle.points 1, u.triangle.points 2} := by
      rcases hEuAll with h | h | h
      · exact Or.inl h
      · exact (hu h.symm).elim
      · exact Or.inr h
    exact t.selectedChildren_matching_of_shared_untagged_parent_edge
      u E rfl hcard hface hEt hEu side otherSide hchildcard

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
