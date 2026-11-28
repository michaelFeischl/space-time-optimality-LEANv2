module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2SharedEdgeInternal

/-!
# V2 first-generation cross-root nonrefinement-edge incidence
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

private theorem convexHull_inter_of_subset_independent
    {E A B : Set NVBPlane}
    (hind : AffineIndependent ℝ (fun x : E => (x : NVBPlane)))
    (hfin : E.Finite) (hA : A ⊆ E) (hB : B ⊆ E) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  classical
  let s : Finset NVBPlane := hfin.toFinset
  let t₁ : Finset NVBPlane := (hfin.subset hA).toFinset
  let t₂ : Finset NVBPlane := (hfin.subset hB).toFinset
  have hs : AffineIndependent ℝ (fun x : s => (x : NVBPlane)) := by
    have hsset : (s : Set NVBPlane) = E := by simp [s]
    change AffineIndependent ℝ (fun x : (s : Set NVBPlane) => (x : NVBPlane))
    rw [hsset]
    exact hind
  have ht₁ : t₁ ⊆ s := by
    intro x hx
    have hxA : x ∈ A := by simpa [t₁] using hx
    simpa [s] using hA hxA
  have ht₂ : t₂ ⊆ s := by
    intro x hx
    have hxB : x ∈ B := by simpa [t₂] using hx
    simpa [s] using hB hxB
  have h := hs.convexHull_inter ht₁ ht₂
  simpa only [t₁, t₂, Set.Finite.coe_toFinset, Finset.coe_inter] using h.symm

namespace TwoDimNVBTriangle

private theorem two_vertices_are_parent_edge (t : TwoDimNVBTriangle)
    (E : Set NVBPlane) (hsub : E ⊆ Set.range t.triangle.points)
    (hcard : E.ncard = 2) :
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

/-- On the first nonrefinement side, the selected child trace is precisely
the convex hull of the actual selected child vertices on that side. -/
theorem selectedChild_first_side_trace_eq_vertex_hull
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      convexHull ℝ
        (Set.range (t.selectedChild side).triangle.points ∩
          segment ℝ (t.triangle.points 0) (t.triangle.points 1)) := by
  rw [t.selectedChild_inter_first_parent_side,
    t.selectedChild_vertices_on_first_parent_side]
  cases side
  · simp only [Bool.false_eq_true, ite_false, convexHull_pair]
  · simp only [ite_true, convexHull_singleton]

/-- On the second nonrefinement side, the selected child trace is precisely
the convex hull of the actual selected child vertices on that side. -/
theorem selectedChild_second_side_trace_eq_vertex_hull
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      convexHull ℝ
        (Set.range (t.selectedChild side).triangle.points ∩
          segment ℝ (t.triangle.points 1) (t.triangle.points 2)) := by
  rw [t.selectedChild_inter_second_parent_side,
    t.selectedChild_vertices_on_second_parent_side]
  cases side
  · simp only [Bool.false_eq_true, ite_false, convexHull_singleton]
  · simp only [ite_true, convexHull_pair]

/-- An unrefined shared parent edge has an exact selected-child trace and
all selected child vertices on that trace are old parent edge endpoints. -/
theorem selectedChild_nonrefinement_edge_trace_and_vertices
    (t : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hE : E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 1, t.triangle.points 2})
    (side : Bool) :
    ((t.selectedChild side).triangle.closedInterior ∩ convexHull ℝ E =
      convexHull ℝ (Set.range (t.selectedChild side).triangle.points ∩
        convexHull ℝ E)) ∧
    (Set.range (t.selectedChild side).triangle.points ∩ convexHull ℝ E ⊆ E) := by
  rcases hE with hE | hE
  · subst E
    rw [convexHull_pair]
    constructor
    · exact t.selectedChild_first_side_trace_eq_vertex_hull side
    · rw [t.selectedChild_vertices_on_first_parent_side]
      cases side <;> simp
  · subst E
    rw [convexHull_pair]
    constructor
    · exact t.selectedChild_second_side_trace_eq_vertex_hull side
    · rw [t.selectedChild_vertices_on_second_parent_side]
      cases side <;> simp

end TwoDimNVBTriangle

namespace PlaneNVBInitialV2

/-- All first-child pairings over a shared initial full edge that is a
nonrefinement edge of both corrected V2 roots satisfy the exact physical
face-to-face predicate. -/
theorem uniformOne_shared_nonrefinement_children_conforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) ≠
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let E : Set NVBPlane := Set.range (a.val i).triangle.points ∩
    Set.range (a.val j).triangle.points
  let F : Set NVBPlane := convexHull ℝ E
  let T := ((a.val i).selectedChild side).triangle
  let U := ((a.val j).selectedChild otherSide).triangle
  let A : Set NVBPlane := Set.range T.points ∩ F
  let B : Set NVBPlane := Set.range U.points ∩ F
  have hEiAll := (a.val i).two_vertices_are_parent_edge E
    (Set.inter_subset_left : E ⊆ Set.range (a.val i).triangle.points) hcard
  have hEi : E = {(a.val i).triangle.points 0, (a.val i).triangle.points 1} ∨
      E = {(a.val i).triangle.points 1, (a.val i).triangle.points 2} := by
    rcases hEiAll with h | h | h
    · exact Or.inl h
    · exact (hi h.symm).elim
    · exact Or.inr h
  have hj : ({(a.val j).triangle.points 0,
        (a.val j).triangle.points 2} : Set NVBPlane) ≠ E := by
    intro h
    exact hi ((a.uniformOne_matching_refinement_edge i j hij hcard).mpr h)
  have hEjAll := (a.val j).two_vertices_are_parent_edge E
    (Set.inter_subset_right : E ⊆ Set.range (a.val j).triangle.points) hcard
  have hEj : E = {(a.val j).triangle.points 0, (a.val j).triangle.points 1} ∨
      E = {(a.val j).triangle.points 1, (a.val j).triangle.points 2} := by
    rcases hEjAll with h | h | h
    · exact Or.inl h
    · exact (hj h.symm).elim
    · exact Or.inr h
  have htraceI := (a.val i).selectedChild_nonrefinement_edge_trace_and_vertices
    E hEi side
  have htraceJ := (a.val j).selectedChild_nonrefinement_edge_trace_and_vertices
    E hEj otherSide
  have hind : AffineIndependent ℝ (fun x : E => (x : NVBPlane)) :=
    (a.val i).triangle.independent.range.mono Set.inter_subset_left
  have hfin : E.Finite := (Set.finite_range _).inter_of_left _
  have hface : T.closedInterior ∩ U.closedInterior ⊆ F := by
    exact a.uniformOne_child_inter_subset_initial_face i j hij side otherSide
  have htraceInter : T.closedInterior ∩ U.closedInterior =
      (T.closedInterior ∩ F) ∩ (U.closedInterior ∩ F) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, hface hx⟩, ⟨hx.2, hface hx⟩⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  have hcommon : A ∩ B = Set.range T.points ∩ Set.range U.points := by
    ext x
    constructor
    · rintro ⟨⟨hTi, _⟩, ⟨hUj, _⟩⟩
      exact ⟨hTi, hUj⟩
    · intro hx
      have hxTi : x ∈ T.closedInterior := by
        obtain ⟨k, hk⟩ := hx.1
        rw [← hk]
        exact T.point_mem_closedInterior k
      have hxUj : x ∈ U.closedInterior := by
        obtain ⟨k, hk⟩ := hx.2
        rw [← hk]
        exact U.point_mem_closedInterior k
      have hxF := hface ⟨hxTi, hxUj⟩
      exact ⟨⟨hx.1, hxF⟩, ⟨hx.2, hxF⟩⟩
  constructor
  · exact a.uniformOne_crossRoot_children_closedInterior_ne i j hij side otherSide
  · calc
      T.closedInterior ∩ U.closedInterior =
          (T.closedInterior ∩ F) ∩ (U.closedInterior ∩ F) := htraceInter
      _ = convexHull ℝ A ∩ convexHull ℝ B := by rw [htraceI.1, htraceJ.1]
      _ = convexHull ℝ (A ∩ B) :=
        convexHull_inter_of_subset_independent hind hfin htraceI.2 htraceJ.2
      _ = convexHull ℝ (Set.range T.points ∩ Set.range U.points) := by rw [hcommon]

end PlaneNVBInitialV2

end SpaceTimeOptimality.Optimality
