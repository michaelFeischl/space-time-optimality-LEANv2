module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2MatchingStepInternal

/-!
# Generic physical face conformity after one planar NVB split

The hypotheses below are the exact current-generation conformity and matching
invariant. This module does not assume conformity of the next generation.
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private noncomputable def faceBasis (t : TwoDimNVBTriangle) :
    AffineBasis (Fin 3) ℝ NVBPlane :=
  ⟨t.triangle.points, t.triangle.independent,
    t.triangle.affineSpan_eq_top (by simp [NVBPlane])⟩

private theorem faceBasis_coord_vertex (t : TwoDimNVBTriangle)
    (i j : Fin 3) :
    t.faceBasis.coord i (t.triangle.points j) = if i = j then 1 else 0 := by
  change t.faceBasis.coord i (t.faceBasis j) = _
  exact t.faceBasis.coord_apply i j

/-- Two distinct physically conforming parent triangles have disjoint
topological interiors of their closed cells. -/
private theorem parent_cell_interiors_disjoint
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points)) :
    Disjoint (interior t.triangle.closedInterior)
      (interior u.triangle.closedInterior) := by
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
  have hzeroConvex : Convex ℝ {x : NVBPlane | t.faceBasis.coord k x = 0} :=
    (convex_singleton (0 : ℝ)).affine_preimage (t.faceBasis.coord k)
  have hzeroVertices :
      Set.range t.triangle.points ∩ Set.range u.triangle.points ⊆
        {x : NVBPlane | t.faceBasis.coord k x = 0} := by
    intro x hx
    obtain ⟨m, rfl⟩ := hx.1
    have hmk : m ≠ k := by
      intro h
      subst m
      exact hmissing hx.2
    simp [t.faceBasis_coord_vertex, hmk.symm]
  have hzeroHull := convexHull_min hzeroVertices hzeroConvex
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hxface : x ∈ t.triangle.closedInterior ∩ u.triangle.closedInterior :=
    ⟨interior_subset hxi, interior_subset hxj⟩
  have hz : t.faceBasis.coord k x = 0 := hzeroHull (hface ▸ hxface)
  have hcellEq : t.triangle.closedInterior =
      convexHull ℝ (Set.range t.faceBasis) := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    rfl
  have hpos : 0 < t.faceBasis.coord k x := by
    rw [hcellEq, t.faceBasis.interior_convexHull] at hxi
    exact hxi k
  exact (ne_of_gt hpos) hz

private theorem selectedChild_cell_interior_nonempty
    (t : TwoDimNVBTriangle) (side : Bool) :
    (interior (t.selectedChild side).triangle.closedInterior).Nonempty := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    ((t.selectedChild side).triangle.affineSpan_eq_top (by simp [NVBPlane]))

private theorem selectedChild_cell_subset_parent_face
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

/-- Any two children of distinct physically conforming parents have
distinct closed physical cells. -/
theorem selectedChildren_closedInterior_ne_of_parent_conforming
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
      (u.selectedChild otherSide).triangle.closedInterior := by
  intro heq
  obtain ⟨x, hx⟩ := t.selectedChild_cell_interior_nonempty side
  have ht : x ∈ interior t.triangle.closedInterior :=
    interior_mono (t.selectedChild_cell_subset_parent_face side) hx
  have hu : x ∈ interior u.triangle.closedInterior :=
    interior_mono (u.selectedChild_cell_subset_parent_face otherSide)
      (by rw [← heq]; exact hx)
  exact (Set.disjoint_left.mp (parent_cell_interiors_disjoint t u hdistinct hface)) ht hu

/-- The child intersection is confined to the exact parent common face. -/
theorem selectedChildren_inter_subset_parent_face
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        (u.selectedChild otherSide).triangle.closedInterior ⊆
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points) := by
  rw [← hface]
  exact Set.inter_subset_inter
    (t.selectedChild_cell_subset_parent_face side)
    (u.selectedChild_cell_subset_parent_face otherSide)

/-- Empty parent common vertex set gives the exact empty child common face. -/
theorem selectedChildren_conforming_of_no_common_parent_vertex
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hempty : Set.range t.triangle.points ∩ Set.range u.triangle.points = ∅)
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) := by
  let T := (t.selectedChild side).triangle
  let U := (u.selectedChild otherSide).triangle
  have hdisjoint : T.closedInterior ∩ U.closedInterior = ∅ := by
    apply Set.Subset.antisymm
    · simpa [hempty] using t.selectedChildren_inter_subset_parent_face u hface side otherSide
    · exact Set.empty_subset _
  have hcommon : Set.range T.points ∩ Set.range U.points = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hx
      have hinside : x ∈ T.closedInterior ∩ U.closedInterior := by
        constructor
        · rw [← hp]
          exact T.point_mem_closedInterior p
        · rw [← hq]
          exact U.point_mem_closedInterior q
      rw [hdisjoint] at hinside
      exact hinside.elim
    · exact Set.empty_subset _
  constructor
  · exact t.selectedChildren_closedInterior_ne_of_parent_conforming u
      hdistinct hface side otherSide
  · change T.closedInterior ∩ U.closedInterior =
      convexHull ℝ (Set.range T.points ∩ Set.range U.points)
    simpa [hcommon] using hdisjoint

/-- A singleton parent common face gives the exact singleton or empty child
common face, as determined by actual child vertices. -/
theorem selectedChildren_conforming_of_one_common_parent_vertex
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (v : NVBPlane)
    (hvertices : Set.range t.triangle.points ∩
      Set.range u.triangle.points = {v})
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) := by
  let T := (t.selectedChild side).triangle
  let U := (u.selectedChild otherSide).triangle
  have hsubset : T.closedInterior ∩ U.closedInterior ⊆ {v} := by
    simpa only [hvertices, convexHull_singleton] using
      t.selectedChildren_inter_subset_parent_face u hface side otherSide
  have hvroots : v ∈ Set.range t.triangle.points ∩
      Set.range u.triangle.points := by
    rw [hvertices]
    simp
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hvroots
  have hfaceChild : T.closedInterior ∩ U.closedInterior =
      convexHull ℝ (Set.range T.points ∩ Set.range U.points) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxv : x = v := Set.mem_singleton_iff.mp (hsubset hx)
      subst x
      have hTp : t.triangle.points p ∈ T.closedInterior := by
        simpa only [hp] using hx.1
      have hUq : u.triangle.points q ∈ U.closedInterior := by
        simpa only [hq] using hx.2
      have hvT : v ∈ Set.range T.points := by
        simpa only [hp] using
          (t.parent_vertex_mem_selectedChild_iff_vertex_v2 side p).mp hTp
      have hvU : v ∈ Set.range U.points := by
        simpa only [hq] using
          (u.parent_vertex_mem_selectedChild_iff_vertex_v2 otherSide q).mp hUq
      exact subset_convexHull ℝ _ ⟨hvT, hvU⟩
    · intro x hx
      constructor
      · have h := convexHull_mono (Set.inter_subset_left :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range T.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
      · have h := convexHull_mono (Set.inter_subset_right :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range U.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  exact ⟨t.selectedChildren_closedInterior_ne_of_parent_conforming u
      hdistinct hface side otherSide, hfaceChild⟩

private theorem convexHull_inter_of_subset_independent_face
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

/-- Generic physical child-face conformity when the two parents share an
untagged full edge. -/
theorem selectedChildren_conforming_of_shared_nonrefinement_parent_edge
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (E : Set NVBPlane)
    (hE : E = Set.range t.triangle.points ∩ Set.range u.triangle.points)
    (ht : E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 1, t.triangle.points 2})
    (hu : E = {u.triangle.points 0, u.triangle.points 1} ∨
      E = {u.triangle.points 1, u.triangle.points 2})
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) := by
  let F : Set NVBPlane := convexHull ℝ E
  let T := (t.selectedChild side).triangle
  let U := (u.selectedChild otherSide).triangle
  let A : Set NVBPlane := Set.range T.points ∩ F
  let B : Set NVBPlane := Set.range U.points ∩ F
  have htraceT := t.selectedChild_nonrefinement_edge_trace_and_vertices E ht side
  have htraceU := u.selectedChild_nonrefinement_edge_trace_and_vertices E hu otherSide
  have hind : AffineIndependent ℝ (fun x : E => (x : NVBPlane)) := by
    rw [hE]
    exact t.triangle.independent.range.mono Set.inter_subset_left
  have hfin : E.Finite := by
    rw [hE]
    exact (Set.finite_range _).inter_of_left _
  have hfaceSubset : T.closedInterior ∩ U.closedInterior ⊆ F := by
    change (t.selectedChild side).triangle.closedInterior ∩
      (u.selectedChild otherSide).triangle.closedInterior ⊆ convexHull ℝ E
    rw [hE]
    exact t.selectedChildren_inter_subset_parent_face u hface side otherSide
  have htraceInter : T.closedInterior ∩ U.closedInterior =
      (T.closedInterior ∩ F) ∩ (U.closedInterior ∩ F) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, hfaceSubset hx⟩, ⟨hx.2, hfaceSubset hx⟩⟩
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
      have hxF := hfaceSubset ⟨hxTi, hxUj⟩
      exact ⟨⟨hx.1, hxF⟩, ⟨hx.2, hxF⟩⟩
  constructor
  · exact t.selectedChildren_closedInterior_ne_of_parent_conforming u
      hdistinct hface side otherSide
  · calc
      T.closedInterior ∩ U.closedInterior =
          (T.closedInterior ∩ F) ∩ (U.closedInterior ∩ F) := htraceInter
      _ = convexHull ℝ A ∩ convexHull ℝ B := by rw [htraceT.1, htraceU.1]
      _ = convexHull ℝ (A ∩ B) :=
        convexHull_inter_of_subset_independent_face hind hfin htraceT.2 htraceU.2
      _ = convexHull ℝ (Set.range T.points ∩ Set.range U.points) := by rw [hcommon]

private theorem midpoint_eq_of_refinement_pair_eq_face
    (t u : TwoDimNVBTriangle)
    (hpair : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
      {u.triangle.points 0, u.triangle.points 2}) :
    t.edgeMidpoint = u.edgeMidpoint := by
  rw [t.edgeMidpoint_eq_midpoint, u.edgeMidpoint_eq_midpoint]
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨h0, h2⟩ | ⟨h02, h20⟩
  · rw [h0, h2]
  · rw [h02, h20]
    exact midpoint_comm _ _

private theorem refinement_halves_inter_eq_midpoint_face
    (a c : NVBPlane) (hac : a ≠ c) :
    segment ℝ a (midpoint ℝ a c) ∩
        segment ℝ (midpoint ℝ a c) c =
      {midpoint ℝ a c} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hxleft, hxright⟩ := hx
    rw [segment_eq_image'] at hxleft hxright
    obtain ⟨s, hs, hsx⟩ := hxleft
    obtain ⟨q, hq, hqx⟩ := hxright
    have hm : midpoint ℝ a c = a + (1 / 2 : ℝ) • (c - a) := by
      rw [midpoint_eq_smul_add]
      norm_num [invOf_eq_inv]
      module
    have hleft : x = a + (s / 2) • (c - a) := by
      rw [← hsx, hm]
      simp only [smul_add, smul_sub, smul_smul]
      norm_num
      module
    have hright : x = a + ((1 + q) / 2) • (c - a) := by
      rw [← hqx, hm]
      simp only [smul_add, smul_sub, smul_smul]
      norm_num
      module
    have heq : s / 2 = (1 + q) / 2 := by
      apply smul_left_injective ℝ (sub_ne_zero.mpr hac.symm)
      exact add_left_cancel (hleft.symm.trans hright)
    have hsone : s = 1 := by linarith [hs.2, hq.1]
    rw [← hsx, hsone]
    change a + (1 : ℝ) • (midpoint ℝ a c - a) = midpoint ℝ a c
    module
  · intro x hx
    have h : x = midpoint ℝ a c := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩

/-- A pair of children above a common tagged parent edge meet exactly in
the intersection of their two half-edge traces, using the shared midpoint. -/
theorem selectedChildren_shared_refinement_inter_eq_traces
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (E : Set NVBPlane)
    (hE : E = Set.range t.triangle.points ∩ Set.range u.triangle.points)
    (ht : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) = E)
    (hu : ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) = E)
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        (u.selectedChild otherSide).triangle.closedInterior =
      (if side then segment ℝ t.edgeMidpoint (t.triangle.points 2)
        else segment ℝ (t.triangle.points 0) t.edgeMidpoint) ∩
      (if otherSide then segment ℝ t.edgeMidpoint (u.triangle.points 2)
        else segment ℝ (u.triangle.points 0) t.edgeMidpoint) := by
  let F := segment ℝ (t.triangle.points 0) (t.triangle.points 2)
  have hmid : t.edgeMidpoint = u.edgeMidpoint :=
    midpoint_eq_of_refinement_pair_eq_face t u (ht.trans hu.symm)
  have hsegment : segment ℝ (u.triangle.points 0) (u.triangle.points 2) = F := by
    calc
      segment ℝ (u.triangle.points 0) (u.triangle.points 2) =
          convexHull ℝ ({u.triangle.points 0,
            u.triangle.points 2} : Set NVBPlane) :=
        (convexHull_pair _ _).symm
      _ = convexHull ℝ E := by rw [hu]
      _ = F := by rw [← ht, convexHull_pair]
  have hfaceSubset :
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior ⊆ F := by
    have h := t.selectedChildren_inter_subset_parent_face u hface side otherSide
    simpa only [← hE, ← ht, convexHull_pair] using h
  have htrace :
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        ((t.selectedChild side).triangle.closedInterior ∩ F) ∩
          ((u.selectedChild otherSide).triangle.closedInterior ∩ F) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, hfaceSubset hx⟩, ⟨hx.2, hfaceSubset hx⟩⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  rw [htrace]
  have hleft := t.selectedChild_inter_refinement_edge side
  have hright := u.selectedChild_inter_refinement_edge otherSide
  change ((t.selectedChild side).triangle.closedInterior ∩ F) ∩
    ((u.selectedChild otherSide).triangle.closedInterior ∩ F) = _
  rw [hleft, ← hsegment, hright, hmid]

/-- Generic exact physical child-face conformity above a matched shared
parent refinement edge, for both endpoint orientations and every child pair. -/
theorem selectedChildren_conforming_of_shared_refinement_parent_edge
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (E : Set NVBPlane)
    (hE : E = Set.range t.triangle.points ∩ Set.range u.triangle.points)
    (ht : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) = E)
    (hu : ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) = E)
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) := by
  let T := (t.selectedChild side).triangle
  let U := (u.selectedChild otherSide).triangle
  let S := Set.range T.points ∩ Set.range U.points
  have hback : convexHull ℝ S ⊆ T.closedInterior ∩ U.closedInterior := by
    intro x hx
    constructor
    · have h := convexHull_mono (Set.inter_subset_left : S ⊆ Set.range T.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
    · have h := convexHull_mono (Set.inter_subset_right : S ⊆ Set.range U.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  have hmid : t.edgeMidpoint = u.edgeMidpoint :=
    midpoint_eq_of_refinement_pair_eq_face t u (ht.trans hu.symm)
  have hmcommon : t.edgeMidpoint ∈ S := by
    constructor
    · exact ⟨1, t.selectedChild_points_one_eq_edgeMidpoint side⟩
    · exact ⟨1, (u.selectedChild_points_one_eq_edgeMidpoint otherSide).trans
        hmid.symm⟩
  have hmHull : t.edgeMidpoint ∈ convexHull ℝ S :=
    subset_convexHull ℝ S hmcommon
  have hne : t.triangle.points 0 ≠ t.triangle.points 2 := by
    intro h
    exact (show (0 : Fin 3) ≠ 2 by decide)
      (t.triangle.independent.injective h)
  have hhalf :
      segment ℝ (t.triangle.points 0) t.edgeMidpoint ∩
          segment ℝ t.edgeMidpoint (t.triangle.points 2) =
        {t.edgeMidpoint} := by
    rw [t.edgeMidpoint_eq_midpoint]
    exact refinement_halves_inter_eq_midpoint_face _ _ hne
  have htrace := t.selectedChildren_shared_refinement_inter_eq_traces
    u hface E hE ht hu side otherSide
  have hpair : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
      {u.triangle.points 0, u.triangle.points 2} := ht.trans hu.symm
  constructor
  · exact t.selectedChildren_closedInterior_ne_of_parent_conforming u
      hdistinct hface side otherSide
  · apply Set.Subset.antisymm ?_ hback
    intro x hx
    rw [htrace] at hx
    rcases Set.pair_eq_pair_iff.mp hpair with ⟨h0, h2⟩ | ⟨h02, h20⟩
    · cases side <;> cases otherSide
      · have ha : t.triangle.points 0 ∈ S := by
          constructor
          · exact ⟨0, by simp [T, selectedChild]⟩
          · exact ⟨0, by simpa [U, selectedChild] using h0.symm⟩
        have haHull : t.triangle.points 0 ∈ convexHull ℝ S :=
          subset_convexHull ℝ S ha
        simp only [Bool.false_eq_true, ite_false, ← h0, Set.inter_self] at hx
        exact (convex_convexHull ℝ S).segment_subset haHull hmHull hx
      · simp only [Bool.false_eq_true, ite_false, ite_true, ← h2] at hx
        rw [hhalf] at hx
        simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
      · simp only [ite_true, Bool.false_eq_true, ite_false, ← h0] at hx
        rw [Set.inter_comm, hhalf] at hx
        simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
      · have hc : t.triangle.points 2 ∈ S := by
          constructor
          · exact ⟨0, by simp [T, selectedChild]⟩
          · exact ⟨0, by simpa [U, selectedChild] using h2.symm⟩
        have hcHull : t.triangle.points 2 ∈ convexHull ℝ S :=
          subset_convexHull ℝ S hc
        simp only [ite_true, ← h2, Set.inter_self] at hx
        exact (convex_convexHull ℝ S).segment_subset hmHull hcHull hx
    · cases side <;> cases otherSide
      · simp only [Bool.false_eq_true, ite_false, ← h20] at hx
        rw [segment_symm ℝ (t.triangle.points 2) t.edgeMidpoint, hhalf] at hx
        simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
      · have ha : t.triangle.points 0 ∈ S := by
          constructor
          · exact ⟨0, by simp [T, selectedChild]⟩
          · exact ⟨0, by simpa [U, selectedChild] using h02.symm⟩
        have haHull : t.triangle.points 0 ∈ convexHull ℝ S :=
          subset_convexHull ℝ S ha
        simp only [Bool.false_eq_true, ite_false, ite_true, ← h02] at hx
        rw [segment_symm ℝ t.edgeMidpoint (t.triangle.points 0),
          Set.inter_self] at hx
        exact (convex_convexHull ℝ S).segment_subset haHull hmHull hx
      · have hc : t.triangle.points 2 ∈ S := by
          constructor
          · exact ⟨0, by simp [T, selectedChild]⟩
          · exact ⟨0, by simpa [U, selectedChild] using h20.symm⟩
        have hcHull : t.triangle.points 2 ∈ convexHull ℝ S :=
          subset_convexHull ℝ S hc
        simp only [ite_true, Bool.false_eq_true, ite_false, ← h20] at hx
        rw [segment_symm ℝ (t.triangle.points 2) t.edgeMidpoint,
          Set.inter_self] at hx
        exact (convex_convexHull ℝ S).segment_subset hmHull hcHull hx
      · simp only [ite_true, ← h02] at hx
        rw [segment_symm ℝ t.edgeMidpoint (t.triangle.points 0),
          Set.inter_comm, hhalf] at hx
        simpa only [Set.mem_singleton_iff] using hx ▸ hmHull

private theorem common_vertices_ncard_lt_three_face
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

private theorem two_vertices_are_parent_edge_face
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

/-- Exact physical face-to-face conformity after one simultaneous split of
any two distinct conforming and matching tagged planar parents. -/
theorem selectedChildren_conforming_of_matching_parents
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
    (side otherSide : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) := by
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hlt : E.ncard < 3 := t.common_vertices_ncard_lt_three_face u hdistinct
  interval_cases hcard : E.ncard
  · have hE : E = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hcard
    exact t.selectedChildren_conforming_of_no_common_parent_vertex u
      hdistinct hface hE side otherSide
  · obtain ⟨v, hE⟩ := Set.ncard_eq_one.mp hcard
    exact t.selectedChildren_conforming_of_one_common_parent_vertex u
      hdistinct hface v hE side otherSide
  · by_cases ht : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) = E
    · have hu := (hmatch rfl).mp ht
      exact t.selectedChildren_conforming_of_shared_refinement_parent_edge
        u hdistinct hface E rfl ht hu side otherSide
    · have hu : ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) ≠ E := by
        intro h
        exact ht ((hmatch rfl).mpr h)
      have hEtAll := t.two_vertices_are_parent_edge_face E Set.inter_subset_left hcard
      have hEuAll := u.two_vertices_are_parent_edge_face E Set.inter_subset_right hcard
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
      exact t.selectedChildren_conforming_of_shared_nonrefinement_parent_edge
        u hdistinct hface E rfl hEt hEu side otherSide

/-- The pairwise physical-face and matching invariant survives one
simultaneous split of two distinct compatible parents. -/
theorem selectedChildren_compatible_of_compatible_parents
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
    (side otherSide : Bool) :
    ((t.selectedChild side).triangle.closedInterior ≠
        (u.selectedChild otherSide).triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          (u.selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points)) ∧
      ((Set.range (t.selectedChild side).triangle.points ∩
          Set.range (u.selectedChild otherSide).triangle.points).ncard = 2 →
        (({(t.selectedChild side).triangle.points 0,
            (t.selectedChild side).triangle.points 2} : Set NVBPlane) =
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points) ↔
         ({(u.selectedChild otherSide).triangle.points 0,
            (u.selectedChild otherSide).triangle.points 2} : Set NVBPlane) =
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range (u.selectedChild otherSide).triangle.points))) := by
  exact ⟨t.selectedChildren_conforming_of_matching_parents u
      hdistinct hface hmatch side otherSide,
    fun hcard => t.matching_of_selectedChildren_of_matching_parents u
      hdistinct hface hmatch side otherSide hcard⟩

/-- The two children of a single parent satisfy the same pairwise invariant. -/
theorem first_children_compatible (t : TwoDimNVBTriangle) :
    (t.leftChild.triangle.closedInterior ≠
        t.rightChild.triangle.closedInterior ∧
      t.leftChild.triangle.closedInterior ∩
          t.rightChild.triangle.closedInterior =
        convexHull ℝ
          (Set.range t.leftChild.triangle.points ∩
            Set.range t.rightChild.triangle.points)) ∧
      ((Set.range t.leftChild.triangle.points ∩
          Set.range t.rightChild.triangle.points).ncard = 2 →
        (({t.leftChild.triangle.points 0,
            t.leftChild.triangle.points 2} : Set NVBPlane) =
          (Set.range t.leftChild.triangle.points ∩
            Set.range t.rightChild.triangle.points) ↔
         ({t.rightChild.triangle.points 0,
            t.rightChild.triangle.points 2} : Set NVBPlane) =
          (Set.range t.leftChild.triangle.points ∩
            Set.range t.rightChild.triangle.points))) :=
  ⟨t.first_children_are_conforming_v2,
    fun _ => t.sibling_children_matching⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
