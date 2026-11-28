module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOpenEdgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetInteriorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLipschitzExteriorBalls
import SpaceTimeOptimality.Optimality.Spatial.PlanePuncturedBallInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetImmediateNecessityV2Internal
import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal

/-! Boundary vertices of conforming planar triangulations lie on exterior mesh edges. -/

public section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace SpaceTimeOptimality.Optimality

/-- Both open sides of the boundary meet every small punctured ball. Its
connectedness rules out an isolated boundary point in the plane. -/
private theorem exists_near_frontier {Ω : Set NVBPlane} (domain : PolygonalLipschitzDomain Ω)
    {z : NVBPlane} (hz : z∈frontier Ω) {ε : ℝ} (hε : 0<ε) :
    ∃ x ∈ ball z ε,x≠z ∧ x∈frontier Ω := by
  let U := ball z ε \ {z}
  have front := domain.1.frontier_eq ▸ hz
  obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp front.1 ε hε
  have inU : x∈U := ⟨mem_ball.mpr ((dist_comm x z).trans_lt hxz),fun h => front.2 ((mem_singleton_iff.mp h) ▸ hx)⟩
  obtain ⟨d,R,hR,exterior⟩ := domain.exists_exterior_balls hz
  let s := min 1 (ε/(2*(‖d‖+1)))
  have hs : 0<s := lt_min (by norm_num) (div_pos hε (by positivity))
  let y := z+s • d
  have out : y∈(closure Ω)ᶜ := by
    rw [← interior_compl]
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds y (mul_pos hs hR))
      (exterior s hs (min_le_left ..)))
  have yball : y∈ball z ε := by
    have small := (le_div_iff₀ (by positivity : 0<2*(‖d‖+1))).mp (min_le_right 1 (ε/(2*(‖d‖+1))))
    change dist (z+s • d) z<ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
    change s*(2*(‖d‖+1))≤ε at small
    nlinarith only [small,hs,mul_nonneg hs.le (norm_nonneg d)]
  have outU : y∈U := ⟨yball,fun h => out ((mem_singleton_iff.mp h).symm ▸ front.1)⟩
  by_contra! none
  have cover : U ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro w hw
    by_cases inside : w∈closure Ω
    · exact Or.inl (by by_contra miss; exact none w hw.1 hw.2 (domain.1.frontier_eq ▸ ⟨inside,miss⟩))
    · exact Or.inr inside
  have cut := (plane_punctured_ball_isPreconnected_internal z ε hε).subset_left_of_subset_union
    domain.1 isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) cover ⟨x,inU,hx⟩
  exact out (subset_closure (cut outU))

/-- Every physical boundary vertex of the triangulation is an endpoint of
a leaf edge with no neighboring cell. -/
theorem PlaneNVBMeshV2.exists_unmatched_facet_at_boundary_vertex
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : NVBPlane)
    (n : Fin M.val.leafNodes.length) (vertex : z∈range (a.nodeTriangle (M.val.leafNodes.get n)).triangle.points)
    (hz : z∈frontier (Ω : Set NVBPlane)) :
    ∃ (m : Fin M.val.leafNodes.length) (i : Fin 3),
      z∈range ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite i).points ∧
      ¬(M.facetNeighborsInternal m i).Nonempty := by
  classical
  let T (m : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get m)
  let F m i := (T m).triangle.faceOpposite i
  have near (m : Fin M.val.leafNodes.length) (i : Fin 3) : ∀ᶠ x in 𝓝 z,
      (x∈(F m i).closedInterior → z∈(F m i).closedInterior) ∧ (x=(T m).triangle.points i → x=z) := by
    apply Filter.Eventually.and
    · by_cases h : z∈(F m i).closedInterior
      · exact Eventually.of_forall fun _ _ => h
      · exact Filter.mem_of_superset ((F m i).isClosed_closedInterior.isOpen_compl.mem_nhds h) fun _ h₁ h₂ => (h₁ h₂).elim
    · by_cases v : z=(T m).triangle.points i
      · exact Eventually.of_forall fun _ h => h.trans v.symm
      · exact Filter.mem_of_superset (isClosed_singleton.isOpen_compl.mem_nhds v) fun _ h₁ h₂ => (h₁ h₂).elim
  have allNear := eventually_all.mpr fun m => eventually_all.mpr (near m)
  obtain ⟨ε,hε,ballNear⟩ := Metric.mem_nhds_iff.mp allNear
  obtain ⟨x,hx,xne,xf⟩ := exists_near_frontier a.property.1 hz hε
  have cl := (Ω.isOpen.frontier_eq ▸ xf).1
  rw [← M.val.leafNodes_closed_cells_cover] at cl
  obtain ⟨v,hv,hit⟩ : ∃ v ∈ M.val.leafNodes,x ∈ (a.nodeTriangle v).triangle.closedInterior := by
    simpa only [mem_iUnion,exists_prop] using cl
  obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hv
  change x∈(T m).triangle.closedInterior at hit
  rw [(T m).triangle.closedInterior_eq_interior_union] at hit
  rcases hit with inside | edge
  · have actual : x∈interior (T m).triangle.closedInterior := by
      rw [← (T m).triangle.convexHull_eq_closedInterior]
      change x∈ interior (convexHull ℝ (range (T m).facetBasisInternal))
      rw [AffineBasis.interior_convexHull]
      intro j
      exact (((T m).triangle.affineCombination_mem_interior_iff ((T m).facetBasisInternal.sum_coord_apply_eq_one x)).mp
        (((T m).facetBasisInternal.affineCombination_coord_eq_self x).symm ▸ inside)) j |>.1
    exact ((Ω.isOpen.frontier_eq ▸ xf).2 ((M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ m)).2 actual)).elim
  obtain ⟨i,hi⟩ := mem_iUnion.mp edge
  have zi := (ballNear hx m i).1 hi
  have other := M.val.leaf_vertex_in_other_cell_is_other_vertex M.property _ _ (List.get_mem _ n)
    (List.get_mem _ m) z vertex ((T m).triangle.closedInterior_faceOpposite_subset_closedInterior i zi)
  obtain ⟨j,hj⟩ := other
  have neq : j≠i := (T m).triangle.point_mem_closedInterior_faceOpposite_iff.mp (hj.symm ▸ zi)
  refine ⟨m,i,?_,?_⟩
  · rw [(T m).triangle.range_faceOpposite_points]
    exact ⟨j,neq,hj⟩
  · intro neighbor
    have nonvertex (b : Fin 2) : x≠(F m i).points b := by
      obtain ⟨k,hk⟩ : (F m i).points b ∈ range (T m).triangle.points := by
        apply (show range (F m i).points ⊆ range (T m).triangle.points from
          ((T m).triangle.range_faceOpposite_points i) ▸ image_subset_range _ _)
        exact mem_range_self b
      exact fun eq => xne ((ballNear hx m k).2 (eq.trans hk.symm))
    have op : x∈openSegment ℝ ((F m i).points 0) ((F m i).points 1) := by
      rw [(T m).facet_closedInterior_eq_segment_internal,← insert_endpoints_openSegment] at hi
      exact (hi.resolve_left (nonvertex 0)).resolve_left (nonvertex 1)
    exact (Ω.isOpen.frontier_eq ▸ xf).2 ((M.facetNeighbors_nonempty_iff_openEdge_subset_internal m i).mp neighbor op)

end SpaceTimeOptimality.Optimality
