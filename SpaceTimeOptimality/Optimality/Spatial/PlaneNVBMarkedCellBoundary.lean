module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedCellGluing
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetSubfaceDisjointInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOpenEdgeInternal

/-! Zero boundary values of the polynomial interpolant on every closed mesh cell. -/

public section

open Set Filter TopologicalSpace
open scoped Topology

namespace SpaceTimeOptimality.Optimality

/-- Every leaf facet with no second owner lies in the physical boundary,
including its two endpoints. -/
theorem PlaneNVBMeshV2.facet_subset_frontier_of_no_neighbor
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (empty : ¬(M.facetNeighborsInternal n i).Nonempty) :
    ((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior ⊆ frontier (Ω : Set NVBPlane) := by
  let T (m : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get m)
  let K (m) := (T m).triangle.closedInterior
  let F := (T n).triangle.faceOpposite i
  have closed (m) : IsClosed (K m) := (T m).triangle.isClosed_closedInterior
  have cov : closure (Ω : Set NVBPlane) = ⋃ m,K m := by
    rw [← M.val.leafNodes_closed_cells_cover]
    ext x
    simp only [mem_iUnion,exists_prop,K,T]
    constructor
    · rintro ⟨t,ht,mem⟩
      obtain ⟨m,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨m,mem⟩
    · rintro ⟨m,hm⟩
      exact ⟨_,List.get_mem _ m,hm⟩
  have openout : openSegment ℝ (F.points 0) (F.points 1) ⊆ (Ω : Set NVBPlane)ᶜ := by
    intro z hz hinside
    have near (m : Fin M.val.leafNodes.length) : ∀ᶠ x in 𝓝 z,x ∈ K m → m=n := by
      by_cases eq : m=n
      · exact Eventually.of_forall fun _ _ => eq
      · have outside : z∉K m := fun h => by
          obtain ⟨j,hj⟩ := M.facetNeighbors_of_openEdge_mem_internal n m (Ne.symm eq) i hz h
          exact empty ⟨_,hj⟩
        have out : ∀ᶠ x in 𝓝 z, x ∉ K m := (closed m).isOpen_compl.mem_nhds outside
        exact out.mono fun _ h hi => (h hi).elim
    have inside : z ∈ interior (K n) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [Ω.isOpen.mem_nhds hinside,eventually_all.mpr near] with x hx h
      obtain ⟨m,hm⟩ := mem_iUnion.mp (cov ▸ subset_closure hx)
      exact h m hm ▸ hm
    have positive : 0 < (T n).facetBasisInternal.coord i z := by
      rw [show K n=convexHull ℝ (range (T n).facetBasisInternal) from (T n).triangle.convexHull_eq_closedInterior.symm,
        AffineBasis.interior_convexHull] at inside
      exact inside i
    apply positive.ne'
    apply (T n).facetBasis_coord_face_internal i z
    rw [(T n).facet_closedInterior_eq_segment_internal]
    exact openSegment_subset_segment ℝ _ _ hz
  have whole : F.closedInterior ⊆ (Ω : Set NVBPlane)ᶜ := by
    rw [(T n).facet_closedInterior_eq_segment_internal]
    exact segment_subset_closure_openSegment.trans (closure_minimal openout Ω.isOpen.isClosed_compl)
  intro x hx
  rw [Ω.isOpen.frontier_eq,cov]
  exact ⟨mem_iUnion.mpr ⟨n,(T n).triangle.closedInterior_faceOpposite_subset_closedInterior i hx⟩,whole hx⟩

/-- A nonvertex boundary point of a leaf lies in the open part of an
unmatched facet of that same leaf. -/
theorem PlaneNVBMeshV2.exists_open_unmatched_facet_of_not_vertex
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length) (x : NVBPlane) :
    let B := a.nodeTriangle (M.val.leafNodes.get n)
    x ∈ B.triangle.closedInterior → x ∈ frontier (Ω : Set NVBPlane) → x ∉ range B.triangle.points →
      ∃ i : Fin 3, let F := B.triangle.faceOpposite i
        x ∈ openSegment ℝ (F.points 0) (F.points 1) ∧ ¬ (M.facetNeighborsInternal n i).Nonempty := by
  intro B hx hf novertex
  rw [B.triangle.closedInterior_eq_interior_union] at hx
  rcases hx with hin|face
  · have inside : x ∈ interior B.triangle.closedInterior := by
      rw [←B.triangle.convexHull_eq_closedInterior]
      change x ∈ interior (convexHull ℝ (range B.facetBasisInternal))
      rw [AffineBasis.interior_convexHull]
      intro j
      exact ((B.triangle.affineCombination_mem_interior_iff (B.facetBasisInternal.sum_coord_apply_eq_one x)).mp
        ((B.facetBasisInternal.affineCombination_coord_eq_self x).symm ▸ hin)) j |>.1
    exact ((Ω.isOpen.frontier_eq ▸ hf).2
      ((M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).2 inside)).elim
  obtain ⟨i,hF⟩ := mem_iUnion.mp face
  let F := B.triangle.faceOpposite i
  have diff (b : Fin 2) : x ≠ F.points b := by
    intro eq
    apply novertex
    rw [eq]
    exact (show range F.points ⊆ range B.triangle.points from
      (B.triangle.range_faceOpposite_points i) ▸ image_subset_range _ _) (mem_range_self b)
  have hopen : x ∈ openSegment ℝ (F.points 0) (F.points 1) := by
    rw [B.facet_closedInterior_eq_segment_internal, ←insert_endpoints_openSegment] at hF
    exact (hF.resolve_left (diff 0)).resolve_left (diff 1)
  exact ⟨i,hopen,fun h => (Ω.isOpen.frontier_eq ▸ hf).2
    ((M.facetNeighbors_nonempty_iff_openEdge_subset_internal n i).mp h hopen)⟩

/-- A cell polynomial assembled from the marked shared values vanishes at
every physical boundary point of that triangle. This holds for arbitrary
L² input, including cells outside the marking. -/
theorem PlaneNVBMeshV2.markedCellPolynomial_eq_zero_on_frontier
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (S : Finset (PlaneNVBNode r))
    {p : ℕ} (hp : 0<p) (u : SpatialL2 ⟨2,by decide⟩ Ω) (n : Fin M.val.leafNodes.length) :
    let B := a.nodeTriangle (M.val.leafNodes.get n)
    ∀ x ∈ B.triangle.closedInterior, x ∈ frontier (Ω : Set NVBPlane) →
      MvPolynomial.eval (fun j => x j) (M.markedCellPolynomial S hp (M.val.leafNodes.get n) u).val=0 := by
  intro B x hx hfront
  let f (x : NVBPlane) := M.markedNodalValue S p x u
  let q := B.interpolateLattice hp (fun b => f (B.latticePoint b))
  have nodal (b) := B.eval_interpolateLattice hp (fun b => f (B.latticePoint b)) b
  have fzero (x : NVBPlane) (h : x ∈ frontier (Ω : Set NVBPlane)) : f x=0 := by
    simp [f, M.markedNodalValue_boundary S p x h]
  change MvPolynomial.eval (fun j => x j) q.val=0
  by_cases hv : x ∈ range B.triangle.points
  · obtain ⟨j,hj⟩ := hv
    have e := B.interpolateLattice_eval_vertex hp f j
    rw [hj] at e
    exact e.trans (fzero x hfront)
  obtain ⟨i,hopen,empty⟩ := M.exists_open_unmatched_facet_of_not_vertex n x hx hfront hv
  let F := B.triangle.faceOpposite i
  have vertex_index (k : Fin 2) : ∃ j, B.triangle.points j=F.points k := by
    apply (show range F.points ⊆ range B.triangle.points from
      (B.triangle.range_faceOpposite_points i) ▸ image_subset_range _ _) (mem_range_self k)
  obtain ⟨c,hc⟩ := vertex_index 0
  obtain ⟨d,hd⟩ := vertex_index 1
  have hcd : c≠d := fun h => F.independent.injective.ne (by decide : (0:Fin 2)≠1)
    (hc.symm.trans ((congrArg B.triangle.points h).trans hd))
  have boundary := M.facet_subset_frontier_of_no_neighbor n i empty
  let t (k : Fin (p+1)) := (k.val:ℝ)/p
  have inj : Function.Injective t := by
    intro k l eq
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hp.ne' : (p:ℝ)≠0)).mp eq)
  obtain ⟨P,deg,eP⟩ := planeNVBCellBubble_exists_linePolynomial_internal (F.points 0) (F.points 1) q.val
  have zero : P=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro k
      obtain ⟨b,hb⟩ := B.exists_edge_latticePoint hp c d hcd k
      rw [hc,hd] at hb
      rw [eP,←hb,nodal]
      apply fzero
      apply boundary
      rw [B.facet_closedInterior_eq_segment_internal,hb]
      apply lineMap_mem_segment _ _ _
      exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (deg.trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property))
  rw [openSegment_eq_image_lineMap] at hopen
  obtain ⟨s,_,rfl⟩ := hopen
  rw [←eP,zero,Polynomial.eval_zero]

end SpaceTimeOptimality.Optimality
