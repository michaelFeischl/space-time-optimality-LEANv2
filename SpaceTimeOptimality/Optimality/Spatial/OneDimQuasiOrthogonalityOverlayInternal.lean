module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCountRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceH10ClosedInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal

/-! The actual smallest common spatial refinement of all slabs of the final
mesh in a finite nested block, as used in general quasi-orthogonality. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
local notation "Mesh" => OneDimForestMesh domain roots

private theorem fold_join_refines_iff (A U : Mesh) (xs : List Mesh) :
    (xs.foldr OneDimForestMesh.treeJoin A).Refines U ↔
      A.Refines U ∧ ∀ M∈xs, M.Refines U := by
  induction xs with
  | nil => simp
  | cons M xs ih =>
    let R := xs.foldr OneDimForestMesh.treeJoin A
    change (M.treeJoin R).Refines U ↔ _
    constructor
    · intro h
      obtain ⟨hA,hxs⟩ := ih.mp (OneDimForestMesh.refines_trans (M.refines_treeJoin_right R) h)
      refine ⟨hA,?_⟩
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact OneDimForestMesh.refines_trans (N.refines_treeJoin_left R) h
      · exact hxs N hN
    · rintro ⟨hA,hxs⟩
      exact OneDimForestMesh.refines_treeJoin_least (hxs M (by simp)) (ih.mpr
        ⟨hA,fun N hN => hxs N (List.mem_cons_of_mem _ hN)⟩)

/-- Join the finitely many active forests; the nonempty first slab also
supplies a seed, so every input is itself a physical slab mesh. -/
noncomputable def quasiOrthogonalityOverlayInternal (Q : OneDimSpaceTimeMesh domain roots T) : Mesh :=
  (List.ofFn Q.spatial).foldr OneDimForestMesh.treeJoin (Q.spatial ⟨0,Q.time.slabCount_pos⟩)

/-- Least-upper-bound characterization in terms of physical cell refinement. -/
theorem quasiOrthogonalityOverlay_refines_iff_internal (Q : OneDimSpaceTimeMesh domain roots T) (U : Mesh) :
    Q.quasiOrthogonalityOverlayInternal.Refines U ↔ ∀ i, (Q.spatial i).Refines U := by
  rw [quasiOrthogonalityOverlayInternal,fold_join_refines_iff]
  constructor
  · intro h i
    exact h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h
    refine ⟨h _,?_⟩
    intro M hM
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hM
    exact h i

/-- Every active forest of every earlier mesh in the block embeds in the
single spatial mesh determined by the final mesh. -/
theorem active_refines_quasiOrthogonalityOverlay_internal (k : {d : ℕ // 2≤d})
    (P Q : OneDimSpaceTimeMesh domain roots T) (h : P.Reachable k Q) (i : Fin P.time.slabCount) :
    (P.spatial i).Refines Q.quasiOrthogonalityOverlayInternal := by
  obtain ⟨x,hx⟩ := P.time.slab_nonempty i
  have hx' : x∈⋃ j,Q.time.slab j := by
    rw [Q.time.iUnion_slab_eq_Ioc,← P.time.iUnion_slab_eq_Ioc]
    exact Set.mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx'
  obtain ⟨l,hl,hr⟩ := (reachable_initial_slab_refinement k P Q h).2 j
  have hli : l=i := by
    by_contra hne
    exact Set.disjoint_left.mp (P.time.slabs_disjoint _ _ hne) (hl hj) hx
  subst l
  exact OneDimForestMesh.refines_trans hr
    ((Q.quasiOrthogonalityOverlay_refines_iff_internal _).mp Q.quasiOrthogonalityOverlayInternal.refines_refl j)

/-- The same common finite element space contains both the ordinary slab
test space and the smaller outgoing test space at every earlier level. -/
theorem fe_subset_quasiOrthogonalityOverlay_internal (k : {d : ℕ // 2≤d}) (p : {d : ℕ // 1≤d})
    (P Q : OneDimSpaceTimeMesh domain roots T) (h : P.Reachable k Q) (i : Fin P.time.slabCount) :
    let S := oneDimConformingFESpace domain roots p Q.quasiOrthogonalityOverlayInternal
    oneDimConformingFESpace domain roots p (P.spatial i) ⊆ S ∧
      oneDimConformingFESpace domain roots p (P.reducedSpatial i) ⊆ S := by
  have hr := active_refines_quasiOrthogonalityOverlay_internal k P Q h i
  exact ⟨oneDimConformingFESpace_subset_of_refines p hr, oneDimConformingFESpace_subset_of_refines p
    (OneDimForestMesh.refines_trans (P.reducedSpatial_refines_current_internal i) hr)⟩

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
