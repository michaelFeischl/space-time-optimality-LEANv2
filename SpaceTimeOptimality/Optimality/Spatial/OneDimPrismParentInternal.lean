module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedSpatialRefinementInternal
public import Mathlib.Data.List.NodupEquivFin

/-! Physical ownership of refined time-space prisms by an old interval prism. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (P U : OneDimSpaceTimeMesh domain roots tEnd)

/-- Physical space-time containment of a fine prism in a coarse prism. -/
@[expose] def ContainsPrismInternal (t : P.PrismTag) (s : U.PrismTag) : Prop :=
  U.time.slab s.1 ⊆ P.time.slab t.1 ∧
    (U.cellAtPrismTagInternal s).val.oneDimClosedCell ⊆ (P.cellAtPrismTagInternal t).val.oneDimClosedCell

/-- On an arbitrary reachable mesh each fine prism has exactly one old
owner. Old and fine indices both refer to actual physical leaves. -/
theorem existsUnique_prismParent_internal (k : {d : ℕ // 2 ≤ d}) (href : P.Reachable k U)
    (s : U.PrismTag) : ∃! t : P.PrismTag, P.ContainsPrismInternal U t s := by
  obtain ⟨i,hi,hsp⟩ := (reachable_initial_slab_refinement k P U href).2 s.1
  let J := U.cellAtPrismTagInternal s
  obtain ⟨T,hT,hs⟩ := hsp J.val J.property
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp hT
  have el : (P.cellAtPrismTagInternal ⟨i,l⟩).val = T := hl
  refine ⟨⟨i,l⟩,⟨hi,el.symm ▸ hs⟩,?_⟩
  rintro ⟨j,n⟩ ⟨ht,hx⟩
  have hji : j = i := by
    by_contra hne
    obtain ⟨x,hmem⟩ := U.time.slab_nonempty s.1
    exact (P.time.slabs_disjoint j i hne).le_bot ⟨ht hmem,hi hmem⟩
  subst j
  apply congrArg (Sigma.mk i)
  apply (P.spatial i).cells_nodup.injective_get
  let K := P.cellAtPrismTagInternal ⟨i,n⟩
  change K.val = _
  rw [hl]
  by_contra hne
  obtain ⟨x,hlx,hxr⟩ := exists_between J.val.left_lt_right
  have h1 := (J.val.oneDimClosedCell_subset_iff_endpoints K.val).mp hx
  have h2 := (J.val.oneDimClosedCell_subset_iff_endpoints T).mp hs
  exact (P.spatial i).cells_interior_disjoint K.val T K.property hT hne x
    ⟨h1.1.trans_lt hlx,hxr.trans_le h1.2⟩ ⟨h2.1.trans_lt hlx,hxr.trans_le h2.2⟩

/-- Splitting a sum over physical fine prisms by their old owners counts
each term once, for arbitrary real charges and including every slab. -/
theorem sum_prismParents_internal (k : {d : ℕ // 2 ≤ d}) (href : P.Reachable k U)
    (F : U.PrismTag → ℝ) :
    letI := Classical.propDecidable
    (∑ t : P.PrismTag, ∑ s : U.PrismTag, if P.ContainsPrismInternal U t s then F s else 0) =
      ∑ s : U.PrismTag, F s := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨t,ht,hu⟩ := P.existsUnique_prismParent_internal U k href s
  rw [Finset.sum_eq_single t]
  · exact ite_eq_left ht
  · intro v _ hne
    exact ite_eq_right (fun hv => hne (hu v hv))
  · simp

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
