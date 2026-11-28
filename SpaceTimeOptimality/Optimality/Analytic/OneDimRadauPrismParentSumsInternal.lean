module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedTrialSpatialReductionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismParentInternal

/-! Identification of the physical descendant estimator sums with subsets
of the actual finite set of fine prism tags. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- The fine prism indicator indexed by the actual fine slab and leaf-list entry. -/
@[expose] noncomputable def oneDimRadauPrismTagSqInternal (U : OneDimSpaceTimeMesh domain roots tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (s : U.PrismTag) := (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v s.1 (U.cellAtPrismTagInternal s) f).val

private theorem subcell_sum_list_indices (M : OneDimForestMesh domain roots)
    (T : SpatialInterval) (F : {J : SpatialInterval // J ∈ M.cells} → ℝ) :
    letI := Classical.propDecidable
    let D := oneDimCellDescendantsInternal M T
    (∑ J : D, F ⟨J.val,((mem_oneDimCellDescendantsInternal _ _ _).mp J.property).1⟩) =
      ∑ n : Fin M.cells.length, if (M.cells.get n).oneDimClosedCell ⊆ T.oneDimClosedCell
        then F ⟨M.cells.get n,List.get_mem _ _⟩ else 0 := by
  classical
  intro D
  let K := Finset.univ.filter fun n : Fin M.cells.length => (M.cells.get n).oneDimClosedCell ⊆ T.oneDimClosedCell
  let index (n : K) : D := ⟨M.cells.get n.val,(mem_oneDimCellDescendantsInternal _ _ _).mpr
    ⟨List.get_mem _ _,(Finset.mem_filter.mp n.property).2⟩⟩
  have hbij : Function.Bijective index := by
    constructor
    · intro n m he
      exact Subtype.ext (M.cells_nodup.injective_get (congrArg Subtype.val he))
    · intro J
      obtain ⟨hm,hsub⟩ := (mem_oneDimCellDescendantsInternal _ _ _).mp J.property
      obtain ⟨n,hn⟩ := List.mem_iff_get.mp hm
      have hnK : n ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.symm ▸ hsub⟩
      exact ⟨⟨n,hnK⟩,Subtype.ext hn⟩
  let e := Equiv.ofBijective index hbij
  let g (J : D) := F ⟨J.val,((mem_oneDimCellDescendantsInternal _ _ _).mp J.property).1⟩
  let G (n : Fin M.cells.length) := F ⟨M.cells.get n,List.get_mem _ _⟩
  calc
    _ = ∑ n : K, G n.val := (e.sum_comp g).symm
    _ = ∑ n ∈ K, G n := Finset.sum_coe_sort K G
    _ = _ := Finset.sum_filter _ _

/-- The nested sum over physical subslabs and subcells is exactly the
charge on the actual fine prism tags contained in this coarse prism. -/
theorem oneDimRadauSpatialDescendantSum_eq_tags_internal
    (P U : OneDimSpaceTimeMesh domain roots tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (t : P.PrismTag) :
    letI := Classical.propDecidable
    (∑ j : U.time.descendantSlabsInternal P.time t.1,
      oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f) =
    ∑ s : U.PrismTag, if P.ContainsPrismInternal U t s then oneDimRadauPrismTagSqInternal U p k v f s else 0 := by
  classical
  let T := (P.cellAtPrismTagInternal t).val
  let G (j : Fin U.time.slabCount) := oneDimRadauDescendantSlabSpatialSqInternal U p k v j T f
  change (∑ j : U.time.descendantSlabsInternal P.time t.1, G j.val) = _
  rw [Finset.sum_coe_sort,TimePartition.descendantSlabsInternal,Finset.sum_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : U.time.slab j ⊆ P.time.slab t.1
  · simp only [hi,ite_true,OneDimSpaceTimeMesh.ContainsPrismInternal,true_and]
    exact subcell_sum_list_indices (U.spatial j) T
      (fun J => (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v j J f).val)
  · simp only [hi,ite_false,OneDimSpaceTimeMesh.ContainsPrismInternal,false_and,Finset.sum_const_zero]

/-- Grouping the fine fixed-trial estimator by the old prisms preserves the full spatial mass. -/
theorem oneDimRadauSpatialDescendantSum_total_internal (P U : OneDimSpaceTimeMesh domain roots tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (href : P.Reachable k U)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    (∑ t : P.PrismTag, ∑ j : U.time.descendantSlabsInternal P.time t.1,
      oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f) =
    ∑ s : U.PrismTag, oneDimRadauPrismTagSqInternal U p k v f s := by
  classical
  simp_rw [oneDimRadauSpatialDescendantSum_eq_tags_internal]
  exact P.sum_prismParents_internal U k href _

/-- The physical descendant patch of any coarse marking counts a fine prism
exactly once, including at shared spatial faces and time cuts. -/
theorem oneDimRadauSpatialDescendantSum_patch_internal (P U : OneDimSpaceTimeMesh domain roots tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (href : P.Reachable k U)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (M : Finset P.PrismTag) :
    letI := Classical.propDecidable
    (∑ t ∈ M, ∑ j : U.time.descendantSlabsInternal P.time t.1,
      oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f) =
    ∑ s ∈ Finset.univ.filter (fun s => ∃ t ∈ M, P.ContainsPrismInternal U t s),
      oneDimRadauPrismTagSqInternal U p k v f s := by
  classical
  simp_rw [oneDimRadauSpatialDescendantSum_eq_tags_internal]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨owner,howner,huniq⟩ := P.existsUnique_prismParent_internal U k href s
  by_cases h : owner ∈ M
  · rw [ite_eq_left (show ∃ t ∈ M, P.ContainsPrismInternal U t s from ⟨owner,h,howner⟩),
      Finset.sum_eq_single owner]
    · exact ite_eq_left howner
    · intro y _ hy
      exact ite_eq_right (fun hm => hy (huniq y hm))
    · exact fun hn => False.elim (hn h)
  · have hno : ¬ ∃ t ∈ M, P.ContainsPrismInternal U t s := by
      rintro ⟨t,ht,hc⟩
      exact h (huniq t hc ▸ ht)
    rw [ite_eq_right hno]
    exact Finset.sum_eq_zero (fun t ht => ite_eq_right (fun hc => hno ⟨t,ht,hc⟩))

end SpaceTimeOptimality.Optimality
