module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismDescendantLengthsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedMarkedRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedPrismGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSubcellEnergyPartitionInternal
public import Mathlib.Tactic.Linarith

/-! Actual temporal successor geometry and spatial sizes on refined one-dimensional prisms. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- If a fine slab ends strictly before the right cut of its old parent,
its immediate successor exists and is still inside that parent. -/
theorem reachable_successor_of_interior_cut_internal
    {P U : OneDimSpaceTimeMesh domain roots tEnd}
    (k : {d : ℕ // 2 ≤ d}) (hreach : P.Reachable k U)
    (q : Fin U.time.slabCount) (i : Fin P.time.slabCount)
    (hq : U.time.slab q ⊆ P.time.slab i)
    (hnew : U.time.cut q.succ ≠ P.time.cut i.succ) :
    ∃ w : Fin U.time.slabCount,
      U.time.successor q = some w ∧ U.time.slab w ⊆ P.time.slab i := by
  have hqends := (Ioc_subset_Ioc_iff
    (U.time.cut_strictMono q.castSucc_lt_succ)).mp hq
  have hlt : U.time.cut q.succ < P.time.cut i.succ :=
    lt_of_le_of_ne hqends.1 hnew
  have hn : q.val + 1 < U.time.slabCount := by
    by_contra hnot
    have he : q.succ = ⟨U.time.slabCount, Nat.lt_succ_self _⟩ :=
      Fin.ext (by change q.val+1 = U.time.slabCount; omega)
    rw [he,U.time.cut_last] at hlt
    have hi : P.time.cut i.succ ≤ tEnd.val := by
      rw [← P.time.cut_last]
      exact P.time.cut_strictMono.monotone (by
        change i.val+1 ≤ P.time.slabCount
        omega)
    exact (not_lt_of_ge hi) hlt
  let w : Fin U.time.slabCount := ⟨q.val+1,hn⟩
  have hs : U.time.successor q = some w := by
    simp only [TimePartition.successor, dite_eq_left hn, w]
  have hright : U.time.cut q.succ = U.time.cut w.castSucc := rfl
  have hwpos : U.time.cut q.succ < U.time.cut w.succ := by
    rw [hright]
    exact U.time.cut_strictMono w.castSucc_lt_succ
  let x := (U.time.cut q.succ + min (P.time.cut i.succ) (U.time.cut w.succ))/2
  have hmin : U.time.cut q.succ < min (P.time.cut i.succ) (U.time.cut w.succ) :=
    lt_min hlt hwpos
  have hxL : U.time.cut q.succ < x := by dsimp [x]; linarith
  have hxR : x < min (P.time.cut i.succ) (U.time.cut w.succ) := by
    dsimp [x]; linarith
  have hxOld : x ∈ P.time.slab i := by
    change P.time.cut i.castSucc < x ∧ x ≤ P.time.cut i.succ
    exact ⟨lt_of_le_of_lt hqends.2 ((U.time.cut_strictMono
      q.castSucc_lt_succ).trans hxL),
      (lt_of_lt_of_le hxR (min_le_left _ _)).le⟩
  have hxW : x ∈ U.time.slab w := by
    change U.time.cut w.castSucc < x ∧ x ≤ U.time.cut w.succ
    exact ⟨hright ▸ hxL, (lt_of_lt_of_le hxR (min_le_right _ _)).le⟩
  obtain ⟨j,hW,_⟩ := (reachable_initial_slab_refinement k P U hreach).2 w
  have hij : j = i := by
    by_contra hne
    exact (P.time.slabs_disjoint j i hne).le_bot ⟨hW hxW,hxOld⟩
  exact ⟨w,hs,hij ▸ hW⟩

private theorem exists_index_for_cell {U : OneDimSpaceTimeMesh domain roots tEnd}
    (v : Fin U.time.slabCount)
    (J : {c : SpatialInterval // c ∈ (U.spatial v).cells}) :
    ∃ idx : Fin (U.spatial v).cells.length, (U.spatial v).cells.get idx = J.val :=
  List.mem_iff_get.mp J.property

/-- Physical r=1 bounds without a fine prism tag: the actual fine cell and
its outgoing reduced cell are no larger than the corresponding old cells;
at a new interior endpoint the reduced cell is no larger than the old fine cell. -/
theorem reachable_subcell_endpoint_sizes_internal
    {P U : OneDimSpaceTimeMesh domain roots tEnd}
    (k : {d : ℕ // 2 ≤ d}) (hreach : P.Reachable k U)
    (p : P.PrismTag) (v : Fin U.time.slabCount)
    (J : {c : SpatialInterval // c ∈ (U.spatial v).cells})
    (hI : U.time.slab v ⊆ P.time.slab p.1)
    (hT : J.val.oneDimClosedCell ⊆ (P.cellAtPrismTagInternal p).val.oneDimClosedCell) :
    let T := (P.cellAtPrismTagInternal p).val
    let C := (P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val
    let D := (U.reducedCellInternal v J).val
    J.val.right-J.val.left ≤ T.right-T.left ∧
      D.right-D.left ≤ C.right-C.left ∧
      (U.time.cut v.succ ≠ P.time.cut p.1.succ →
        D.right-D.left ≤ T.right-T.left) := by
  intro T C D
  obtain ⟨idx,hidx⟩ := exists_index_for_cell v J
  let q : U.PrismTag := ⟨v,idx⟩
  have hqJ : U.cellAtPrismTagInternal q = J := Subtype.ext hidx
  have hI' : U.time.slab q.1 ⊆ P.time.slab p.1 := hI
  have hT' : (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆
      (P.cellAtPrismTagInternal p).val.oneDimClosedCell := hqJ ▸ hT
  have hbase := reachable_prism_endpoint_sizes_internal k hreach p q hI' hT'
  dsimp at hbase
  have hbase' : J.val.right-J.val.left ≤ T.right-T.left ∧
      D.right-D.left ≤ C.right-C.left ∧
      (∀ w, U.time.successor v = some w → U.time.slab w ⊆ P.time.slab p.1 →
        D.right-D.left ≤ T.right-T.left) := by
    simpa only [hqJ,T,C,D] using hbase
  refine ⟨hbase'.1,hbase'.2.1,?_⟩
  intro hnew
  obtain ⟨w,hs,hw⟩ := reachable_successor_of_interior_cut_internal
    k hreach v p.1 hI hnew
  exact hbase'.2.2 w hs hw

/-- All three spatial bisection inheritances hold for the exact marked output.
The third applies when the fine outgoing cut is new inside the old slab. -/
theorem nestedMarkedOutput_inherited_bisections_internal
    (P : OneDimSpaceTimeMesh domain roots tEnd)
    (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (hadm : P.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    {U : OneDimSpaceTimeMesh domain roots tEnd}
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U)
    (p : P.PrismTag) (hp : p ∈ Mx) (v : Fin U.time.slabCount)
    (hI : U.time.slab v ⊆ P.time.slab p.1) :
    let T := P.cellAtPrismTagInternal p
    let C := P.reducedCellInternal p.1 T
    let F := (P.spatial p.1).splitMarkedCellsInternal {T.val}
    F.Refines (U.spatial v) ∧
      ((P.reducedSpatial p.1).splitMarkedCellsInternal {C.val}).Refines
        (U.reducedSpatial v) ∧
      (U.time.cut v.succ ≠ P.time.cut p.1.succ →
        F.Refines (U.reducedSpatial v)) := by
  intro T C F
  obtain ⟨W,hW,hreach,_,_,_,hgeo⟩ :=
    P.exists_nestedMarkedRefinement_internal k Cgrad CrCFL hadm Mt Mx
  have hEq : U = W :=
    (P.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL Mt Mx).unique hOut hW
  subst W
  obtain ⟨hF,hR,hEnd⟩ := hgeo p hp v hI
  refine ⟨hF,hR,?_⟩
  intro hnew
  obtain ⟨w,hs,hw⟩ := reachable_successor_of_interior_cut_internal
    k hreach v p.1 hI hnew
  exact hEnd w hs hw

/-- The marked r=1/2 physical bounds for an actual child cell, without an
explicit fine prism tag or a supplied size/bisection premise. -/
theorem nestedMarkedOutput_subcell_half_sizes_internal
    (P : OneDimSpaceTimeMesh domain roots tEnd)
    (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (hadm : P.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    {U : OneDimSpaceTimeMesh domain roots tEnd}
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U)
    (p : P.PrismTag) (hp : p ∈ Mx) (v : Fin U.time.slabCount)
    (J : {c : SpatialInterval // c ∈ (U.spatial v).cells})
    (hI : U.time.slab v ⊆ P.time.slab p.1)
    (hT : J.val.oneDimClosedCell ⊆ (P.cellAtPrismTagInternal p).val.oneDimClosedCell) :
    let T := (P.cellAtPrismTagInternal p).val
    let C := (P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val
    let D := (U.reducedCellInternal v J).val
    J.val.right-J.val.left ≤ (T.right-T.left)/2 ∧
      D.right-D.left ≤ (C.right-C.left)/2 ∧
      (U.time.cut v.succ ≠ P.time.cut p.1.succ →
        D.right-D.left ≤ (T.right-T.left)/2) := by
  intro T C D
  obtain ⟨idx,hidx⟩ := exists_index_for_cell v J
  let q : U.PrismTag := ⟨v,idx⟩
  have hqJ : U.cellAtPrismTagInternal q = J := Subtype.ext hidx
  have hT' : (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆
      (P.cellAtPrismTagInternal p).val.oneDimClosedCell := hqJ ▸ hT
  obtain ⟨hF,hR,hEnd⟩ :=
    nestedMarkedOutput_inherited_bisections_internal
      P k Cgrad CrCFL hadm Mt Mx hOut p hp v hI
  have hhalf := markedPrism_child_bounds_internal p q hT' hF hR
  dsimp at hhalf
  have hhalf' : J.val.right-J.val.left ≤ (T.right-T.left)/2 ∧
      D.right-D.left ≤ (C.right-C.left)/2 := by
    simpa only [hqJ,T,C,D] using And.intro hhalf.2.2.1 hhalf.2.2.2
  refine ⟨hhalf'.1,hhalf'.2,?_⟩
  intro hnew
  have hFH : ((P.spatial p.1).splitMarkedCellsInternal
      {(P.cellAtPrismTagInternal p).val}).Refines (U.reducedSpatial q.1) := hEnd hnew
  have hlast := markedPrism_interior_endpoint_half_internal p q hT' hFH
  dsimp at hlast
  simpa only [hqJ,T,D] using hlast

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
