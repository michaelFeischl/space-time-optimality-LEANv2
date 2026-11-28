module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismCountV2
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
public import Mathlib.Data.Set.Prod

/-!
# Physical planar V2 space-time prisms

The finite collection consists of subsets of time-space, not tagged slab and
cell indices. Its cardinality realizes the paper's sum of spatial-cell counts.
-/

public section

namespace SpaceTimeOptimality.Optimality

open Set

/-- The actual half-open-slab by closed-spatial-cell prisms of a planar V2 mesh. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.prisms
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a tEnd) :
    Finset (Set (ℝ × NVBPlane)) := by
  classical
  exact (Finset.univ : Finset (Fin Q.time.slabCount)).biUnion fun i =>
    (Q.spatial i).val.cells.toFinset.image fun T => Q.time.slab i ×ˢ T

private theorem PlaneNVBSpaceTimeMeshV2.cell_nonempty
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a tEnd)
    (i : Fin Q.time.slabCount) (T : Set NVBPlane)
    (hT : T ∈ (Q.spatial i).val.cells) : T.Nonempty := by
  obtain ⟨node, _, rfl⟩ := List.mem_map.mp hT
  refine ⟨(a.nodeTriangle node).triangle.points 0, ?_⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact subset_convexHull ℝ _ ⟨0, rfl⟩

/-- Distinct physical V2 prisms are counted once in the source sum. -/
theorem PlaneNVBSpaceTimeMeshV2.prisms_card_eq_prismCount
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a tEnd) :
    Q.prisms.card = Q.prismCount := by
  classical
  let F (i : Fin Q.time.slabCount) :=
    (Q.spatial i).val.cells.toFinset.image fun T => Q.time.slab i ×ˢ T
  have hinj (i : Fin Q.time.slabCount) :
      Set.InjOn (fun T : Set NVBPlane => Q.time.slab i ×ˢ T)
        (Q.spatial i).val.cells.toFinset := by
    intro T hT U hU hEq
    exact (Set.prod_eq_prod_iff_of_nonempty
      (Set.prod_nonempty_iff.mpr
        ⟨Q.time.slab_nonempty i,
         Q.cell_nonempty i T (List.mem_toFinset.mp hT)⟩)).mp hEq |>.2
  have hdisj :
      (↑(Finset.univ : Finset (Fin Q.time.slabCount)) : Set (Fin Q.time.slabCount)).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
    obtain ⟨U, hU, hEq⟩ := Finset.mem_image.mp hSj
    have hprod : (Q.time.slab i ×ˢ T).Nonempty :=
      Set.prod_nonempty_iff.mpr
        ⟨Q.time.slab_nonempty i,
         Q.cell_nonempty i T (List.mem_toFinset.mp hT)⟩
    have hslab : Q.time.slab i = Q.time.slab j :=
      (Set.prod_eq_prod_iff_of_nonempty hprod).mp hEq.symm |>.1
    obtain ⟨x, hx⟩ := Q.time.slab_nonempty i
    exact (Q.time.slabs_disjoint i j hij).le_bot ⟨hx, hslab ▸ hx⟩
  calc
    Q.prisms.card =
        ((Finset.univ : Finset (Fin Q.time.slabCount)).biUnion F).card := rfl
    _ = ∑ i : Fin Q.time.slabCount, (F i).card :=
      Finset.card_biUnion hdisj
    _ = ∑ i : Fin Q.time.slabCount,
          (Q.spatial i).val.cells.toFinset.card := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.card_image_of_injOn (hinj i)
    _ = Q.prismCount := by
      rw [PlaneNVBSpaceTimeMeshV2.prismCount]
      simp only [← List.sum_toFinset _ (List.nodup_finRange _),
        List.toFinset_finRange]

/-- Conformity makes the source's spatial-cell enumeration an exact count. -/
theorem PlaneNVBSpaceTimeMeshV2.prisms_card_eq_sum_cells_length
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a tEnd) :
    Q.prisms.card =
      ((List.finRange Q.time.slabCount).map fun i =>
        (Q.spatial i).val.cells.length).sum := by
  classical
  rw [Q.prisms_card_eq_prismCount, PlaneNVBSpaceTimeMeshV2.prismCount]
  congr 1
  apply List.map_congr_left
  intro i _
  exact List.toFinset_card_of_nodup (Q.spatial i).cells_nodup

end SpaceTimeOptimality.Optimality
