module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBInitialComparisonInternal

/-! The actual conforming overlays for the spatial count in gen:time-meet. -/

public section

open Set TopologicalSpace Metric

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

/-- Least conforming overlay of a seed and any finite family, with its physical count bound. -/
theorem PlaneNVBMeshV2.exists_finiteOverlay_internal {ι : Type*} (A : Finset ι) (N : Mesh) (M : ι → Mesh) :
    ∃ U : Mesh, Ref N U ∧ (∀ j∈A,Ref (M j) U) ∧
      (∀ V : Mesh,Ref N V → (∀ j∈A,Ref (M j) V) → Ref U V) ∧
      U.val.cells.toFinset.card≤N.val.cells.toFinset.card+∑ j∈A,(M j).val.cells.toFinset.card := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨N,.refl,by simp,fun _ h _ => h,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨U,hN,hM,hmin,hcount⟩ := ih
    let J := (M j).overlay U
    have refL : Ref (M j) J := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
      fun z h => ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl h)
    have refR : Ref U J := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
      fun z h => ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr h)
    refine ⟨J,hN.trans refR,?_,?_,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact refL
      · exact (hM l h).trans refR
    · intro V hV hall
      have u := hmin V hV (fun l hl => hall l (Finset.mem_insert_of_mem hl))
      apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
      intro z hz
      rcases ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mp hz with h|h
      · exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (hall j (Finset.mem_insert_self ..)) z h
      · exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp u z h
    · rw [Finset.sum_insert hj]
      exact ((M j).overlay_card_bounds_internal U).2.2.trans ((Nat.add_le_add_left hcount _).trans_eq (by omega))

/-- At fixed initial geometry and time grading one uniform constant pays
for the floor on any interval I containing an admissible competitor slab J. -/
theorem PlaneNVBInitialV2.slabFloor_card_le_competitor_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ,∀ (Cr : {c : ℝ // 0<c}) (Q : SpaceTime), Q.IsAdmissibleInternal Cg Cr →
      ∀ (j : Fin Q.time.slabCount) (s : {x : ℝ // 0<x}),Q.time.slabLength j≤s.val →
      (a.slabFloorInternal gStar Cg Cr s).val.cells.toFinset.card≤K*(Q.spatial j).val.cells.toFinset.card := by
  obtain ⟨K,hK⟩ := exists_nat_ge (max ((r:ℝ)*2^gStar) (16*(r:ℝ)*Cg.val))
  refine ⟨K,?_⟩
  intro Cr Q hQ j s hs
  let d : {x : ℝ // 0<x} := ⟨Cr.val*s.val/Cg.val,
    div_pos (mul_pos Cr.property s.property) (zero_lt_one.trans_le Cg.property)⟩
  have hd : Cg.val*d.val=Cr.val*s.val := by
    change Cg.val*(Cr.val*s.val/Cg.val)=_
    field_simp [(zero_lt_one.trans_le Cg.property).ne']
  have hdia (c) (hc : c∈(Q.spatial j).val.cells) : diam c^2≤Cg.val*d.val := by
    rw [hd]
    exact (Q.active_diam_le_of_admissible_internal Cg Cr hQ j c hc).trans (mul_le_mul_of_nonneg_left hs Cr.property.le)
  have bound := a.uniformFloor_card_le_internal gStar d Cg.val (Q.spatial j) hdia
  have hr := a.rootCount_pos_internal
  have hn := (Q.spatial j).physical_cells_card_eq_roots_add_splits
  have one : (1:ℝ)≤(Q.spatial j).val.cells.toFinset.card := by exact_mod_cast (show 1≤(Q.spatial j).val.cells.toFinset.card by omega)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul]
  apply bound.trans (max_le _ _)
  · exact ((le_max_left _ _).trans hK).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) (Nat.cast_nonneg _)

/-- Comparison forests on every time coarsening of an admissible planar
mesh. Each is the least conforming overlay of its actual floor and the
spatial meshes of all contained competitor slabs. -/
theorem PlaneNVBInitialV2.coarsePath_comparisonForests_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ,∀ (Cr : {c : ℝ // 0<c}) (Q : SpaceTime), Q.IsAdmissibleInternal Cg Cr →
      ∀ C : TimePartition T,(∀ j : Fin Q.time.slabCount,∃ i : Fin C.slabCount,Q.time.slab j⊆C.slab i) →
      let N := fun i => a.slabFloorInternal gStar Cg Cr ⟨C.slabLength i,C.slabLength_pos i⟩
      ∃ S : Fin C.slabCount → Mesh,
        (∀ i,Ref (N i) (S i) ∧ (∀ j,Q.time.slab j⊆C.slab i → Ref (Q.spatial j) (S i)) ∧
          ∀ V,Ref (N i) V → (∀ j,Q.time.slab j⊆C.slab i → Ref (Q.spatial j) V) → Ref (S i) V) ∧
        (∑ i,(S i).val.cells.toFinset.card)≤K*Q.prismCount := by
  classical
  obtain ⟨K,hK⟩ := PlaneNVBInitialV2.slabFloor_card_le_competitor_internal (a:=a) (T:=T) gStar Cg
  refine ⟨K+1,?_⟩
  intro Cr Q hQ C hco N
  choose parent hp using hco
  have uniq j i (h : Q.time.slab j⊆C.slab i) : parent j=i := by
    by_contra ne
    obtain ⟨t,ht⟩ := Q.time.slab_nonempty j
    exact (C.slabs_disjoint _ _ ne).le_bot ⟨hp j ht,h ht⟩
  let J := fun i => Finset.univ.filter (fun j => parent j=i)
  have nonempty (i : Fin C.slabCount) : (J i).Nonempty := by
    obtain ⟨t,ht⟩ := C.slab_nonempty i
    have hu : t∈⋃ j,Q.time.slab j := by
      rw [Q.time.iUnion_slab_eq_Ioc,← C.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨i,ht⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    by_contra ne
    exact (C.slabs_disjoint _ _ ne).le_bot ⟨hp j hj,ht⟩
  let cost := fun j => (Q.spatial j).val.cells.toFinset.card
  let group := fun i => ∑ j∈J i,cost j
  have pay i : (N i).val.cells.toFinset.card≤K*group i := by
    obtain ⟨j,hj⟩ := nonempty i
    have he := (Finset.mem_filter.mp hj).2
    have b := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono j.castSucc_lt_succ)).mp (he ▸ hp j)
    have hs : Q.time.slabLength j≤C.slabLength i := sub_le_sub b.1 b.2
    exact (hK Cr Q hQ j ⟨_,C.slabLength_pos i⟩ hs).trans (Nat.mul_le_mul_left K
      (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hj))
  choose S hN hS least cnt using fun i => PlaneNVBMeshV2.exists_finiteOverlay_internal (J i) (N i) Q.spatial
  refine ⟨S,fun i => ⟨hN i,fun j h => hS i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,uniq j i h⟩),
    fun V h ls => least i V h (fun j hj => ls j ((Finset.mem_filter.mp hj).2 ▸ hp j))⟩,?_⟩
  have total : (∑ i,group i)=Q.prismCount := by
    rw [show (∑ i,group i)=∑ j,cost j from Finset.sum_fiberwise Finset.univ parent _]
    exact Fin.sum_univ_def _
  rw [← total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (cnt i).trans ((Nat.add_le_add_right (pay i) (group i)).trans_eq (by ring))

end SpaceTimeOptimality.Optimality
