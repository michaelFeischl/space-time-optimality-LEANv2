module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBComparisonMesh

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayAdmissibleInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement
public import Mathlib.Logic.Function.Basic

/-! Finite histories and physical prism monotonicity for the entire planar
comparison class in Theorem 3.1(ii). -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "S" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T



private theorem step_parent {k : {q : ℕ // 2≤q}} {P Q : Mesh} (h : RefinementStepInternal k P Q) :
    P.time.IsEqualMSectionRefinement k Q.time ∧
      ∀ q,∃ i,Q.time.slab q ⊆ P.time.slab i ∧
        Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (Q.spatial q) := by
  cases h with
  | space I M i N patch =>
    refine ⟨.refl,fun q => ⟨q,Subset.rfl,?_⟩⟩
    change Relation.ReflTransGen _ (M q) (Function.update M i N q)
    by_cases eq : q=i
    · subst q
      rw [Function.update_self]
      exact .single patch
    · rw [Function.update_of_ne eq]
  | time P Q step i cuts inherit =>
    refine ⟨.single step,?_⟩
    intro q
    obtain ⟨b,hb,hc,hu⟩ := inherit q
    refine ⟨b,hb,?_⟩
    by_cases eq : b=i
    · obtain ⟨_,_,hx⟩ := hc eq
      exact hx
    · rw [(hu eq).2]

theorem reachable_parent_internal {k : {q : ℕ // 2≤q}} {P Q : Mesh}
    (h : Relation.ReflTransGen (RefinementStepInternal k) P Q) :
    P.time.IsEqualMSectionRefinement k Q.time ∧
      ∀ q,∃ i,Q.time.slab q ⊆ P.time.slab i ∧
        Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (Q.spatial q) := by
  induction h with
  | refl => exact ⟨.refl,fun i => ⟨i,Subset.rfl,.refl⟩⟩
  | tail _ step ih =>
    have h := step_parent step
    refine ⟨ih.1.trans h.1,?_⟩
    intro q
    obtain ⟨j,hj,rj⟩ := h.2 q
    obtain ⟨i,hi,ri⟩ := ih.2 j
    exact ⟨i,hj.trans hi,ri.trans rj⟩

/-- Counts are physical triangle-times-slab counts; one descendant
of each source slab already pays for all its original triangles. -/
theorem prismCount_le_of_reachable_internal {k : {q : ℕ // 2≤q}} {P Q : Mesh}
    (h : Relation.ReflTransGen (RefinementStepInternal k) P Q) : P.prismCount≤Q.prismCount := by
  classical
  choose b hb hr using (reachable_parent_internal h).2
  have surj : Function.Surjective b := by
    intro i
    obtain ⟨x,hx⟩ := P.time.slab_nonempty i
    have covered : x∈⋃ j,Q.time.slab j := by
      rw [Q.time.iUnion_slab_eq_Ioc,← P.time.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨i,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp covered
    refine ⟨j,?_⟩
    by_contra ne
    exact disjoint_left.mp (P.time.slabs_disjoint _ _ ne) (hb j hj) hx
  choose sel hs using surj
  have inj := Function.LeftInverse.injective hs
  let cost := fun i => (Q.spatial i).val.cells.toFinset.card
  have le (i) : (P.spatial i).val.cells.toFinset.card≤cost (sel i) := by
    have ref := hr (sel i)
    rw [hs] at ref
    simp only [cost,PlaneNVBMeshV2.physical_cells_card_eq_leafNodes_length]
    exact (P.spatial i).val.leafNodes_length_le_of_internal_subset _ ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp ref)
  unfold prismCount
  simp only [← Fin.sum_univ_def]
  exact (Finset.sum_le_sum (fun i _ => le i)).trans ((show (∑ i,cost (sel i))=∑ q∈Finset.univ.image sel,cost q by
    rw [Finset.sum_image inj.injOn]).le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
