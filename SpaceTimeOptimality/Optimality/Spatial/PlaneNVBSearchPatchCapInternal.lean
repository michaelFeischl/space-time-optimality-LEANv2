module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFiniteSearchMeetInternal

/-! Every conforming spatial patch step triggered by a positive finite search
weight stays inside the fine overlay, for all choices of marked leaf and
incident descent. This is the search invariant in `gen:finite-space`. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Ref" => Relation.ReflTransGen (FixedPatchStep (a := a))

/-- An actual current leaf has positive weight, and a conforming split is made
at the end of an arbitrary incident descent from that leaf. -/
def PositivePricePatchStepInternal (w : PlaneNVBNode r → NNReal) (S U : Mesh) : Prop :=
  ∃ b ∈ S.val.leafNodes, 0 < w b ∧ ∃ t ∈ S.val.leafNodes,
    Relation.ReflTransGen (PlaneNVBRawForestMeshV2.UnmatchedDescent S.val) b t ∧
    U.val = S.val.splitRefinementEdgeStar t

private theorem positive_step_inside (w : PlaneNVBNode r → NNReal) (S U H : Mesh)
    (support : ∀ b, 0 < w b → PlaneNVBTree.isInternalAt (H.val.refinement b.root) b.path)
    (inside : Ref S H) (step : PositivePricePatchStepInternal w S U) : Ref U H := by
  obtain ⟨b, _, hb, t, ht, descent, split⟩ := step
  have interior := PlaneNVBRawForestMeshV2.internalAt_of_unmatchedDescent_reach
    S.val H.val S.property H.property b t descent (support b hb)
  have necessary z (hz : z ∈ S.val.refinementEdgeStar t) :
      PlaneNVBTree.isInternalAt (H.val.refinement z.root) z.path := by
    by_cases eq : t = z
    · subst z
      exact interior
    · obtain ⟨leaf, edge⟩ := (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff S.val t z).mp hz
      exact PlaneNVBRawForestMeshV2.incident_neighbor_internal_of_marked_internal
        S.val H.val S.property H.property t z ht leaf eq edge interior
  apply (fixedPatchReachable_iff_history_internal _ _).mpr
  rw [split]
  exact PlaneNVBRawForestMeshV2.splitRefinementEdgeStar_internal_subset_target
    S.val H.val t ((fixedPatchReachable_iff_history_internal _ _).mp inside) necessary

/-- Each executed patch consumes at least one of the triangles available
between the initial forest and the cap. -/
theorem positiveSearchSteps_le_cap_internal (w : PlaneNVBNode r → NNReal) (H : Mesh)
    (support : ∀ b, 0 < w b → PlaneNVBTree.isInternalAt (H.val.refinement b.root) b.path)
    (S : ℕ → Mesh) (N : ℕ) (start : Ref (S 0) H)
    (steps : ∀ n < N, PositivePricePatchStepInternal w (S n) (S (n+1))) :
    (S 0).val.cells.toFinset.card + N ≤ H.val.cells.toFinset.card := by
  have stage (m : ℕ) (hm : m ≤ N) : Ref (S m) H ∧
      (S 0).val.leafNodes.length + m ≤ (S m).val.leafNodes.length := by
    induction m with
    | zero => exact ⟨start, by simp⟩
    | succ m ih =>
      obtain ⟨inside, count⟩ := ih (by omega)
      have next := steps m (by omega)
      refine ⟨positive_step_inside w _ _ H support inside next, ?_⟩
      obtain ⟨_, _, _, t, ht, _, split⟩ := next
      have lt := PlaneNVBRawForestMeshV2.leafNodes_length_lt_splitRefinementEdgeStar (S m).val t ht
      rw [← split] at lt
      omega
  obtain ⟨inside, count⟩ := stage N le_rfl
  simp only [physical_cells_card_eq_leafNodes_length]
  exact count.trans ((S N).val.leafNodes_length_le_of_internal_subset H.val
    ((fixedPatchReachable_iff_history_internal _ _).mp inside))

variable {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount)

theorem finiteSearch_positive_internalInCap_internal (H : Mesh)
    (cover : ∀ i,I.slab i⊆K.slab s → Ref (M i) H) (b : PlaneNVBNode r)
    (pos : 0 < planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s b) :
    PlaneNVBTree.isInternalAt (H.val.refinement b.root) b.path := by
  by_contra absent
  have zero := planeNVBSearchCellTruncatedPrice_zero_internal I M j p x hx f K s b
    (fun i hi hb => absent ((fixedPatchReachable_iff_history_internal _ _).mp (cover i hi) b hb))
  exact pos.ne' zero

/-- At every finite stage of the positive-weight search, the current conforming
forest can still reach the cap by genuine fixed patches. -/
theorem finiteSearch_patches_inside_internal (G H S : Mesh)
    (gh : Ref G H) (cover : ∀ i,I.slab i⊆K.slab s → Ref (M i) H)
    (run : Relation.ReflTransGen (PositivePricePatchStepInternal
      (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s)) G S) : Ref S H := by
  induction run with
  | refl => exact gh
  | tail _ step ih =>
    exact positive_step_inside _ _ _ H (finiteSearch_positive_internalInCap_internal I M j p x hx f K s H cover) ih step

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
