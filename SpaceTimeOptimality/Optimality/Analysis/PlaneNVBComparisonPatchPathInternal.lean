module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBComparisonForestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchStrictProgressV2Internal
public import Mathlib.Order.RelSeries

/-! Counted histories of actual conforming patches for the spatial comparison
forests. Patch count is bounded by physical cell growth; a patch need not split
only one triangle. No score or capped-search conclusion is asserted here. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Any genuine fixed-patch history gives a finite comparator chain. Its cost
is the initial physical cell count plus the number of executed patches. -/
theorem PlaneNVBMeshV2.fixedPatchReachable_exists_counted_chain_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N S : PlaneNVBMeshV2 Ω r a)
    (history : Relation.ReflTransGen (FixedPatchStep (a := a)) N S) :
    ∃ (L : ℕ) (Γ : Fin (L + 1) → PlaneNVBMeshV2 Ω r a),
      Γ 0 = N ∧ Γ (Fin.last L) = S ∧
      (∀ i : Fin L, FixedPatchStep (Γ i.castSucc) (Γ i.succ)) ∧
      N.val.cells.toFinset.card + L ≤ S.val.cells.toFinset.card := by
  have chain : ∃ p : RelSeries {z : PlaneNVBMeshV2 Ω r a × PlaneNVBMeshV2 Ω r a |
      FixedPatchStep z.1 z.2}, p.head = N ∧ p.last = S := by
    induction history with
    | refl => exact ⟨RelSeries.singleton _ N, rfl, rfl⟩
    | @tail U V _ step ih =>
      obtain ⟨p, start, finish⟩ := ih
      refine ⟨p.snoc V (by
        change FixedPatchStep p.last V
        rw [finish]
        exact step), ?_, ?_⟩
      · exact (RelSeries.head_snoc _ _ _).trans start
      · exact RelSeries.last_snoc _ _ _
  obtain ⟨p, start, finish⟩ := chain
  let counts : LTSeries ℕ := {
    length := p.length
    toFun := fun i => (p i).val.cells.toFinset.card
    step := by
      intro i
      obtain ⟨terminal, leaf, _, split⟩ := p.step i
      change (p i.castSucc).val.cells.toFinset.card < (p i.succ).val.cells.toFinset.card
      rw [physical_cells_card_eq_leafNodes_length, physical_cells_card_eq_leafNodes_length, split]
      exact PlaneNVBRawForestMeshV2.leafNodes_length_lt_splitRefinementEdgeStar _ terminal leaf }
  have bound := counts.head_add_length_le_nat
  change p.head.val.cells.toFinset.card + p.length ≤ p.last.val.cells.toFinset.card at bound
  rw [start, finish] at bound
  exact ⟨p.length, p, start, finish, p.step, bound⟩

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a := a))

/-- The actual least comparison overlays admit indexed patch histories from
actual slab floors. One constant, chosen before the competitor and reverse-CFL
parameter, pays for the sum of all root-plus-patch costs. -/
theorem PlaneNVBInitialV2.coarsePath_comparisonPatchHistories_internal
    (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) :
    ∃ K : ℕ, ∀ (Cr : {c : ℝ // 0 < c}) (Q : SpaceTime), Q.IsAdmissibleInternal Cg Cr →
      ∀ C : TimePartition T, (∀ j : Fin Q.time.slabCount,
        ∃ i : Fin C.slabCount, Q.time.slab j ⊆ C.slab i) →
      let N := fun i => a.slabFloorInternal gStar Cg Cr ⟨C.slabLength i, C.slabLength_pos i⟩
      ∃ (S : Fin C.slabCount → Mesh) (L : Fin C.slabCount → ℕ)
        (Γ : (i : Fin C.slabCount) → Fin (L i + 1) → Mesh),
        (∀ i, Ref (N i) (S i) ∧
          (∀ j, Q.time.slab j ⊆ C.slab i → Ref (Q.spatial j) (S i)) ∧
          ∀ V, Ref (N i) V → (∀ j, Q.time.slab j ⊆ C.slab i → Ref (Q.spatial j) V) →
            Ref (S i) V) ∧
        (∀ i, Γ i 0 = N i ∧ Γ i (Fin.last (L i)) = S i ∧
          (∀ k : Fin (L i), PlaneNVBMeshV2.FixedPatchStep (Γ i k.castSucc) (Γ i k.succ)) ∧
          (N i).val.cells.toFinset.card + L i ≤ (S i).val.cells.toFinset.card) ∧
        (∑ i, (S i).val.cells.toFinset.card) ≤ K * Q.prismCount ∧
        (∑ i, ((N i).val.cells.toFinset.card + L i)) ≤ K * Q.prismCount := by
  classical
  obtain ⟨K, comparison⟩ := a.coarsePath_comparisonForests_internal (T := T) gStar Cg
  refine ⟨K, ?_⟩
  intro Cr Q admissible C coarsening N
  obtain ⟨S, overlays, total⟩ := comparison Cr Q admissible C coarsening
  choose L Γ start finish steps count using fun i =>
    PlaneNVBMeshV2.fixedPatchReachable_exists_counted_chain_internal (N i) (S i) (overlays i).1
  refine ⟨S, L, Γ, overlays, fun i => ⟨start i, finish i, steps i, count i⟩, total, ?_⟩
  exact (Finset.sum_le_sum fun i _ => count i).trans total

end SpaceTimeOptimality.Optimality
