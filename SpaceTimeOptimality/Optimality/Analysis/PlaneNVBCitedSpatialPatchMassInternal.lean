module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialPatchMassInternal

/-! Exact finite physical-prism patch accounting for the selected planar
spatial indicator.  This is the geometric indexing needed for the cited A1x
and A2x estimates; no estimator inequality is assumed here. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The physical descendant patches partition the entire selected fine
spatial squared mass, with no multiplicity or discarded prism. -/
theorem sum_spatialPatchMass_internal (P Q : Mesh) {k : {d : ℕ // 2 ≤ d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    (∑ b : P.PrismTagInternal,
      P.spatialPatchMassInternal Q reach j p x hx f {b}) =
        ∑ q : Q.PrismTagInternal,
          (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f q.1 q.2).val := by
  classical
  simpa only [spatialPatchMassInternal, Finset.mem_singleton, Finset.sum_filter] using
    P.sum_prismPatches_internal Q reach
      (fun q => (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f q.1 q.2).val)

theorem spatialPatchMass_nonneg_internal (P Q : Mesh) {k : {d : ℕ // 2 ≤ d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) (S : Finset P.PrismTagInternal) :
    0 ≤ P.spatialPatchMassInternal Q reach j p x hx f S := by
  classical
  unfold spatialPatchMassInternal
  exact Finset.sum_nonneg fun q _ => NNReal.coe_nonneg _

/-- The marked and unmarked physical parent patches partition the fine
selected spatial mass, for every possible finite mark and tie choice. -/
theorem spatialPatchMass_add_compl_internal (P Q : Mesh) {k : {d : ℕ // 2 ≤ d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) (S : Finset P.PrismTagInternal) :
    P.spatialPatchMassInternal Q reach j p x hx f S +
      P.spatialPatchMassInternal Q reach j p x hx f Sᶜ =
        ∑ q : Q.PrismTagInternal,
          (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f q.1 q.2).val := by
  classical
  simpa only [spatialPatchMassInternal, Finset.mem_compl] using
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Q.PrismTagInternal)
      (fun q => P.prismParentInternal Q reach q ∈ S)
      (fun q => (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f q.1 q.2).val)

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
