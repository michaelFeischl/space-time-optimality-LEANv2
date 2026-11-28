module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNestedPrismParentsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpatialIndicatorInternal

/-! Actual selected fine spatial squared mass over the physical descendants
of an old planar prism patch. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- Actual fine spatial squared mass whose parent lies in a chosen old patch. -/
noncomputable def spatialPatchMassInternal (P Q : Mesh) {k : {d : ℕ // 2 ≤ d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (S : Finset P.PrismTagInternal) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => P.prismParentInternal Q reach q ∈ S),
    (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f q.1 q.2).val

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
