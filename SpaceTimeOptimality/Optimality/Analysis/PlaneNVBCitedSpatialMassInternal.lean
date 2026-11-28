module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialPatchMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialYoungInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal

/-! Squared planar spatial mass recurrence derived from, rather than assumed
in place of, the two source-cited A1x/A2x norm inequalities on actual physical
parent patches. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The source A1x/A2x patch conclusions imply the actual one-step planar
spatial squared-mass reduction. The cited norm inequalities are explicit
inputs; this theorem proves their mass consequence for the selected solutions
and genuine physical parent patches. The A2x caller must establish strict
active and outgoing reduced descendants on the marked patch. -/
theorem citedSpatial_mass_of_patchEstimates_internal
    (P Q : Mesh) {k : {d : ℕ // 2 ≤ d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hxP : x ∈ planeNVBConformingFESpace p
      (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (hxQ : x ∈ planeNVBConformingFESpace p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (S : Finset P.PrismTagInternal) (Λ1 Λ2 δ : ℝ)
    (hΛ1 : 0 ≤ Λ1) (hΛ2 : 0 ≤ Λ2) (hδ : 0 < δ)
    (hA1 : Real.sqrt (P.spatialPatchMassInternal Q reach j p x hxQ f Sᶜ) ≤
      Real.sqrt (∑ b ∈ Sᶜ,
        (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) +
        Λ1 * ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖)
    (hA2 : Real.sqrt (P.spatialPatchMassInternal Q reach j p x hxQ f S) ≤
      Real.sqrt (Real.sqrt (1 / 2 : ℝ)) *
        Real.sqrt (∑ b ∈ S,
          (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) +
        Λ2 * ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖) :
    (∑ q : Q.PrismTagInternal,
      (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hxQ f q.1 q.2).val) ≤
      (1 + δ) *
        ((∑ b ∈ Sᶜ,
          (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) +
         Real.sqrt (1 / 2 : ℝ) *
          (∑ b ∈ S,
            (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val)) +
      (1 + 1 / δ) * (Λ1 ^ 2 + Λ2 ^ 2) *
        ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖ ^ 2 := by
  classical
  let d := ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
    planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖
  let fm := P.spatialPatchMassInternal Q reach j p x hxQ f S
  let fu := P.spatialPatchMassInternal Q reach j p x hxQ f Sᶜ
  let om := ∑ b ∈ S,
    (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val
  let ou := ∑ b ∈ Sᶜ,
    (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val
  have hfm : 0 ≤ fm := P.spatialPatchMass_nonneg_internal Q reach j p x hxQ f S
  have hfu : 0 ≤ fu := P.spatialPatchMass_nonneg_internal Q reach j p x hxQ f Sᶜ
  have hom : 0 ≤ om := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hou : 0 ≤ ou := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hpair := planeNVB_twoPatch_young_internal
    (Real.sqrt_nonneg fu) (Real.sqrt_nonneg fm)
    (Real.sqrt_nonneg ou) (Real.sqrt_nonneg om)
    (mul_nonneg hΛ1 hd) (mul_nonneg hΛ2 hd) hδ hA1 hA2
  have hsum := P.spatialPatchMass_add_compl_internal Q reach j p x hxQ f S
  change fm + fu = _ at hsum
  rw [Real.sq_sqrt hfu, Real.sq_sqrt hfm,
    Real.sq_sqrt hou, Real.sq_sqrt hom] at hpair
  have herr : (Λ1 * d) ^ 2 + (Λ2 * d) ^ 2 = (Λ1 ^ 2 + Λ2 ^ 2) * d ^ 2 := by ring
  rw [herr] at hpair
  calc
    _ = fu + fm := by rw [← hsum]; exact add_comm _ _
    _ ≤ _ := by simpa only [mul_assoc] using hpair

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
