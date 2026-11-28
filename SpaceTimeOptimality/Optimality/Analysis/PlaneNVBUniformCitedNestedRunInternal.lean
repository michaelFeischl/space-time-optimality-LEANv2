module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedNestedPrefixTerminationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialEligibleRegularEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorWeightComparisonInternal

/-! A finished planar nested run for every legal marking schedule, from
the manuscript's uniform analytic estimates and one common physical
projector-stability bound on the fixed spatial forest. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- A single positive horizon finishes every planar nested loop for any
prescribed iteration-dependent bulk marking. Every actual active edge and
its exact requested mark set are retained in the returned mesh list. -/
theorem planeNVBUniformCited_exists_finishedNestedRun_internal
    (p : {d : ℕ // 1 ≤ d}) (k : {d : ℕ // 2 ≤ d})
    (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (Carea : {c : ℝ // 0 < c})
    (projectors : ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      M.FullMassProjectorAreaStabilityAtInternal p Carea)
    (augmented : ∀ Cstb, PlaneNVBCitedUniformAugmentedInternal (a := a) p k Cstb Cg Cr)
    (quasiBest : ∀ Cstb, PlaneNVBCitedUniformQuasiBestInternal (a := a) p k Cstb Cg Cr)
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k)
    (spatial : PlaneNVBCitedSpatialEligibleRegularEstimatesInternal Ω r a (k.val-2) p Cr)
    (θ : {v : ℝ // 0 < v ∧ v ≤ 1}) (rate : {v : ℝ // 0 < v ∧ v < 1}) :
    ∃ L : ℕ, 0 < L ∧ ∀ (P : SpaceTime) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
      (start : P.ComparisonMeshInternal k Cg Cr),
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let hxQ (Q : Mesh) := P.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI (Q : Mesh) := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η (Q : Mesh) := Q.val.measuredEstimatorInternal P.time (k.val-2) (hI Q) p x (hxQ Q) f hf
      let localSq (Q : Mesh) := Q.val.measuredLocalSqInternal P.time (k.val-2) (hI Q) p x (hxQ Q) f hf
      0 < η start → ∀ mark : ℕ → (Q : Mesh) → Finset Q.val.BulkTagInternal,
        (∀ i < L, ∀ Q, rate.val * η start < η Q →
          Q.val.IsBulkMarkingInternal (fun t => (localSq Q t).val) θ.val (mark i Q)) →
        let move (i : ℕ) (Q U : Mesh) :=
          Q.val.IsBulkMarkingInternal (fun t => (localSq Q t).val) θ.val (mark i Q) ∧
          Q.val.IsProperMarkedRealizationInternal U.val k Cg (mark i Q)
        ∃ tail : List Mesh, 1 ≤ tail.length ∧ tail.length ≤ L ∧
          (start :: tail).IsChain (fun Q U => rate.val * η start < η Q ∧ ∃ i, move i Q U) ∧
          (∀ i : Fin tail.length, move i.val ((start :: tail)[i.val]) (tail[i.val])) ∧
          η (tail.getLastD start) ≤ rate.val * η start := by
  obtain ⟨σ, transport⟩ := a.exists_fullMassProjectorStabilityTransport_internal
  let Cdiam := planeNVBProjectorShapeScaledCoefficientInternal σ Carea
  have hdiam (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
      M.FullMassProjectorStabilityAtInternal p Cdiam := (transport M p Carea).1 (projectors M)
  have used (Q : SpaceTime) : Q.UsesMassProjectorStabilityInternal p Cdiam :=
    fun i => ⟨hdiam (Q.spatial i), hdiam (planeNVBReducedSpatialInternal Q.time Q.spatial i)⟩
  have regular := planeNVBCitedSpatialRegular_of_eligible_internal Ω r a (k.val-2) p Cr Cdiam spatial hdiam
  obtain ⟨γ, hγ⟩ := augmented Cdiam
  obtain ⟨K, hK⟩ := quasiBest Cdiam
  obtain ⟨R, hR⟩ := reliable
  obtain ⟨L, hL, termination⟩ := planeNVBCitedNestedPrefix_termination_internal
    (T := T) p k Cg Cr γ R K regular θ rate
  refine ⟨L, hL, ?_⟩
  intro P x hx f hf start Mesh hxQ hI η localSq pos mark hmark move
  obtain ⟨tail, hlen, chain, indexed, horizon⟩ :=
    planeNVB_exists_measuredNestedPrefix_internal P p k Cg Cr x hx f hf θ rate start L mark hmark
  have lastOk : η (tail.getLastD start) ≤ rate.val * η start := by
    apply termination P x hx f hf start tail pos hlen
    · apply chain.imp
      rintro Q U ⟨active, i, bulk, geom⟩
      exact ⟨active, mark i Q, bulk, geom⟩
    · exact horizon
    · exact fun Q _ => hγ Q.val Q.property.2 (used Q.val)
    · exact hR Cdiam P Cg Cr start (used start.val) x (hxQ start) f hf
    · let last := tail.getLastD start
      exact hK P last (used last.val) x (hxQ last) f
  have nonempty : 1 ≤ tail.length := by
    cases tail with
    | nil => exact ((mul_lt_of_lt_one_left pos rate.property.2).not_ge lastOk).elim
    | cons => exact Nat.succ_pos _
  exact ⟨tail, nonempty, hlen, chain, indexed, lastOk⟩

end SpaceTimeOptimality.Optimality
