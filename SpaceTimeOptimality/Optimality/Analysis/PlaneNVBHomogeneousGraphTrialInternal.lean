module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialEmbeddingInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialRefinementInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialStageFiniteInternal

/-! Literal homogeneous planar trial subspaces of the common weak heat
graph and its Hilbert product coordinates, with finite dimension and nesting. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem slab_le (I : TimePartition T) (i : Fin I.slabCount) :
    volume.restrict (I.slab i) ≤ μT := by
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
  exact heatTimeSlabMeasure_le_global_internal T I i

private theorem weak_eq (I : TimePartition T) (v w : HeatWeakTimeGraphInternal n₂ Ω T)
    (h : ∀ i, (show Lp V₂ 2 μT from v.val) =ᵐ[volume.restrict (I.slab i)]
      (show Lp V₂ 2 μT from w.val)) : v = w := by
  apply Subtype.ext
  apply Lp.ext
  have he : (show Lp V₂ 2 μT from v.val) =ᵐ[volume.restrict (Ioc 0 T.val)]
      (show Lp V₂ 2 μT from w.val) := by
    rw [← I.iUnion_slab_eq_Ioc]
    exact (ae_eq_restrict_iUnion_iff (μ := volume) I.slab _ _).mpr h
  rwa [← restrict_Ioo_eq_restrict_Ioc] at he

/-- All genuine weak heat fields having an actual homogeneous FE polynomial
stage on the prescribed mesh. Membership is literal, not a span or solve range. -/
def PlaneNVBSpaceTimeMeshV2.homogeneousWeakTrialInternal
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m}) :
    Submodule ℝ (HeatWeakTimeGraphInternal n₂ Ω T) where
  carrier := {v | ∃ P : Q.homogeneousTrialStageInternal p k,
    ∀ i, (show Lp V₂ 2 μT from v.val) =ᵐ[volume.restrict (Q.time.slab i)]
      fun t => PolynomialModule.eval t (P.val i)}
  zero_mem' := by
    refine ⟨0, fun i => ?_⟩
    exact ((Lp.coeFn_zero V₂ 2 μT).filter_mono (ae_mono (slab_le Q.time i))).trans
      (Filter.Eventually.of_forall fun t => (map_zero (PolynomialModule.eval t)).symm)
  add_mem' := by
    rintro v w ⟨P, hP⟩ ⟨R, hR⟩
    refine ⟨P + R, fun i => ?_⟩
    filter_upwards [(Lp.coeFn_add (show Lp V₂ 2 μT from v.val)
      (show Lp V₂ 2 μT from w.val)).filter_mono (ae_mono (slab_le Q.time i)),
      hP i, hR i] with t he hp hr
    exact he.trans ((congrArg₂ (· + ·) hp hr).trans
      (map_add (PolynomialModule.eval t) (P.val i) (R.val i)).symm)
  smul_mem' := by
    rintro c v ⟨P, hP⟩
    refine ⟨c • P, fun i => ?_⟩
    filter_upwards [(Lp.coeFn_smul c (show Lp V₂ 2 μT from v.val)).filter_mono
      (ae_mono (slab_le Q.time i)), hP i] with t he hp
    exact he.trans ((congrArg (c • ·) hp).trans
      (map_smul (PolynomialModule.eval t) c (P.val i)).symm)

theorem PlaneNVBSpaceTimeMeshV2.mem_homogeneousWeakTrialInternal_iff
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (v : HeatWeakTimeGraphInternal n₂ Ω T) :
    v ∈ Q.homogeneousWeakTrialInternal p k ↔
      ∃ P : Q.homogeneousTrialStageInternal p k,
        ∀ i, (show Lp V₂ 2 μT from v.val) =ᵐ[volume.restrict (Q.time.slab i)]
          fun t => PolynomialModule.eval t (P.val i) := Iff.rfl

theorem PlaneNVBSpaceTimeMeshV2.homogeneousWeakTrial_trace_zero_internal
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (v : Q.homogeneousWeakTrialInternal p k) :
    heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T v.val = 0 := by
  obtain ⟨P, hP⟩ := v.property
  have ex := Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P
  have he : v.val = ex.choose := weak_eq Q.time v.val ex.choose
    (fun i => (hP i).trans (ex.choose_spec.1.1 i).symm)
  rw [he]
  exact ex.choose_spec.1.2

theorem PlaneNVBSpaceTimeMeshV2.homogeneousWeakTrial_finiteDimensional_internal
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m}) :
    FiniteDimensional ℝ (Q.homogeneousWeakTrialInternal p k) := by
  letI := Q.homogeneousTrialStage_finiteDimensional_internal p k
  obtain ⟨L, _, hL, _⟩ := Q.homogeneousTrialStage_linearEmbedding_internal p k
  have hrange : LinearMap.range L = Q.homogeneousWeakTrialInternal p k := by
    ext v
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨P, hL P⟩
    · rintro ⟨P, hP⟩
      exact ⟨P, weak_eq Q.time (L P) v (fun i => (hL P i).trans (hP i).symm)⟩
  rw [← hrange]
  infer_instance

/-- The source trial embedded by its actual derivative, value and initial
H trace in the one mesh-independent Hilbert graph product. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.homogeneousGraphTrialInternal
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m}) :
    Submodule ℝ (HeatAmbientGraphCoordinatesInternal n₂ Ω T) :=
  (Q.homogeneousWeakTrialInternal p k).map (heatWeakGraphCoordinateLinearInternal n₂ Ω T)

/-- Full physical membership characterization, including the same weak
field's genuine zero initial trace. -/
theorem PlaneNVBSpaceTimeMeshV2.mem_homogeneousGraphTrialInternal_iff
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (z : HeatAmbientGraphCoordinatesInternal n₂ Ω T) :
    z ∈ Q.homogeneousGraphTrialInternal p k ↔
      ∃ (P : Q.homogeneousTrialStageInternal p k) (v : HeatWeakTimeGraphInternal n₂ Ω T),
        (∀ i, (show Lp V₂ 2 μT from v.val) =ᵐ[volume.restrict (Q.time.slab i)]
          fun t => PolynomialModule.eval t (P.val i)) ∧
        heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T v = 0 ∧
        heatWeakGraphCoordinateLinearInternal n₂ Ω T v = z := by
  constructor
  · rintro ⟨v, ⟨P, hP⟩, hv⟩
    exact ⟨P, v, hP, Q.homogeneousWeakTrial_trace_zero_internal p k ⟨v, ⟨P, hP⟩⟩, hv⟩
  · rintro ⟨P, v, hP, _, hv⟩
    exact ⟨v, ⟨P, hP⟩, hv⟩

theorem PlaneNVBSpaceTimeMeshV2.homogeneousGraphTrial_finiteDimensional_internal
    (Q : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m}) :
    FiniteDimensional ℝ (Q.homogeneousGraphTrialInternal p k) := by
  letI := Q.homogeneousWeakTrial_finiteDimensional_internal p k
  unfold homogeneousGraphTrialInternal
  infer_instance

/-- Every actual reachable refinement contains the entire previous trial
subspace in the same Hilbert graph coordinates. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousGraphTrial_mono_internal
    (Q U : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U) :
    Q.homogeneousGraphTrialInternal p k ≤ U.homogeneousGraphTrialInternal p k := by
  apply Submodule.map_mono
  rintro v ⟨P, hP⟩
  obtain ⟨R, hR⟩ := Q.homogeneousTrialStage_refine_internal U p k reach P
  exact ⟨R, hR v.val hP⟩

end SpaceTimeOptimality.Optimality
