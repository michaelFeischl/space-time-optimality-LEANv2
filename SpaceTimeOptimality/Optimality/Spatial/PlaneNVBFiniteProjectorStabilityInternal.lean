module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFiniteProjectorWeightInternal
public import Mathlib.Data.Finset.Lattice.Fold

/-! Finite-mesh projector stability. The bounds can vary between meshes
and between pairs of admissible levels. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- For one actual finite mesh there exists some finite bound for both
the full-H weighted mass estimate and the V-energy estimate. -/
theorem PlaneNVBMeshV2.exists_finiteFullMassProjectorStability_internal
    (M : Mesh) (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : {c : ℝ // 0 < c}, M.FullMassProjectorStabilityAtInternal p C := by
  obtain ⟨E, equiv⟩ := M.exists_finiteDiameterMassEquivalence_internal
  let J := spatialH10ValueContinuousInternal n₂ Ω
  let V := planeNVBConformingFESubmoduleInternal p M
  let P := M.fullMassProjectorInternal p
  let PH := (J.comp V.subtypeL).comp P
  let PV := P.comp J
  have hJ (v : SpatialH10 n₂ Ω) : J v = v.value.val := spatialH10ValueLinear_apply ..
  have hPH (h : SpatialL2 n₂ Ω) : ‖(P h).val.value.val‖ ≤ ‖PH‖ * ‖h‖ := by
    calc
      _ = ‖PH h‖ := congrArg norm (hJ (P h).val).symm
      _ ≤ _ := PH.le_opNorm h
  let cH := E.val * (‖PH‖ * E.val)
  let C := max cH ‖PV‖ + 1
  have hc : 0 < C := by
    dsimp only [C]
    linarith only [le_max_right cH ‖PV‖, norm_nonneg PV]
  have hH : cH ≤ C := by dsimp only [C]; linarith only [le_max_left cH ‖PV‖]
  have hV : ‖PV‖ ≤ C := by dsimp only [C]; linarith only [le_max_right cH ‖PV‖]
  refine ⟨⟨C, hc⟩, ?_, ?_⟩
  · intro h
    let W := M.fullInvDiameterMassNormInternal h
    have hW : 0 ≤ W := Real.sqrt_nonneg _
    calc
      _ ≤ E.val * ‖(P h).val.value.val‖ := (equiv _).1
      _ ≤ E.val * (‖PH‖ * ‖h‖) := mul_le_mul_of_nonneg_left (hPH h) E.property.le
      _ ≤ E.val * (‖PH‖ * (E.val * W)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (equiv h).2 (norm_nonneg _)) E.property.le
      _ = cH * W := by dsimp only [cH]; ring
      _ ≤ C * W := mul_le_mul_of_nonneg_right hH hW
  · intro u
    calc
      _ = ‖PV u‖ := congrArg (fun h => ‖P h‖) (hJ u).symm
      _ ≤ ‖PV‖ * ‖u‖ := PV.le_opNorm u
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)

private theorem finite_sites {ι : Type*} [Fintype ι] (p : {q : ℕ // 1 ≤ q}) (sites : ι → Mesh) :
    ∃ C : {c : ℝ // 0 < c}, ∀ i, (sites i).FullMassProjectorStabilityAtInternal p C := by
  classical
  choose coeff stable using fun i => (sites i).exists_finiteFullMassProjectorStability_internal p
  let w (i : ι) : NNReal := ⟨(coeff i).val, (coeff i).property.le⟩
  let m := Finset.univ.sup w
  let C : {c : ℝ // 0 < c} := ⟨max 1 (m : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  refine ⟨C, ?_⟩
  intro i
  have hwi : w i ≤ m := Finset.le_sup (f := w) (Finset.mem_univ i)
  have hi : (coeff i).val ≤ C.val :=
    (show (coeff i).val ≤ (m : ℝ) from hwi).trans (le_max_right _ _)
  refine ⟨fun h => ((stable i).1 h).trans (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)),
    fun u => ((stable i).2 u).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))⟩

/-- A single finite maximum suffices on the old and new active and reduced
sites. This coefficient is selected only after the two actual partitions. -/
theorem planeNVB_exists_pairUsedMassProjectorStability_internal
    {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : {c : ℝ // 0 < c}, P.UsesMassProjectorStabilityInternal p C ∧
      Q.UsesMassProjectorStabilityInternal p C := by
  let sites : (Fin P.time.slabCount ⊕ Fin Q.time.slabCount) × Bool → Mesh
    | (.inl i, false) => P.spatial i
    | (.inl i, true) => planeNVBReducedSpatialInternal P.time P.spatial i
    | (.inr i, false) => Q.spatial i
    | (.inr i, true) => planeNVBReducedSpatialInternal Q.time Q.spatial i
  obtain ⟨C, stable⟩ := finite_sites p sites
  exact ⟨C, fun i => ⟨stable (.inl i, false), stable (.inl i, true)⟩,
    fun i => ⟨stable (.inr i, false), stable (.inr i, true)⟩⟩

end SpaceTimeOptimality.Optimality
