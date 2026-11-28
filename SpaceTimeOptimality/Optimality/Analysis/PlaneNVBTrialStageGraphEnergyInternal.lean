module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal

/-! The actual global trial has the sum of its physical slab graph energies
and its initial H-trace energy. The ambient field is identified by its complete
polynomial-family characterization. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- Full ambient uniqueness identifies the constructed energy field with the
actual global trial, including its unrestricted incoming H trace. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_sourceEnergy_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    let i₀ : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
    heatAmbientXSourceEnergyInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2 =
      (∑ i, oneDimDirichletPolynomialEnergyInternal
        (Q.time.cut i.castSucc) (Q.time.cut i.succ) J (P.val i)) +
      ‖(PolynomialModule.eval (Q.time.cut i₀.castSucc) (P.val i₀)).value.val‖ ^ 2 := by
  intro J i₀
  let z := Q.trialStageAmbientInternal p k P
  have hz := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec
  obtain ⟨X, hvalue, hderiv, henergy⟩ :=
    planeNVBSpatialTransfer_ambientCoordinates_internal Q.time z.1 P.val hz.1.1
  have hX : X = z.2 := congrArg Prod.snd (hz.2 (z.1, X) ⟨hz.1.1, hvalue, hderiv⟩)
  rw [hX] at henergy
  have hcut : Q.time.cut i₀.castSucc = 0 := Q.time.cut_zero
  have hmem : 0 ∈ Icc (Q.time.cut i₀.castSucc) (Q.time.cut i₀.succ) := by
    rw [hcut]
    exact ⟨le_rfl, (hcut ▸ Q.time.cut_strictMono i₀.castSucc_lt_succ).le⟩
  have hinit : z.1 ⟨0, le_rfl, T.property.le⟩ =
      PolynomialModule.eval (Q.time.cut i₀.castSucc) (P.val i₀) := by
    have hzero : z.1 ⟨0, le_rfl, T.property.le⟩ =
        PolynomialModule.eval 0 (P.val i₀) := hz.1.1 i₀ 0 hmem ⟨le_rfl, T.property.le⟩
    exact hzero.trans (congrArg (fun t => PolynomialModule.eval t (P.val i₀)) hcut.symm)
  rw [hinit] at henergy
  exact henergy

/-- The squared Hilbert graph-coordinate norm of the same actual trial is
the physical slab-energy sum plus its actual initial H-trace square. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_graphNorm_sq_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    let i₀ : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
    ‖heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2‖ ^ 2 =
      (∑ i, oneDimDirichletPolynomialEnergyInternal
        (Q.time.cut i.castSucc) (Q.time.cut i.succ) J (P.val i)) +
      ‖(PolynomialModule.eval (Q.time.cut i₀.castSucc) (P.val i₀)).value.val‖ ^ 2 := by
  intro J i₀
  rw [heatAmbientGraphPoint_norm_sq_internal]
  exact Q.trialStageAmbient_sourceEnergy_internal p k P

end SpaceTimeOptimality.Optimality
