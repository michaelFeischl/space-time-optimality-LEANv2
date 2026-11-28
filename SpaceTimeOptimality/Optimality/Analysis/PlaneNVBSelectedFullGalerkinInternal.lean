module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAlternateGalerkinInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientContinuousTraceInternal

/-! The actual initial H trace and the full initial/temporal alternate-test
equation of the selected planar physical Radau solution. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The selected solve has the prescribed actual H trace, obtained from
its same continuous polynomial representative. -/
theorem planeNVBSelectedAmbient_initialTrace_internal
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d}) (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) :
    let u := planeNVBSelectedAmbientXInternal I M j p x hx f
    heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
      (heatAmbientAsWeakGraphInternal n₂ Ω T u) = x.value.val := by
  intro u
  have solve := planeNVB_projectedTime_existsUnique_internal I M j p x hx f
  let B := solve.choose
  have hB := solve.choose_spec.1
  have cont := heatPhysicalProjectedTime_continuousRepresentative_internal n₂ Ω I j _ _ x f B hB
  let w := cont.choose
  have ambient := heatPhysicalProjectedTime_ambient_existsUnique_internal n₂ Ω I j _ _ x f B hB
  have hu := heatAmbient_trace_of_continuous_value_internal n₂ Ω T u w ambient.choose_spec.1.1
  let i : Fin I.slabCount := ⟨0, I.slabCount_pos⟩
  have hz : I.cut i.castSucc = 0 := I.cut_zero
  have hright : 0 ≤ I.cut i.succ := hz ▸ (I.cut_strictMono i.castSucc_lt_succ).le
  have hw := cont.choose_spec.1 i 0 ⟨hz.le, hright⟩ ⟨le_rfl, T.property.le⟩
  have hfirst : PolynomialModule.eval 0 (B i) = x := by
    have hleft := (hB.choose_spec.2 i).1.2.1
    rw [hz] at hleft
    exact hleft.trans hB.choose_spec.1
  exact hu.trans (congrArg (fun z : V₂ => z.value.val) (hw.trans hfirst))

/-- Both independent components of the source alternate test product occur:
the initial spatial test and every alternate temporal test. -/
theorem planeNVBSelectedFullAlternateGalerkin_internal
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d}) (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) :
    let u := planeNVBSelectedAmbientXInternal I M j p x hx f
    let d := (planeNVBSelectedAlternateGalerkin_internal I M j p x hx f).choose
    let D := I.radauAdjointTestSpaceInternal j
      (fun i => planeNVBConformingFESubmoduleInternal p (M i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i))
    ∀ (s : planeNVBConformingFESubmoduleInternal p (M ⟨0, I.slabCount_pos⟩)) (v : D),
      inner ℝ (heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
        (heatAmbientAsWeakGraphInternal n₂ Ω T u)) s.val.value.val +
        heatAmbientGraphBilinearInternal n₂ Ω T (heatAmbientGraphPointInternal n₂ Ω T u) v.val =
        inner ℝ x.value.val s.val.value.val + heatTimeDualPairingInternal n₂ Ω T d v.val := by
  intro u d D s v
  have ht := planeNVBSelectedAmbient_initialTrace_internal I M j p x hx f
  have hv := (planeNVBSelectedAlternateGalerkin_internal I M j p x hx f).choose_spec.1.2 v
  exact congrArg₂ (· + ·) (congrArg (fun z => inner ℝ z s.val.value.val) ht) hv

end SpaceTimeOptimality.Optimality
