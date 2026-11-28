module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceCharacterizationInternal

/-! One actual ambient-X lifting of the fixed initial datum, shared by
every reachable planar mesh, including its initial trace and derivative. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

private theorem ambient_eq_of_value (X Y : HeatAmbientXFTCIntersection n₂ Ω T)
    (h : X.val.1 = Y.val.1) : X = Y := by
  apply Subtype.ext
  apply Prod.ext h
  exact heatAmbientXFTCIntersection_pair_unique_internal n₂ Ω T X.val.1
    X.val.2 Y.val.2 X.property
    (Y.property.trans (congrArg (heatTimePivotLpInternal n₂ Ω T) h.symm))

private theorem trace_of_continuous_value
    (X : HeatAmbientXFTCIntersection n₂ Ω T)
    (w : C(Icc (0 : ℝ) T.val, V₂))
    (hv : (show Lp V₂ 2 μT from X.val.1) =ᵐ[μT]
      fun t => w (projIcc 0 T.val T.property.le t)) :
    heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
      (heatAmbientAsWeakGraphInternal n₂ Ω T X) =
      (w ⟨0, le_rfl, T.property.le⟩).value.val := by
  let z := heatAmbientAsWeakGraphInternal n₂ Ω T X
  let A := spatialH10ValueContinuousInternal n₂ Ω
  let H : C(Icc (0 : ℝ) T.val, SpatialL2 n₂ Ω) :=
    ⟨fun t => A (w t), A.continuous.comp w.continuous⟩
  have he : H = (heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose_spec.2
    filter_upwards [hv, heatWeakTimeGraphValueHInternal_ae n₂ Ω T z] with t ht hz
    intro htime
    have hcc : t ∈ Icc 0 T.val := ⟨htime.1.le, htime.2.le⟩
    have hv' : (show Lp V₂ 2 μT from X.val.1) t = w ⟨t, hcc⟩ := by
      simpa only [projIcc_of_mem _ hcc] using ht
    exact (congrArg A hv'.symm).trans hz.symm
  change (heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose
    ⟨0, le_rfl, T.property.le⟩ = _
  rw [← he]
  exact spatialH10ValueContinuousInternal_apply n₂ Ω (w ⟨0, le_rfl, T.property.le⟩)

/-- The same original-first-slab ramp is a single genuine X field, with the
prescribed H trace, and has active/reduced FE polynomial pieces and its actual
weak derivative on every reachable planar mesh. -/
theorem PlaneNVBSpaceTimeMeshV2.firstSlabRamp_ambient_internal
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m}) (p : {d : ℕ // 1 ≤ d})
    (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    let b := P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      ((show Lp V₂ 2 μT from X.val.1) =ᵐ[μT] fun t => max (1 - t / b) 0 • x) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
        (heatAmbientAsWeakGraphInternal n₂ Ω T X) = x.value.val ∧
      ∀ (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q →
        ∃ A : Fin Q.time.slabCount → PolynomialModule ℝ V₂,
          (∀ q n, 1 < n → (A q).coeff n = 0) ∧
          (∀ q t, t ∈ Q.time.slab q →
            PolynomialModule.eval t (A q) ∈ planeNVBConformingFESpace p (Q.spatial q)) ∧
          (∀ q, PolynomialModule.eval (Q.time.cut q.succ) (A q) ∈
            planeNVBConformingFESpace p
              (planeNVBReducedSpatialInternal Q.time Q.spatial q)) ∧
          (∀ q t, t ∈ Icc (Q.time.cut q.castSucc) (Q.time.cut q.succ) →
            PolynomialModule.eval t (A q) = max (1 - t / b) 0 • x) ∧
          (∀ q, ∀ᵐ t ∂volume.restrict (Q.time.slab q),
            (show Lp (SpatialH10Dual n₂ Ω) 2 μT from X.val.2.val.2) t =
              J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (A q)))) := by
  classical
  intro b J
  let w : C(Icc (0 : ℝ) T.val, V₂) :=
    ⟨fun t => max (1 - t.val / b) 0 • x, by fun_prop⟩
  have hbase := P.firstSlabRamp_active_internal P k .refl p x hx
  let A₀ := hbase.choose
  have hw₀ : ∀ q t, t ∈ Icc (P.time.cut q.castSucc) (P.time.cut q.succ) →
      ∀ ht : t ∈ Icc 0 T.val, w ⟨t, ht⟩ = PolynomialModule.eval t (A₀ q) := by
    intro q t ht htime
    exact (hbase.choose_spec.2.2.2 q t ht).symm
  have base := planeNVBSpatialTransfer_ambientCoordinates_internal P.time w A₀ hw₀
  let X := base.choose
  have hX := base.choose_spec.1
  refine ⟨X, ?_, ?_, ?_⟩
  · filter_upwards [hX, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htime
    have hcc : t ∈ Icc 0 T.val := ⟨htime.1.le, htime.2.le⟩
    change (show Lp V₂ 2 μT from X.val.1) t = w ⟨t, hcc⟩
    simpa only [projIcc_of_mem _ hcc] using ht
  · have ht := trace_of_continuous_value X w hX
    simpa only [w, ContinuousMap.coe_mk, zero_div, sub_zero,
      max_eq_left (show (0 : ℝ) ≤ 1 by norm_num), one_smul] using ht
  · intro Q reach
    have hpieces := P.firstSlabRamp_active_internal Q k reach p x hx
    let A := hpieces.choose
    have hw : ∀ q t, t ∈ Icc (Q.time.cut q.castSucc) (Q.time.cut q.succ) →
        ∀ ht : t ∈ Icc 0 T.val, w ⟨t, ht⟩ = PolynomialModule.eval t (A q) := by
      intro q t ht htime
      exact (hpieces.choose_spec.2.2.2 q t ht).symm
    have other := planeNVBSpatialTransfer_ambientCoordinates_internal Q.time w A hw
    let Y := other.choose
    have hY := other.choose_spec.1
    have hXY : X = Y := ambient_eq_of_value X Y (Lp.ext (hX.trans hY.symm))
    refine ⟨A, hpieces.choose_spec.1, hpieces.choose_spec.2.1,
      hpieces.choose_spec.2.2.1, hpieces.choose_spec.2.2.2, ?_⟩
    rw [hXY]
    exact other.choose_spec.2.1

end SpaceTimeOptimality.Optimality
