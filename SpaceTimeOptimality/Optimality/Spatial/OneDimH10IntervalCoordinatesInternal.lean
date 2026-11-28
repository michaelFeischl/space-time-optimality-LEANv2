module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellCoordinateIntegralInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SmoothDensity
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearApply
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Physical interval coordinates of the value and gradient of any member
of H¹₀. The measure is the Lebesgue measure of the actual open interval. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "X₁" => EuclideanSpace ℝ (Fin 1)

variable (D : SpatialInterval)

/-- Parametrizing the one-dimensional domain by its single coordinate
preserves the full restricted Lebesgue measure. -/
theorem SpatialInterval.coordinate_measurePreserving_internal :
    MeasurePreserving (fun t : ℝ => (EuclideanSpace.single 0 t : X₁))
      (volume.restrict (Ioo D.left D.right)) (volume.restrict (D.openDomain : Set X₁)) := by
  let e : ℝ ≃ᵐ X₁ := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 ((Fin 1) → ℝ))
  have he (t : ℝ) : e t=EuclideanSpace.single 0 t := by ext j; fin_cases j; rfl
  have h : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (ι:=Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hp : e ⁻¹' (D.openDomain : Set X₁)=Ioo D.left D.right := by
    ext t
    change D.left < e t 0 ∧ e t 0 < D.right ↔ _
    rw [he]
    rfl
  have hr := h.restrict_preimage_emb e.measurableEmbedding (D.openDomain : Set X₁)
  rw [hp] at hr
  simpa only [funext he] using hr

/-- Linear isometric transport of all L² values into scalar interval
coordinates. This also transports vector-valued L² gradients. -/
noncomputable def SpatialInterval.coordinatePullbackInternal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 (volume.restrict (D.openDomain : Set X₁)) →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ioo D.left D.right)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun t => EuclideanSpace.single 0 t) D.coordinate_measurePreserving_internal

theorem SpatialInterval.coordinatePullback_ae_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Lp E 2 (volume.restrict (D.openDomain : Set X₁))) :
    D.coordinatePullbackInternal u =ᵐ[volume.restrict (Ioo D.left D.right)]
      fun t => u (EuclideanSpace.single 0 t) :=
  Lp.coeFn_compMeasurePreserving u D.coordinate_measurePreserving_internal

end SpaceTimeOptimality.Optimality
