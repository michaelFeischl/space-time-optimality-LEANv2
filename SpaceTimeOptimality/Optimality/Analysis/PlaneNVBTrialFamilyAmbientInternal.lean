module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.TimePartitionContinuousGluingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceCharacterizationInternal

/-! Actual planar time-slab polynomial families with matching cuts determine
one continuous representative and one genuine ambient heat field. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- Matching physical endpoint values glue all actual-slab polynomial pieces
to a unique continuous V-valued representative. -/
theorem TimePartition.planeNVBPolynomialFamily_continuous_existsUnique_internal
    (I : TimePartition T) (P : Fin I.slabCount → PolynomialModule ℝ V₂)
    (hmatch : ∀ i l : Fin I.slabCount, i.succ = l.castSucc →
      PolynomialModule.eval (I.cut i.succ) (P i) =
        PolynomialModule.eval (I.cut l.castSucc) (P l)) :
    ∃! w : C(Icc (0 : ℝ) T.val, V₂),
      ∀ i t, t ∈ Icc (I.cut i.castSucc) (I.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val, w ⟨t, ht⟩ = PolynomialModule.eval t (P i) := by
  let F (i : Fin I.slabCount) : C(Icc (I.cut i.castSucc) (I.cut i.succ), V₂) :=
    ⟨fun t => PolynomialModule.eval t.val (P i),
      (heatTemporalPolynomial_eval_continuous_internal (P i)).comp continuous_subtype_val⟩
  apply I.existsUnique_continuousMap_of_closedSlab_agree F
  intro i l hil _ _
  exact hmatch i l hil

/-- The same matching family determines one actual FTC ambient field. Its
value is the glued polynomial and its weak time derivative is the polynomial
derivative on every physical half-open slab. -/
theorem TimePartition.planeNVBPolynomialFamily_ambient_existsUnique_internal
    (I : TimePartition T) (P : Fin I.slabCount → PolynomialModule ℝ V₂)
    (hmatch : ∀ i l : Fin I.slabCount, i.succ = l.castSucc →
      PolynomialModule.eval (I.cut i.succ) (P i) =
        PolynomialModule.eval (I.cut l.castSucc) (P l)) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    ∃! z : C(Icc (0 : ℝ) T.val, V₂) × HeatAmbientXFTCIntersection n₂ Ω T,
      (∀ i t, t ∈ Icc (I.cut i.castSucc) (I.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val,
          z.1 ⟨t, ht⟩ = PolynomialModule.eval t (P i)) ∧
      ((show Lp V₂ 2 μT from z.2.val.1) =ᵐ[μT]
        fun t => z.1 (projIcc 0 T.val T.property.le t)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (I.slab i),
        (show Lp (SpatialH10Dual n₂ Ω) 2 μT from z.2.val.2.val.2) t =
          J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) := by
  intro J
  obtain ⟨w, hw, huniq⟩ := I.planeNVBPolynomialFamily_continuous_existsUnique_internal P hmatch
  obtain ⟨X, hvalue, hderiv, _⟩ := planeNVBSpatialTransfer_ambientCoordinates_internal I w P hw
  refine ⟨(w, X), ⟨hw, hvalue, hderiv⟩, ?_⟩
  rintro ⟨v, Y⟩ ⟨hv, hYvalue, _⟩
  have he : v = w := huniq v hv
  subst v
  have hval : X.val.1 = Y.val.1 := Lp.ext (hvalue.trans hYvalue.symm)
  have hX : X = Y := by
    apply Subtype.ext
    apply Prod.ext hval
    exact heatAmbientXFTCIntersection_pair_unique_internal n₂ Ω T X.val.1
      X.val.2 Y.val.2 X.property
      (Y.property.trans (congrArg (heatTimePivotLpInternal n₂ Ω T) hval.symm))
  exact Prod.ext rfl hX.symm

end SpaceTimeOptimality.Optimality
