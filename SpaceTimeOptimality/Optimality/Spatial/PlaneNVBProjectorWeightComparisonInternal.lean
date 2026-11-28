module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal

/-! Comparison of the companion diameter weight and main-model area weight
on the same physical planar NVB forest. -/

@[expose] public section

open Set TopologicalSpace MeasureTheory Metric

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

private theorem invDiameterSq_le_invArea_le_internal
    (A d σ : ℝ) (hA : 0 < A) (hd : 0 < d)
    (hshape : A ≤ d^2/2 ∧ d^2 ≤ σ*A) :
    d⁻¹^2 ≤ A⁻¹ ∧ A⁻¹ ≤ σ*d⁻¹^2 := by
  have hA_le : A ≤ d^2 := by nlinarith [hshape.1]
  have hd2 : 0 < d^2 := pow_pos hd _
  constructor
  · rw [inv_pow]
    exact inv_anti₀ hA hA_le
  · rw [inv_pow]
    have h := (div_le_div_iff₀ hA hd2).2 (show (1 : ℝ)*d^2 ≤ σ*A by simpa using hshape.2)
    simpa [div_eq_mul_inv] using h

/-- One shape constant, chosen from the fixed initial triangulation before
the descendant mesh and H datum, compares the two literal physical norms. -/
theorem PlaneNVBInitialV2.exists_fullMassWeightComparison_internal :
    ∃ σ : ℝ, 1 ≤ σ ∧
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (h : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
        M.fullInvDiameterMassNormInternal h ≤ M.fullInvAreaMassNormInternal h ∧
        M.fullInvAreaMassNormInternal h ≤
          Real.sqrt σ * M.fullInvDiameterMassNormInternal h := by
  obtain ⟨σ,hσ,hshape⟩ := a.exists_uniform_diam_area_internal
  refine ⟨σ,hσ,?_⟩
  intro M h
  let D := ∑ l : Fin M.val.leafNodes.length,
    let node := M.val.leafNodes.get l
    (diam (a.nodeTriangle node).triangle.closedInterior)⁻¹^2 *
      ‖M.cellL2RestrictionInternal node (List.get_mem _ l) h‖^2
  let A := ∑ l : Fin M.val.leafNodes.length,
    let node := M.val.leafNodes.get l
    (volume.real (a.nodeTriangle node).triangle.closedInterior)⁻¹ *
      ‖M.cellL2RestrictionInternal node (List.get_mem _ l) h‖^2
  have hD : 0 ≤ D := Finset.sum_nonneg (fun l _ => mul_nonneg
    (sq_nonneg _) (sq_nonneg _))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun l _ => mul_nonneg
    (inv_nonneg.mpr (a.nodeTriangle (M.val.leafNodes.get l)).area_pos_internal.le)
    (sq_nonneg _))
  have hcmp : D ≤ A ∧ A ≤ σ*D := by
    constructor
    · apply Finset.sum_le_sum
      intro l _
      let node := M.val.leafNodes.get l
      have hp := (a.nodeTriangle node).area_pos_internal
      have hd := M.cellDiameter_pos_internal l
      have hs := hshape node
      exact mul_le_mul_of_nonneg_right
        (invDiameterSq_le_invArea_le_internal _ _ σ hp hd hs).1 (sq_nonneg _)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      let node := M.val.leafNodes.get l
      have hp := (a.nodeTriangle node).area_pos_internal
      have hd := M.cellDiameter_pos_internal l
      have hs := hshape node
      calc
        _ ≤ (σ * (diam (a.nodeTriangle node).triangle.closedInterior)⁻¹^2) *
            ‖M.cellL2RestrictionInternal node (List.get_mem _ l) h‖^2 :=
          mul_le_mul_of_nonneg_right
            (invDiameterSq_le_invArea_le_internal _ _ σ hp hd hs).2 (sq_nonneg _)
        _ = _ := by ring
  change Real.sqrt D ≤ Real.sqrt A ∧ Real.sqrt A ≤ Real.sqrt σ * Real.sqrt D
  refine ⟨Real.sqrt_le_sqrt hcmp.1,?_⟩
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ
  rw [← Real.sqrt_mul hσ0]
  exact Real.sqrt_le_sqrt hcmp.2

/-- The explicit coefficient enlargement used when moving between the
companion's diameter weight and the model's area weight. -/
noncomputable def planeNVBProjectorShapeScaledCoefficientInternal
    (σ : {s : ℝ // 1 ≤ s}) (C : {c : ℝ // 0 < c}) : {c : ℝ // 0 < c} :=
  ⟨Real.sqrt σ.val*C.val,
    mul_pos (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one σ.property)) C.property⟩

/-- For this fixed physical initial forest, a single shape coefficient
transports either at-site H+V projector estimate to the other literal
weight. No projector stability assertion is made here. -/
theorem PlaneNVBInitialV2.exists_fullMassProjectorStabilityTransport_internal :
    ∃ σ : {s : ℝ // 1 ≤ s},
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
        (C : {c : ℝ // 0<c}),
        (M.FullMassProjectorAreaStabilityAtInternal p C →
          M.FullMassProjectorStabilityAtInternal p
            (planeNVBProjectorShapeScaledCoefficientInternal σ C)) ∧
        (M.FullMassProjectorStabilityAtInternal p C →
          M.FullMassProjectorAreaStabilityAtInternal p
            (planeNVBProjectorShapeScaledCoefficientInternal σ C)) := by
  obtain ⟨σ,hσ,hcmp⟩ := a.exists_fullMassWeightComparison_internal
  refine ⟨⟨σ,hσ⟩,?_⟩
  intro M p C
  have hsqrt : 1 ≤ Real.sqrt σ := by simpa using Real.sqrt_le_sqrt hσ
  have hC : C.val ≤ Real.sqrt σ*C.val := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) C.property.le]
  constructor
  · intro harea
    rcases harea with ⟨hm,hv⟩
    constructor
    · intro h
      calc
        M.fullInvDiameterMassNormInternal
            (M.fullMassProjectorInternal p h).val.value.val ≤
            M.fullInvAreaMassNormInternal
              (M.fullMassProjectorInternal p h).val.value.val := (hcmp M _).1
        _ ≤ C.val*M.fullInvAreaMassNormInternal h := hm h
        _ ≤ C.val*(Real.sqrt σ*M.fullInvDiameterMassNormInternal h) :=
          mul_le_mul_of_nonneg_left (hcmp M h).2 C.property.le
        _ = (planeNVBProjectorShapeScaledCoefficientInternal (⟨σ,hσ⟩) C).val *
            M.fullInvDiameterMassNormInternal h := by
          simp only [planeNVBProjectorShapeScaledCoefficientInternal]; ring
    · intro u
      calc
        ‖M.fullMassProjectorInternal p u.value.val‖ ≤ C.val*‖u‖ := hv u
        _ ≤ (planeNVBProjectorShapeScaledCoefficientInternal (⟨σ,hσ⟩) C).val*‖u‖ := by
          exact mul_le_mul_of_nonneg_right (by simpa [planeNVBProjectorShapeScaledCoefficientInternal] using hC) (norm_nonneg _)
  · intro hdiam
    rcases hdiam with ⟨hm,hv⟩
    constructor
    · intro h
      calc
        M.fullInvAreaMassNormInternal
            (M.fullMassProjectorInternal p h).val.value.val ≤
            Real.sqrt σ*M.fullInvDiameterMassNormInternal
              (M.fullMassProjectorInternal p h).val.value.val := (hcmp M _).2
        _ ≤ Real.sqrt σ*(C.val*M.fullInvDiameterMassNormInternal h) :=
          mul_le_mul_of_nonneg_left (hm h) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt σ*(C.val*M.fullInvAreaMassNormInternal h) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left (hcmp M h).1 C.property.le
        _ = (planeNVBProjectorShapeScaledCoefficientInternal (⟨σ,hσ⟩) C).val *
            M.fullInvAreaMassNormInternal h := by
          simp only [planeNVBProjectorShapeScaledCoefficientInternal]; ring
    · intro u
      calc
        ‖M.fullMassProjectorInternal p u.value.val‖ ≤ C.val*‖u‖ := hv u
        _ ≤ (planeNVBProjectorShapeScaledCoefficientInternal (⟨σ,hσ⟩) C).val*‖u‖ := by
          exact mul_le_mul_of_nonneg_right (by simpa [planeNVBProjectorShapeScaledCoefficientInternal] using hC) (norm_nonneg _)

/-- The main-model area-weighted stability sites on the actual active and
outgoing reduced meshes of every physical time slab. This is a Prop only. -/
def PlaneNVBSpaceTimeMeshV2.UsesMassProjectorAreaStabilityInternal
    {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (C : {c : ℝ // 0<c}) : Prop :=
  ∀ i : Fin Q.time.slabCount,
    (Q.spatial i).FullMassProjectorAreaStabilityAtInternal p C ∧
    (planeNVBReducedSpatialInternal Q.time Q.spatial i).FullMassProjectorAreaStabilityAtInternal p C

/-- The same forest-level shape factor transports all actual active and
reduced use sites, with the constant chosen before time horizon and mesh. -/
theorem PlaneNVBInitialV2.exists_usedMassProjectorStabilityTransport_internal :
    ∃ σ : {s : ℝ // 1 ≤ s},
      ∀ {T : {t : ℝ // 0<t}}
        (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (p : {q : ℕ // 1≤q}) (C : {c : ℝ // 0<c}),
        (PlaneNVBSpaceTimeMeshV2.UsesMassProjectorAreaStabilityInternal a Q p C →
          Q.UsesMassProjectorStabilityInternal p
            (planeNVBProjectorShapeScaledCoefficientInternal σ C)) ∧
        (Q.UsesMassProjectorStabilityInternal p C →
          PlaneNVBSpaceTimeMeshV2.UsesMassProjectorAreaStabilityInternal a Q p
            (planeNVBProjectorShapeScaledCoefficientInternal σ C)) := by
  obtain ⟨σ,htransport⟩ := a.exists_fullMassProjectorStabilityTransport_internal
  refine ⟨σ,?_⟩
  intro T Q p C
  constructor
  · intro h i
    exact ⟨(htransport (Q.spatial i) p C).1 (h i).1,
      (htransport (planeNVBReducedSpatialInternal Q.time Q.spatial i) p C).1 (h i).2⟩
  · intro h i
    exact ⟨(htransport (Q.spatial i) p C).2 (h i).1,
      (htransport (planeNVBReducedSpatialInternal Q.time Q.spatial i) p C).2 (h i).2⟩

end SpaceTimeOptimality.Optimality
