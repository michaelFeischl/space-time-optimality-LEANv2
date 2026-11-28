module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedRadauInfSupInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointGlobalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayTemporalProjectionPairingInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualRieszInner

/-! The projected right-hand side of the planar alternate Galerkin equations
for an arbitrary square-integrable spatial dual load. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
variable {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "V" => SpatialH10 n₂ Ω
local notation "D" => SpatialH10Dual n₂ Ω
local notation "μ" => volume.restrict (Ioo (0:ℝ) T.val)

/-- Dual pairing with the piecewise degree-`k` orthogonal projection of the
original load. On each physical slab the spatial Riesz inverse converts dual
evaluation into the energy inner product. -/
noncomputable def TimePartition.projectedDualLoadPair (I : TimePartition T) (k : ℕ)
    (f : Lp D 2 μ) (v : Lp V 2 μ) : ℝ := by
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  let R : D →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ∑ i, inner ℝ (R.compLp (heatHilbertSlabPolynomialProjection_internal k _ _
    (I.cut_strictMono i.castSucc_lt_succ) (I.overlayOpenRestrictInternal i f))) (I.overlayOpenRestrictInternal i v)

/-- The two independent product-test equations of DWP3, with the discrete
initial spatial moments and every alternate time-space test. -/
def PlaneNVBSpaceTimeMeshV2.IsDualLoadGalerkinSolution
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (x : V) (f : Lp D 2 μ) (S : Q.trialStageInternal p k) : Prop :=
  let U := heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k S).2
  (∀ s : planeNVBConformingFESubmoduleInternal p (Q.spatial ⟨0,Q.time.slabCount_pos⟩),
    inner ℝ U.snd s.val.value.val = inner ℝ x.value.val s.val.value.val) ∧
  ∀ v : Q.radauAdjointTestSpaceInternal p k,
    heatAmbientGraphBilinearInternal n₂ Ω T U v.val = Q.time.projectedDualLoadPair k.val f v.val

/-- Moving the real projection on an arbitrary dual load to the alternate
test gives the original load paired with its unbroken polynomial adjoint. -/
theorem PlaneNVBSpaceTimeMeshV2.projectedDualLoadPair_eq_polynomialAdjoint
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (f : Lp D 2 μ) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∀ z : Q.radauOrdinaryTestSpaceInternal p k,
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
    let alt := Q.radauOrdinaryAlternateEquivInternal p k z
    ∀ v : Lp V 2 μ, (∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)]
      ⇑(Q.time.radauPolynomialAdjointInternal i j (ψ i).val)) →
      Q.time.projectedDualLoadPair k.val f alt.val = heatTimeDualPairingInternal n₂ Ω T f v := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  intro k z ψ alt v hv
  let I := Q.time
  let R : D →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F i := I.overlayOpenRestrictInternal i f
  let W i := (I.radauAdjointLocal_open_memLp_internal i j (ψ i).val).toLp _
  have loc (i) : I.overlayOpenRestrictInternal i alt.val = W i := by
    apply Lp.ext
    have ha : ⇑alt.val =ᵐ[volume.restrict (I.slab i)] I.radauAdjointLocalInternal i j (ψ i).val :=
      I.radauAdjointFamilyImage_ae_internal j _ _ ψ i
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i] at ha
    exact (((Lp.memLp alt.val).mono_measure (heatTimeSlabMeasure_le_global_internal T I i)).coeFn_toLp).trans
      (ha.trans (I.radauAdjointLocal_open_memLp_internal i j (ψ i).val).coeFn_toLp.symm)
  let G i := I.radauPolynomialAdjointInternal i j (ψ i).val
  have localPair (i) : inner ℝ (R.compLp (heatHilbertSlabPolynomialProjection_internal (j+2) _ _
      (I.cut_strictMono i.castSucc_lt_succ) (F i))) (I.overlayOpenRestrictInternal i alt.val) =
      inner ℝ (R.compLp (F i)) (G i) := by
    have commute := heatHilbertSlabPolynomialProjection_compLp_internal R (j+2) _ _
      (I.cut_strictMono i.castSucc_lt_succ) (F i)
    let M := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=V) (j+2) _ _ (I.cut_strictMono i.castSucc_lt_succ)
    exact (congrArg₂ (inner ℝ) commute.symm (loc i)).trans
      (M.inner_starProjection_left_eq_right (R.compLp (F i)) (W i))
  have hF i : ⇑(F i) =ᵐ[volume.restrict (I.slab i)] ⇑f := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact ((Lp.memLp f).mono_measure (heatTimeSlabMeasure_le_global_internal T I i)).coeFn_toLp
  have pair i : inner ℝ (R.compLp (F i)) (G i) =
      ∫ t in I.cut i.castSucc..I.cut i.succ, (show V →L[ℝ] ℝ from F i t) (G i t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le (I.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [R.coeFn_compLp (F i)] with t ht
    rw [ht]
    exact InnerProductSpace.toDual_symm_apply
  exact (Finset.sum_congr rfl (fun i _ => (localPair i).trans (pair i))).trans
    (I.sum_slab_dual_of_ae_internal n₂ Ω f v _ _ (fun i => (hF i).symm) hv)

end SpaceTimeOptimality.Optimality
