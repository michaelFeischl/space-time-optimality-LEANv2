module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBDiscreteQuasiInterpolation
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBDualLoadQuasiBest
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBEstimatorReliabilityEfficiency
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialStabilityReduction
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialProof

/-! The quasi-interpolant, augmented stability, quasi-best approximation and
a posteriori estimates cited from the Radau companion paper for the planar NVB family. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Theorem 3.5. The positive inf-sup constant precedes every admissible
mesh and time horizon with the given grading, CFL and projector bounds. -/
theorem planeNVB_augmented_infSup
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (Cs : {c : ℝ // 0 < c}) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) :
    PlaneNVBCitedUniformAugmentedInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cs Cg Cr :=
  planeNVB_uniform_augmented_of_spatialApproximation a p j Cs Cg Cr (planeNVB_localScottZhangFamily a p)

section
variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₂ Ω
local notation "D" => SpatialH10Dual n₂ Ω

/-- Theorem 3.8. For every square-integrable dual load the graph error is
bounded by a mesh-independent constant times the best same-trace error. -/
theorem planeNVB_quasiBest
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cs →
      ∀ (x : V) (_ : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp D 2 (volume.restrict (Ioo 0 T.val))) (u : HeatAmbientXFTCIntersection n₂ Ω T)
        (S : Q.trialStageInternal p k),
      let U := heatAmbientGraphPointInternal n₂ Ω T u
      let point (v : Q.trialStageInternal p k) :=
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
      (U.snd=x.value.val ∧ ∀ v, heatAmbientGraphBilinearInternal n₂ Ω T U v = heatTimeDualPairingInternal n₂ Ω T f v) →
      Q.IsDualLoadGalerkinSolution p k x f S →
      ‖U-point S‖ ≤ C*sInf {e : ℝ | ∃ w : Q.trialStageInternal p k,
        (point w).snd=x.value.val ∧ e=‖U-point w‖} :=
  planeNVB_dualLoad_quasiBest a p j Cs Cg Cr (planeNVB_localScottZhangFamily a p)

end

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- Theorem 4.2. Reliability for the actual measured estimator and efficiency
with both data oscillations, for the original forcing and resolved initial data. -/
theorem planeNVB_reliability_efficiency
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (j : ℕ) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ {T : {t : ℝ // 0<t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      letI := spatialH10DualRieszInnerInternal n₂ Ω
      letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
      let hf := hf₀.of_refinement_internal hI
      let g i := (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
        (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose
      let E := ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖
      let η := Real.sqrt (∑ i : Fin Q.time.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i)).val) +
        Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val)
      let oscT := Real.sqrt (∑ i,heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i))
      let oscX := Real.sqrt (∑ i,∑ n,Q.spatialPrismDataOscillationSq p j f i n)
      E ≤ R*η ∧ η ≤ C*Q.outgoingDiameterRatio*(E+oscT+oscX) :=
  planeNVB_reliability_efficiency_of_spatialApproximation a p j (planeNVB_localScottZhangFamily a p)

/-- Theorem 4.2 with both constants chosen before the domain and forest. -/
theorem planeNVB_shape_uniform_reliability_efficiency
    (p : {q : ℕ // 1≤q}) (j : ℕ) (σ : {s : ℝ // 1 ≤ s}) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ.val → ∀ {T : {t : ℝ // 0<t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      letI := spatialH10DualRieszInnerInternal n₂ Ω
      letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
      let hf := hf₀.of_refinement_internal hI
      let g i := (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
        (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose
      let E := ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖
      let η := Real.sqrt (∑ i : Fin Q.time.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i)).val) +
        Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val)
      let oscT := Real.sqrt (∑ i,heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i))
      let oscX := Real.sqrt (∑ i,∑ n,Q.spatialPrismDataOscillationSq p j f i n)
      E ≤ R*η ∧ η ≤ C*Q.outgoingDiameterRatio*(E+oscT+oscX) := by
  obtain ⟨R,hR,rel⟩ := planeNVB_shape_uniform_estimator_reliability p j σ.val σ.property
  obtain ⟨C,hC,eff⟩ := planeNVB_shape_uniform_estimator_efficiency p σ.val (zero_lt_one.trans_le σ.property)
  refine ⟨R,C,hR,hC,?_⟩
  intro Ω r a bounded shape T Q I₀ hI x hx f hf
  exact ⟨rel a shape Q I₀ hI x hx f hf,eff a shape Q I₀ j hI x hx f hf⟩

end SpaceTimeOptimality.Optimality
