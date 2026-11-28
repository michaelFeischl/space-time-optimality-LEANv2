module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalTimePricesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAmbientXInternal

/-! Practical time scores of the selected physical planar projected Radau
solution, on the actual fine time catalog. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
  {P F : TimePartition T} {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
  (hC : TimePartition.IsTimeForestCatalog k P F C)
  (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
  (p : {q : ℕ // 1 ≤ q})
  (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
  (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, F.slabCount_pos⟩))
  (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
    (volume.restrict (Ioo 0 T.val)))
  (hload : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P f)

/-- The same selected global planar solution supplies every physical catalog
node, with no new choice of a field at each node. -/
noncomputable def planeNVBPracticalTimeNodeInternal (I : ℝ × ℝ) :
    (Fin (k.val+1) → SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) × NNReal :=
  heatPracticalTimeNodeInternal hC
    (planeNVBSelectedAmbientXInternal F M (k.val-2) p x hx f).val.1 f hload I

/-- The selected planar field supplies the source's actual degree-k moments
and local `L_F(I)` on every fine-catalog node. -/
theorem planeNVBPracticalTimeNodeInternal_spec (I : ℝ × ℝ) (hI : I ∈ C)
    (i : Fin P.slabCount) (ha : P.cut i.castSucc ≤ I.1) (hb : I.2 ≤ P.cut i.succ) :
    let uF : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) :=
      (planeNVBSelectedAmbientXInternal F M (k.val-2) p x hx f).val.1
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) :=
      spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) := by
      unfold SpatialH10Dual; infer_instance
    let hab := hC.node_left_lt_right_internal I hI
    let hμ : volume.restrict (Ioo I.1 I.2) ≤ volume.restrict (Ioo 0 T.val) :=
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)).trans
        (heatTimeSlabMeasure_le_global_internal T P i)
    let uI := ((Lp.memLp uF).mono_measure hμ).toLp uF
    let G := (heatSpatialGradientCLM_internal ⟨2, Nat.zero_lt_succ 1⟩ Ω).compLp uI
    let r := planeNVBPracticalTimeNodeInternal hC M p x hx f hload I
    (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val I.1 I.2 r.1)
        (heatHilbertSlabPolynomialEvalLp_internal k.val I.1 I.2 d) = 0) ∧
      ∀ g, HasSlabLoadDerivativeInternal
        (fun t => spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω (f t))
        I.1 I.2 g →
        (r.2 : ℝ) = ‖G - heatHilbertSlabPolynomialProjection_internal
          (k.val-1) I.1 I.2 hab G‖^2 +
          heatSlabDataOscillationInternal (k.val-2) I.1 I.2 hab g := by
  simpa only [planeNVBPracticalTimeNodeInternal] using
    (heatPracticalTimeNodeInternal_spec hC
      (planeNVBSelectedAmbientXInternal F M (k.val-2) p x hx f).val.1 f hload I hI i ha hb)

noncomputable def planeNVBPracticalInitialPriceInternal
    (u₀ : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) (I : ℝ × ℝ) : NNReal :=
  heatPracticalInitialPriceInternal hC
    (planeNVBSelectedAmbientXInternal F M (k.val-2) p x hx f).val.1 f hload u₀ I

noncomputable def planeNVBPracticalInterfacePriceInternal (I J : ℝ × ℝ) : NNReal :=
  heatPracticalInterfacePriceInternal hC
    (planeNVBSelectedAmbientXInternal F M (k.val-2) p x hx f).val.1 f hload I J

end SpaceTimeOptimality.Optimality
