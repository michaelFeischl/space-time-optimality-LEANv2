module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimTemporalSearchDataInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal

/-! The three practical temporal prices of a catalog: local projection error and
initial/adjacent V-norm endpoint mismatches, all from the same fine trial. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {tEnd : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  {P F : TimePartition tEnd} {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
  (hC : TimePartition.IsTimeForestCatalog k P F C)
  (u : Lp (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (hload : HeatModelLoadHasInitialH1 ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd P f)

/-- Coefficients of the actual degree-k projected trial and the genuine local
L_F(I) for nodes of the catalog. Off-catalog arguments are unused in a tiling. -/
noncomputable def oneDimPracticalTimeNodeInternal (I : ℝ × ℝ) :
    (Fin (k.val+1) → SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) × NNReal := by
  classical
  by_cases hI : I ∈ C
  · have h := hC.node_endpoint_bounds_internal I.1 I.2 hI
    let i := h.2.2.2.choose
    exact (oneDimTemporalSearchData_exists_internal P k u f hload h.2.1 i
      h.2.2.2.choose_spec.1 h.2.2.2.choose_spec.2).choose
  · exact 0

/-- The chosen moments satisfy all degree-k orthogonality tests. The returned
local score is the exact projected gradient error plus the data term, for any
initial parent and any representative of the load derivative. -/
theorem oneDimPracticalTimeNodeInternal_spec (I : ℝ × ℝ) (hI : I ∈ C)
    (i : Fin P.slabCount) (ha : P.cut i.castSucc ≤ I.1) (hb : I.2 ≤ P.cut i.succ) :
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let hab := hC.node_left_lt_right_internal I hI
    let hμ := (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)).trans (heatTimeSlabMeasure_le_global_internal tEnd P i)
    let uI := ((Lp.memLp u).mono_measure hμ).toLp u
    let G := (oneDimGradientCLM_internal domain).compLp uI
    let r := oneDimPracticalTimeNodeInternal hC u f hload I
    (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val I.1 I.2 r.1) (heatHilbertSlabPolynomialEvalLp_internal k.val I.1 I.2 d) = 0) ∧
      ∀ g, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (f t)) I.1 I.2 g →
        (r.2 : ℝ) = ‖G - heatHilbertSlabPolynomialProjection_internal (k.val-1) I.1 I.2 hab G‖^2 +
          heatSlabDataOscillationInternal (k.val-2) I.1 I.2 hab g := by
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro hab hμ uI G r
  have h := hC.node_endpoint_bounds_internal I.1 I.2 hI
  have he : r = (oneDimTemporalSearchData_exists_internal P k u f hload h.2.1 h.2.2.2.choose h.2.2.2.choose_spec.1 h.2.2.2.choose_spec.2).choose := dif_pos hI
  exact he ▸ (oneDimTemporalSearchData_exists_internal P k u f hload h.2.1 h.2.2.2.choose h.2.2.2.choose_spec.1 h.2.2.2.choose_spec.2).choose_spec.1

/-- The initial endpoint price uses the resolved V-valued datum and b_I(0). -/
noncomputable def oneDimPracticalInitialPriceInternal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (I : ℝ × ℝ) : NNReal :=
  let b := heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hload I).1
  Real.toNNReal (I.2 - I.1) * (‖u₀ - PolynomialModule.eval 0 b‖₊)^2

/-- The price of adjacent nodes uses both projected endpoint values at their
shared boundary and the smaller of the two physical lengths. -/
noncomputable def oneDimPracticalInterfacePriceInternal (I J : ℝ × ℝ) : NNReal :=
  let b := fun x => heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hload x).1
  min (Real.toNNReal (I.2-I.1)) (Real.toNNReal (J.2-J.1)) * (‖PolynomialModule.eval I.2 (b I) - PolynomialModule.eval I.2 (b J)‖₊)^2

/-- On the first retained interval the practical initial mismatch is the
source's squared V distance multiplied by that interval's length. -/
theorem oneDimPracticalInitialPriceInternal_eq
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (b : ℝ) (hI : ((0:ℝ),b) ∈ C) :
    (oneDimPracticalInitialPriceInternal hC u f hload u₀ (0,b) : ℝ) =
      b * ‖u₀ - PolynomialModule.eval 0 (heatTemporalPolynomial_ofCoeffs k.val
        (oneDimPracticalTimeNodeInternal hC u f hload (0,b)).1)‖^2 := by
  have hb : (0:ℝ) ≤ b := (hC.node_left_lt_right_internal (0,b) hI).le
  simp only [oneDimPracticalInitialPriceInternal,sub_zero,NNReal.coe_mul,NNReal.coe_pow,
    Real.coe_toNNReal _ hb,coe_nnnorm]

/-- On adjacent catalog intervals both degree-k polynomials are evaluated at
the same shared endpoint. -/
theorem oneDimPracticalInterfacePriceInternal_eq (a b c : ℝ) (hI : (a,b) ∈ C) (hJ : (b,c) ∈ C) :
    let bI := heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hload (a,b)).1
    let bJ := heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hload (b,c)).1
    (oneDimPracticalInterfacePriceInternal hC u f hload (a,b) (b,c) : ℝ) =
      min (b-a) (c-b) * ‖PolynomialModule.eval b bI - PolynomialModule.eval b bJ‖^2 := by
  have h₁ : 0 ≤ b-a := sub_nonneg.mpr (hC.node_left_lt_right_internal (a,b) hI).le
  have h₂ : 0 ≤ c-b := sub_nonneg.mpr (hC.node_left_lt_right_internal (b,c) hJ).le
  simp only [oneDimPracticalInterfacePriceInternal,NNReal.coe_mul,NNReal.coe_min,NNReal.coe_pow,
    Real.coe_toNNReal _ h₁,Real.coe_toNNReal _ h₂,coe_nnnorm]

end SpaceTimeOptimality.Optimality
