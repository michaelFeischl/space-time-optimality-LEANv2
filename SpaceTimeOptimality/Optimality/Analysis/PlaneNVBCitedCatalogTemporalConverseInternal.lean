module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCatalogContinuousPolynomialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBContinuousPolynomialFineGraphInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogPolynomialIndicatorInternal

/-! A continuous physical time polynomial on a catalog path and its broken
graph distance to the actual selected fine field. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem combine_temporal_converse
    (c a b G e s p X Y : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hG : 1 ≤ G) (he : 0 ≤ e) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hx : X ≤ 200*G*(a*(b*e+s)+p))
    (hy : Y ≤ c*(X+s)) :
    X+Y ≤ (200*(1+c)*max 1 a*max 1 b+c)*G*(e+(s+p)) := by
  let M := max 1 a * max 1 b
  have hma : 1 ≤ max 1 a := le_max_left _ _
  have hmb : 1 ≤ max 1 b := le_max_left _ _
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hma hmb
  have hb' : b*e+s ≤ max 1 b*(e+s) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
      ((one_mul s).symm.le.trans (mul_le_mul_of_nonneg_right hmb hs))
  have ha' : a*(b*e+s)+p ≤ M*(e+(s+p)) := by
    rw [← add_assoc e s p,mul_add M (e+s) p]
    apply add_le_add _ ((one_mul p).symm.le.trans (mul_le_mul_of_nonneg_right hm hp))
    calc
      _ ≤ a*(max 1 b*(e+s)) := mul_le_mul_of_nonneg_left hb' ha
      _ ≤ max 1 a*(max 1 b*(e+s)) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (zero_le_one.trans hmb) (add_nonneg he hs))
      _ = _ := (mul_assoc _ _ _).symm
  let total := e+(s+p)
  have hx' : X ≤ 200*G*(M*total) :=
    hx.trans (mul_le_mul_of_nonneg_left ha' (mul_nonneg (by norm_num) (zero_le_one.trans hG)))
  have hs' : s ≤ G*total := calc
    s ≤ total := by dsimp [total]; linarith
    _ ≤ G*total := (one_mul total).symm.le.trans
      (mul_le_mul_of_nonneg_right hG (add_nonneg he (add_nonneg hs hp)))
  calc
    X+Y ≤ (1+c)*X+c*s := (add_le_add le_rfl hy).trans_eq (by ring)
    _ ≤ (1+c)*(200*G*(M*total))+c*(G*total) := add_le_add
      (mul_le_mul_of_nonneg_left hx' (by linarith)) (mul_le_mul_of_nonneg_left hs' hc)
    _ = _ := by dsimp only [M,total]; ring

/-- Construct a continuous physical polynomial from the actual catalog
prices, original fine estimator and original data on a forward-graded path. -/
theorem planeNVBCited_catalogTemporalConverse_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k) :
    ∃ L : {c : ℝ // 0 < c}, ∀ (Cstb : {c : ℝ // 0 < c}) {T : {t : ℝ // 0 < t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (F : P.ComparisonMeshInternal k Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r, PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q, PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cstb)
        (_ : R.FullMassProjectorStabilityAtInternal p Cstb)
        (x : SpatialH10 n₂ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
        (A : TimePartition T) (_ : A.IsForwardGraded Cg)
        (hnode : ∀ i : Fin A.slabCount, (A.cut i.castSucc,A.cut i.succ) ∈ C),
      let j := k.val-2
      let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
      let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hx f).choose
      let trial : F.val.trialStageInternal p k' := ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
      let fine := (F.val.trialStageAmbientInternal p k' trial).2
      let v : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.1
      let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC v f hf
        ⟨(A.cut i.castSucc,A.cut i.succ),hnode i⟩
      let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
      let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
      let penalty := A.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2 +
        ∑ i : Fin A.slabCount, if hi : i.val+1 < A.slabCount then
          let next : Fin A.slabCount := ⟨i.val+1,hi⟩
          min (A.slabLength i) (A.slabLength next) * ‖PolynomialModule.eval (A.cut i.succ) (B i) -
            PolynomialModule.eval (A.cut i.succ) (B next)‖^2 else 0
      let η := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hx f hf
      ∃ W : Fin A.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω),
        (∀ i m, k.val < m → (W i).coeff m = 0) ∧
        (∀ i l, i.succ = l.castSucc → PolynomialModule.eval (A.cut i.succ) (W i) =
          PolynomialModule.eval (A.cut l.castSucc) (W l)) ∧
        PolynomialModule.eval 0 (W first) = x ∧
        ∃ (z : HeatAmbientXFTCIntersection n₂ Ω T)
          (cont : C(Icc (0 : ℝ) T.val, SpatialH10 n₂ Ω)) (localSq : Fin A.slabCount → NNReal),
          cont ⟨0,le_rfl,T.property.le⟩ = x ∧
          (∀ i t, t ∈ Icc (A.cut i.castSucc) (A.cut i.succ) → ∀ ht : t ∈ Icc 0 T.val,
            cont ⟨t,ht⟩ = PolynomialModule.eval t (W i)) ∧
          (⇑(show Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from z.val.1)
            =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => cont (projIcc 0 T.val T.property.le t)) ∧
          (∀ i, IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω A j i (W i) f (localSq i)) ∧
          ‖heatAmbientGraphPointInternal n₂ Ω T z - heatAmbientGraphPointInternal n₂ Ω T fine‖^2 +
            (∑ i : Fin A.slabCount, ((localSq i : NNReal) : ℝ)) ≤
              L.val * (1+Cg.val^2) * max 1 (Cstb.val^2) *
                (η^2 + ((∑ i : Fin A.slabCount, ((data i).2 : ℝ)) + penalty)) := by
  obtain ⟨R,hR⟩ := planeNVBCited_catalogContinuousPolynomial_internal p k reliable
  let j := k.val-2
  let rad := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
  let c : ℝ := 1+2*rad^2
  let a₀ : ℝ := 9+8*heatTemporalInverseSquaredConstantInternal k.val
  let b₀ : ℝ := 2*R.val^2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ha : 0 ≤ a₀ := by
    have := heatTemporalInverseSquaredConstantInternal_pos k.val
    dsimp only [a₀]; positivity
  let L := 200*(1+c)*max 1 a₀*max 1 b₀+c
  have hL : 0 < L := by
    have hma : 0 < max 1 a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmb : 0 < max 1 b₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [L]; positivity
  refine ⟨⟨L,hL⟩,?_⟩
  intro Cstb T P Cg Cr F
  obtain ⟨M,hM,go⟩ := hR Cstb P Cg Cr F
  refine ⟨M,hM,?_⟩
  intro hfine hstable x hx f hf C hC A hg hn j' k' poly trial fine v data B first penalty η
  obtain ⟨W,hdeg,hadj,hzero,herr⟩ := go hfine hstable x hx f hf hC A hg hn
  let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
  let dv : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.2.val.2
  let E (i : Fin A.slabCount) := ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
    ‖PolynomialModule.eval t (W i)-v t‖^2
  let D (i : Fin A.slabCount) := ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
    ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))-dv t‖^2
  let price (i : Fin A.slabCount) : ℝ := (data i).2
  let X := ∑ i : Fin A.slabCount, (E i + D i)
  let G := (1+Cg.val^2)*max 1 (Cstb.val^2)
  change X ≤ 200*(1+Cg.val^2)*max 1 (Cstb.val^2)*
    (a₀*(b₀*η^2+∑ i,price i)+penalty) at herr
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (le_max_left _ _)
  have hpen : 0 ≤ penalty := by
    dsimp only [penalty]
    apply add_nonneg (mul_nonneg (A.slabLength_pos _).le (sq_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_nonneg (le_min (A.slabLength_pos _).le (A.slabLength_pos _).le) (sq_nonneg _)
    · exact le_rfl
  choose localSq hηlocal using fun i => heatPracticalCatalogNode_polynomialIndicator_internal
    hC v f hf A i (hn i) (W i) (hdeg i)
  have hlocal i : (localSq i : ℝ) ≤ c*(E i+price i) := (hηlocal i).2
  have hys : (∑ i, (localSq i : ℝ)) ≤ c*(X+∑ i,price i) := by
    calc
      _ ≤ (∑ i, c*(E i+price i)) := Finset.sum_le_sum fun i _ => hlocal i
      _ = c*((∑ i,E i)+∑ i,price i) := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum (fun i _ => le_add_of_nonneg_right
          (show 0 ≤ D i from integral_nonneg fun _ => sq_nonneg _))) le_rfl) hc
  have total := combine_temporal_converse c a₀ b₀ G (η^2) (∑ i,price i) penalty X
    (∑ i,(localSq i : ℝ)) hc ha hG (sq_nonneg _)
    (Finset.sum_nonneg (fun i _ => (data i).2.property)) hpen
    (by simpa only [G,mul_assoc] using herr) hys
  obtain ⟨cont,z,hinit,hpol,hval,_,heq⟩ := planeNVB_continuousPolynomial_fineGraph_internal
    F.val p k x hx f A W hdeg hadj hzero
  refine ⟨W,hdeg,hadj,hzero,z,cont,localSq,hinit,hpol,hval,fun i => (hηlocal i).1,?_⟩
  change ‖heatAmbientGraphPointInternal n₂ Ω T z - heatAmbientGraphPointInternal n₂ Ω T fine‖^2 = X at heq
  rw [heq]
  simpa only [G,L,mul_assoc] using total

end SpaceTimeOptimality.Optimality
