module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedEnergySupremum
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBReducedDerivativeControl
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBReducedMassDualError
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauGradedNormControl
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageGraphEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualRieszInner

/-! The planar inf-sup estimate of the Radau companion paper, Theorem 3.5, from first-order
spatial approximation and the source mass-projector stability on the two meshes. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem norm_sq_on_slab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a<b) (f : Lp E 2 (volume.restrict (Ioc a b))) (g : ℝ → E)
    (he : ⇑f =ᵐ[volume.restrict (Ioc a b)] g) :
    ‖f‖^2 = ∫ t in a..b, ‖g t‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab.le]
  exact integral_congr_ae (he.mono fun t ht => (real_inner_self_eq_norm_sq (f t)).trans (congrArg (fun v => ‖v‖^2) ht))

private theorem sum_split_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x‖^2 ≤ 2*‖x-y‖^2+2*‖y‖^2 := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs,sq_nonneg (‖x-y‖-‖y‖)]

/-- A common first-order approximation coefficient gives a common augmented
inf-sup coefficient for every domain and forest satisfying that approximation. -/
theorem planeNVB_uniform_augmented_of_firstOrderBound
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (Cs : {c : ℝ // 0 < c}) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    {C : ℝ} (hC : 0 < C) :
    ∃ γ : {c : ℝ // 0 < c}, ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      PlaneNVBFirstOrderApproximation a p C → ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cs →
      PlaneNVBAugmentedRadauInfSupInternal Q p ⟨j+2,Nat.le_add_left 2 j⟩ γ.val := by
  let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
  let A := (C^2*Cr.val)^2*heatTemporalInverseSquaredConstantInternal k.val
  have hA : 0 < A := mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos hC) Cr.property))
    (heatTemporalInverseSquaredConstantInternal_pos _)
  obtain ⟨B,hB,graded⟩ := TimePartition.radau_graded_energy_equivalence j Cg
  let L := (1+2*A)*B + 2*Cs.val^2+1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨⟨(2*Real.sqrt L)⁻¹,inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hL))⟩,?_⟩
  intro Ω r a hb near T Q adm sites P
  have complement := planeNVB_reducedDerivativeComplement_bound_with p k Cr hC near (T:=T)
  let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
    (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
  let value i := heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (P.val i)
  let deriv i := heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
    (heatPolynomialModuleDerivativeInternal (P.val i))
  let reduced i := (J.comp ((planeNVBReducedSpatialInternal Q.time Q.spatial i).localAmbientMassProjectorInternal p)).compLp (deriv i)
  let Ru i := (Q.time.radauInterpolantPolynomialInternal i j (P.val i)).val
  let start : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  let w := PolynomialModule.eval (Q.time.cut start.castSucc) (P.val start)
  let q := Real.sqrt (Q.time.slabLength start)*‖w‖
  let S := planeNVBAugmentedRadauTestSupInternal Q p k P
  let X := ‖heatAmbientGraphPointInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T (Q.trialStageAmbientInternal p k P).2‖
  obtain ⟨z,u,hz,hu,hs⟩ := Q.radau_energy_le_augmented_testSup p k P
  let E := ‖z.val‖^2+‖u.val‖^2+‖w.value.val‖^2
  change Real.sqrt E ≤ 2*S at hs
  have valSq (i) : ‖value i‖^2 = ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
      ‖PolynomialModule.eval t (P.val i)‖^2 :=
    norm_sq_on_slab (Q.time.cut_strictMono i.castSucc_lt_succ) (value i) _
      (heatPolynomialModule_eval_memLp_Ioc_internal (P.val i) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  have derSq (i) : ‖J.compLp (deriv i)‖^2 = ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
      ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i)))‖^2 := by
    letI := spatialH10DualRieszInnerInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    apply norm_sq_on_slab (Q.time.cut_strictMono i.castSucc_lt_succ)
    filter_upwards [J.coeFn_compLp (deriv i),(heatPolynomialModule_eval_memLp_Ioc_internal
      (heatPolynomialModuleDerivativeInternal (P.val i)) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp]
      with t hd ht
    exact hd.trans (congrArg J ht)
  have coord : X^2 = ((∑ i, ‖value i‖^2) + ∑ i, ‖J.compLp (deriv i)‖^2) + ‖w.value.val‖^2 := by
    rw [← Finset.sum_add_distrib]
    simpa only [X,valSq,derSq,oneDimDirichletPolynomialEnergyInternal] using Q.trialStageAmbient_graphNorm_sq_internal p k P
  have reducedSq : ∑ i, ‖reduced i‖^2 ≤ Cs.val^2 * ‖z.val‖^2 :=
    Q.reducedDerivative_energy_control p k Cs sites P z hz
  have wholeDer : ∑ i, ‖J.compLp (deriv i)‖^2 ≤ 2*A*(∑ i, ‖value i‖^2)+2*(Cs.val^2*‖z.val‖^2) := by
    calc
      _ ≤ ∑ i, (2*(A*‖value i‖^2)+2*‖reduced i‖^2) := Finset.sum_le_sum fun i _ =>
        (sum_split_bound _ (reduced i)).trans
          (add_le_add (mul_le_mul_of_nonneg_left (complement Q Cg adm P i) zero_le_two) le_rfl)
      _ = 2*A*(∑ i, ‖value i‖^2)+2*(∑ i, ‖reduced i‖^2) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,mul_assoc 2 A]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left reducedSq zero_le_two)
  have nodal : ∑ i, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (Ru i)‖^2 = ‖u.val‖^2 := by
    rw [← Q.time.sum_slab_energy_of_ae_internal u.val (fun i t => PolynomialModule.eval t (Ru i))
      (by
        have idx : k.val-2 = j := by dsimp [k]; omega
        rw [idx] at hu
        exact hu)]
    exact Finset.sum_congr rfl fun i _ => norm_sq_on_slab (Q.time.cut_strictMono i.castSucc_lt_succ) _ _
      (heatPolynomialModule_eval_memLp_Ioc_internal (Ru i) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  have next (i l : Fin Q.time.slabCount) (succ : Q.time.successor i = some l) :
      PolynomialModule.eval (Q.time.cut i.succ) (P.val i) = PolynomialModule.eval (Q.time.cut l.castSucc) (P.val l) := by
    apply P.property.2.2.2
    unfold TimePartition.successor at succ
    split at succ
    · cases succ
      rfl
    · contradiction
  have grad : ∑ i, ‖value i‖^2 ≤ B*(q^2+‖u.val‖^2) := by
    have h := (graded Q.time adm.1 P.val P.property.1 next).1
    change _ ≤ B*(Q.time.slabLength start*‖w‖^2+_) at h
    rw [← nodal]
    simpa only [q,mul_pow,Real.sq_sqrt (Q.time.slabLength_pos start).le] using h
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hS : 0 ≤ S := by linarith only [hs,Real.sqrt_nonneg E]
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have total : X^2 ≤ L*(q^2+E) := by
    rw [coord]
    calc
      _ ≤ (1+2*A)*(∑ i, ‖value i‖^2)+2*(Cs.val^2*‖z.val‖^2)+‖w.value.val‖^2 := by linarith only [wholeDer]
      _ ≤ (1+2*A)*(B*(q^2+‖u.val‖^2))+2*(Cs.val^2*‖z.val‖^2)+‖w.value.val‖^2 := by
        gcongr
      _ ≤ _ := by
        have g : q^2+‖u.val‖^2 ≤ q^2+E := by dsimp [E]; linarith only [sq_nonneg ‖z.val‖,sq_nonneg ‖w.value.val‖]
        have zle : ‖z.val‖^2 ≤ q^2+E := by dsimp [E]; linarith only [sq_nonneg q,sq_nonneg ‖u.val‖,sq_nonneg ‖w.value.val‖]
        have wle : ‖w.value.val‖^2 ≤ q^2+E := by dsimp [E]; linarith only [sq_nonneg q,sq_nonneg ‖u.val‖,sq_nonneg ‖z.val‖]
        dsimp only [L]
        nlinarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (1+2*A)*B by positivity),
          mul_le_mul_of_nonneg_left zle (show 0 ≤ 2*Cs.val^2 by positivity),wle]
  change (2*Real.sqrt L)⁻¹*X ≤ S+q
  rw [inv_mul_eq_div,div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hL))]
  apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg hS hq) (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
  have hs' : E ≤ (2*S)^2 := by
    rw [← Real.sq_sqrt epos]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have bound : q^2+E ≤ (2*(S+q))^2 := by nlinarith only [hs',mul_nonneg hS hq,sq_nonneg q]
  exact total.trans ((mul_le_mul_of_nonneg_left bound hL.le).trans_eq (by
    simp only [mul_pow,Real.sq_sqrt hL.le]
    ring))

/-- On a fixed planar refinement family the same augmented coefficient works
for every horizon and admissible mesh. First-order spatial approximation on
that family suffices since reverse CFL covers every outgoing cell. -/
theorem planeNVB_uniform_augmented_of_spatialApproximation
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (Cs : {c : ℝ // 0 < c}) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (approx : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformAugmentedInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cs Cg Cr := by
  obtain ⟨C,hC,near⟩ := planeNVBLocalScottZhang_firstOrder_internal a p approx
  obtain ⟨γ,bound⟩ := planeNVB_uniform_augmented_of_firstOrderBound p j Cs Cg Cr hC
  exact ⟨γ,bound (a:=a) near⟩

end SpaceTimeOptimality.Optimality
