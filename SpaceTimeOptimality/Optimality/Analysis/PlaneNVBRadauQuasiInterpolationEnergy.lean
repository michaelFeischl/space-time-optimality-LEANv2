module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauQuasiInterpolationStages
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDiameterWeightedApproximation
import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedRangeInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauNodalMomentEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal

/-! Exact Radau quadrature for the energy and weighted mass of the
assembled quasi-interpolant in the Radau companion paper, Lemma 3.1(i). -/

public section
open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

private theorem integral_norm_polynomial (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : PolynomialModule ℝ V)
    (deg : ∀ m,j+1<m → P.coeff m=0) :
    (∫ t in I.slab i, ‖PolynomialModule.eval t P‖^2) =
    ∑ l, (I.rightRadauSelectedPhysicalRuleAllInternal i j).weight l *
      ‖PolynomialModule.eval (I.rightRadauNode i j l) P‖^2 := by
  have h := (I.rightRadauSelectedPhysicalRuleAllInternal i j).integral_inner_eval P P (j+1) (j+1) deg deg (by omega)
  rw [intervalIntegral.integral_of_le (I.cut_strictMono i.castSucc_lt_succ).le] at h
  simpa only [TimePartition.slab,real_inner_self_eq_norm_sq,I.rightRadauSelectedPhysicalRuleAllInternal_node] using h

private theorem projected_slab_energy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (m : ℕ) (a b : ℝ) (h : a<b)
    (f : Lp V 2 (volume.restrict (Ioo a b))) :
    let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal m a b h f).choose
    (∫ t in Ioc a b, ‖PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs m c)‖^2) ≤ ‖f‖^2 := by
  intro c
  let Z := heatHilbertSlabPolynomialEvalLp_internal m a b c
  have orth : inner ℝ (f-Z) Z = 0 :=
    (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal m a b h f).choose_spec.1 c
  have balance := norm_add_sq_real (f-Z) Z
  rw [sub_add_cancel,orth,mul_zero,add_zero] at balance
  have bound : ‖Z‖^2 ≤ ‖f‖^2 := (le_add_of_nonneg_left (sq_nonneg ‖f-Z‖)).trans_eq balance.symm
  have value := heatHilbertSlabPolynomial_evalLp_norm_sq_internal m a b c
  rw [integral_Ioc_eq_integral_Ioo]
  simp only [heatTemporalPolynomial_ofCoeffs_eval]
  exact value.symm.le.trans bound

private theorem projected_energy (I : TimePartition T) (m : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (v : Lp V 2 (volume.restrict (Ioo 0 T.val))) :
    (∑ i, ∫ t in I.slab i, ‖PolynomialModule.eval t
      (heatTemporalPolynomial_ofCoeffs m (I.projectedSlabCoefficients i m V v))‖^2) ≤ ‖v‖^2 := by
  refine LE.le.trans_eq ?_ (I.norm_sq_sum_open_restrictions_internal v).symm
  apply Finset.sum_le_sum
  intro i _
  exact projected_slab_energy m _ _ (I.cut_strictMono i.castSucc_lt_succ) (I.overlayOpenRestrictInternal i v)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "V" => SpatialH10 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω
local notation "E" => Lp V 2 (volume.restrict (Ioo 0 T.val))

/-- The two integrated space-time estimates follow from the corresponding
nodal spatial bounds with a constant uniform in the time degree and mesh. -/
theorem PlaneNVBSpaceTimeMeshV2.spatialRadauInterpolant_energy
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d})
    (j : ℕ) (C : ℝ) (pos : 0 ≤ C) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let red i := planeNVBReducedSpatialInternal Q.time Q.spatial i
    ∀ A : (i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → V →ₗ[ℝ] Q.localRadauStageSpaceInternal p k i l,
    (∀ i l u, (red i).fullInvDiameterMassNormInternal (u.value.val-(A i l u).val.value.val)+‖A i l u‖≤C*‖u‖) →
    ∀ v : E,
    let J := Q.spatialRadauInterpolant p k A v
    let P i := heatTemporalPolynomial_ofCoeffs (j+1) (Q.time.projectedSlabCoefficients i (j+1) V v)
    Real.sqrt (∑ i, ∫ t in Q.time.slab i,
      ((red i).fullInvDiameterMassNormInternal ((PolynomialModule.eval t (P i)).value.val-(J.val t).value.val))^2) +
      ‖J.val‖ ≤ (2*C)*‖v‖ := by
  intro k red A bounds v J P
  let I := Q.time
  let R := Q.radauOrdinaryFamilyEquivInternal p k J
  let mass i := (red i).invDiameterRestrictions.comp (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).toLinearMap
  let W i := PolynomialModule.map ℝ (mass i) (P i-(R i).val)
  let node i := I.rightRadauNode i j
  let weight i := (I.rightRadauSelectedPhysicalRuleAllInternal i j).weight
  have pdeg i m (hm : j+1<m) : (P i).coeff m=0 := by
    simp only [P,heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_right (show ¬ m<j+1+1 by omega)]
  have rdeg i m (hm : j+1<m) : (R i).val.coeff m=0 := (R i).property.1 m hm
  have wdeg i m (hm : j+1<m) : (W i).coeff m=0 := by
    change mass i ((P i).coeff m-(R i).val.coeff m)=0
    rw [pdeg i m hm,rdeg i m hm,sub_zero,map_zero]
  have stage (i) (l) : PolynomialModule.eval (node i l) (R i).val =
      (A i l (PolynomialModule.eval (node i l) (P i))).val := by
    exact Q.spatialRadauInterpolant_stage p k A v i l
  have mval i t : ‖PolynomialModule.eval t (W i)‖ =
      (red i).fullInvDiameterMassNormInternal
        ((PolynomialModule.eval t (P i)).value.val-(PolynomialModule.eval t (R i).val).value.val) := by
    have eq := PolynomialModule.eval_map ℝ (mass i) (P i-(R i).val) t
    rw [map_sub (PolynomialModule.eval t)] at eq
    exact (congrArg norm eq).trans ((red i).norm_invDiameterRestrictions _)
  have combined (i l) : ‖PolynomialModule.eval (node i l) (W i)‖ +
      ‖PolynomialModule.eval (node i l) (R i).val‖ ≤ C*‖PolynomialModule.eval (node i l) (P i)‖ := by
    rw [mval,stage]
    exact bounds i l _
  let rhs := C^2*‖v‖^2
  have compare (d : Fin I.slabCount → ℝ) (N : (i : Fin I.slabCount) → Fin (j+2) → ℝ)
      (localEq : ∀ i,d i=∑ l,weight i l*(N i l)^2)
      (hn : ∀ i l,0≤N i l) (bd : ∀ i l,N i l≤C*‖PolynomialModule.eval (node i l) (P i)‖) :
      ∑ i,d i ≤ rhs := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (projected_energy I (j+1) v) (sq_nonneg C))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [localEq,integral_norm_polynomial I i j (P i) (pdeg i),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i l) (bd i l) 2)
      ((I.rightRadauSelectedPhysicalRuleAllInternal i j).weight_pos l).le
    exact hsq.trans_eq (by dsimp only [weight,node]; ring)
  have repr i := (Q.radauOrdinary_polynomial_existsUnique_internal p k J i).choose_spec.1
  have weighted := compare (fun i => ∫ t in I.slab i,
      ((red i).fullInvDiameterMassNormInternal ((PolynomialModule.eval t (P i)).value.val-(J.val t).value.val))^2)
    (fun i l => ‖PolynomialModule.eval (node i l) (W i)‖) (fun i => by
      refine Eq.trans ?_ (integral_norm_polynomial I i j (W i) (wdeg i))
      apply integral_congr_ae
      filter_upwards [repr i] with t ht
      exact congrArg (·^2) ((congrArg (fun u : V => (red i).fullInvDiameterMassNormInternal
        ((PolynomialModule.eval t (P i)).value.val-u.value.val)) ht).trans (mval i t).symm))
    (fun _ _ => norm_nonneg _) (fun i l => (le_add_of_nonneg_right (norm_nonneg _)).trans (combined i l))
  have gradient := compare (fun i => ∫ t in I.slab i,‖PolynomialModule.eval t (R i).val‖^2)
    (fun i l => ‖PolynomialModule.eval (node i l) (R i).val‖) (fun i => integral_norm_polynomial I i j _ (rdeg i))
    (fun _ _ => norm_nonneg _) (fun i l => (le_add_of_nonneg_left (norm_nonneg _)).trans (combined i l))
  have energy := I.sum_slab_energy_of_ae_internal J.val (fun i t => PolynomialModule.eval t (R i).val) repr
  have summed : ‖J.val‖^2 = ∑ i, ∫ t in I.slab i, ‖PolynomialModule.eval t (R i).val‖^2 :=
    energy.symm.trans (Finset.sum_congr rfl fun i _ => intervalIntegral.integral_of_le (I.cut_strictMono i.castSucc_lt_succ).le)
  have first := Real.sqrt_le_sqrt weighted
  have nonneg := mul_nonneg pos (norm_nonneg v)
  have sqrtEq : Real.sqrt rhs=C*‖v‖ := by rw [show rhs=(C*‖v‖)^2 from (mul_pow ..).symm,Real.sqrt_sq nonneg]
  rw [sqrtEq] at first
  have second : ‖J.val‖ ≤ C*‖v‖ := le_of_sq_le_sq (summed.trans_le gradient |>.trans_eq (mul_pow ..).symm) nonneg
  linarith only [first,second]

end SpaceTimeOptimality.Optimality
