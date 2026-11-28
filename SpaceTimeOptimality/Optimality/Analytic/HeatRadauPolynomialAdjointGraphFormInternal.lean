module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointModelInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOrdinaryRadauResidualInternal

/-! Both terms of the actual heat graph form against the polynomial adjoint
are the original discrete Radau residual against its ordinary test. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Physical integral form of the polynomial-adjoint identity. All inputs
may be transported along bounded spatial maps before pairing. -/
theorem TimePartition.radauPolynomialAdjoint_integral_internal {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ) {E Z H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : E →L[ℝ] H) (K : Z →L[ℝ] H) (F : PolynomialModule ℝ E) (ψ : PolynomialModule ℝ Z)
    (hF : ∀ n, j+2<n → F.coeff n=0) (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let G := (P.radauInterpolantPolynomialInternal i j F).val
    let v := P.radauPolynomialAdjointInternal i j ψ
    (∫ t in a..b, inner ℝ (L (PolynomialModule.eval t G)) (K (PolynomialModule.eval t ψ))) =
      ∫ t in a..b, inner ℝ (L (PolynomialModule.eval t F)) (K (v t)) := by
  intro a b G v
  let C := (heatTemporalPolynomial_eval_memLp_internal F a b).toLp (fun t => PolynomialModule.eval t F)
  apply (P.radauPolynomialAdjoint_pairing_internal i j L K F ψ hF hψ).trans
  rw [L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp C,K.coeFn_compLp v,(heatTemporalPolynomial_eval_memLp_internal F a b).coeFn_toLp] with t ht hs hc
  change inner ℝ (L.compLp C t) (K.compLp v t) = _
  rw [ht,hs,show C t=PolynomialModule.eval t F from hc]

/-- The original ordinary discrete residual on any actual trial equals the
ambient heat form on the same trial and the global polynomial-adjoint test. -/
theorem oneDimRadauPolynomialAdjoint_graphForm_internal {domain : SpatialInterval}
    {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}} (Q : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) (z : OneDimRadauTestRHS domain roots T Q p k) :
    let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
    let Ω := domain.openDomain
    let ψ i := ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k z) i).val
    ∀ v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)] ⇑(Q.time.radauPolynomialAdjointInternal i (k.val-2) (ψ i))) →
      oneDimOrdinaryRadauResidualInternal Q p k u z =
        heatAmbientGraphBilinearInternal n Ω T
          (heatAmbientGraphPointInternal n Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q p k u)) v := by
  intro n Ω ψ v hv
  let : InnerProductSpace ℝ (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let : CompleteSpace (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let j := k.val-2
  let J := spatialH10ValueContinuousInternal n Ω
  let Id := ContinuousLinearMap.id ℝ (SpatialH10 n Ω)
  refine Eq.trans ?_ (oneDimGraphBilinear_slab_integrals_internal Q p k u v (fun i => ⇑(Q.time.radauPolynomialAdjointInternal i j (ψ i))) hv).symm
  refine Eq.trans ?_ Finset.sum_add_distrib
  apply Finset.sum_congr rfl
  intro i _
  let U := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i
  have hU (m) (hm : j+2<m) : U.choose.coeff m=0 := U.choose_spec.1.1 m (by have := k.property; dsimp [j] at hm; omega)
  have hD := heatPolynomialModuleDerivative_coeff_eq_zero U.choose (j+1) hU
  have hψ := ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k z) i).property.1
  have hd := Q.time.radauPolynomialAdjoint_integral_internal i j J J (heatPolynomialModuleDerivativeInternal U.choose)
    (ψ i) (fun m hm => hD m (by omega)) hψ
  dsimp only at hd
  rw [Q.time.radauInterpolantPolynomial_fixed_low_internal i j _ hD] at hd
  exact congrArg₂ (·+·) hd (Q.time.radauPolynomialAdjoint_integral_internal i j Id Id U.choose (ψ i) hU hψ)

end SpaceTimeOptimality.Optimality
