module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimGraphBilinearSlabIntegralsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointFormTransferInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauAdjointActualTestEquivInternal

/-! The original source discrete bilinear form with zero initial test,
and its exact equality to the conforming heat form on an alternate test. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

/-- The time derivative acts in the pivot pairing. The spatial term has the
Radau interpolation on the trial polynomial and the ordinary test polynomial. -/
noncomputable def oneDimOrdinaryRadauResidualInternal (u : Trial) (v : TestR) : ℝ :=
  let U (i) := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
  let ψ := oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k v
  ∑ i : Fin Q.time.slabCount,
    ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U i))).value.val
      (PolynomialModule.eval t (ψ i).val).value.val) +
    (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
      (PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (U i)).val)
      (PolynomialModule.eval t (ψ i).val)))

/-- On every actual test, including tests with a reduced outgoing trace,
the two discrete forms take exactly the same value on any conforming trial. -/
theorem oneDimOrdinaryRadauResidual_eq_alternate_internal (u : Trial) (v : TestR) :
    let z := heatAmbientGraphPointInternal n₁ domain.openDomain T (oneDimRadauTrialAmbientX_internal domain roots T Q p k u)
    oneDimOrdinaryRadauResidualInternal Q p k u v =
      heatAmbientGraphBilinearInternal n₁ domain.openDomain T z (oneDimRadauAdjointTestEquivInternal Q p k v).val := by
  intro z
  let a := oneDimRadauAdjointTestEquivInternal Q p k v
  let ψ := oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k v
  let j := k.val-2
  let g (i) := Q.time.radauAdjointLocalInternal i j (ψ i).val
  have hg (i) : ⇑a.val =ᵐ[volume.restrict (Q.time.slab i)] g i :=
    Q.time.radauAdjointFamilyImage_ae_internal j _ _ ψ i
  rw [oneDimGraphBilinear_slab_integrals_internal Q p k u a.val g hg,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let C := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i
  have hU (m) (hm : j+2<m) : C.choose.coeff m=0 := C.choose_spec.1.1 m (by dsimp [j] at hm; have := k.property; omega)
  have hd := heatPolynomialModuleDerivative_coeff_eq_zero C.choose (j+1) hU
  exact Q.time.radauAdjointLocal_heatResidual_eq_internal i j (spatialH10ValueContinuousInternal n₁ domain.openDomain)
    (heatPolynomialModuleDerivativeInternal C.choose) C.choose (ψ i).val hd hU (ψ i).property.1

end SpaceTimeOptimality.Optimality
