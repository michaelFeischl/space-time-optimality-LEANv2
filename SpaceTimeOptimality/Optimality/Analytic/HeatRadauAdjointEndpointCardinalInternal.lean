module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointChoiceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal
public import Mathlib.LinearAlgebra.Lagrange

/-! The right endpoint cardinal of the selected physical Radau rule and its
adjoint moment against the common scalar representer. -/

@[expose] public section

open Polynomial MeasureTheory

namespace SpaceTimeOptimality.Optimality

section Rule

variable {k : ℕ} {hk : 2≤k} {a b : ℝ} {hab : a<b}

/-- Degree-(k−1) cardinal of the outgoing node of the physical rule. -/
noncomputable def HeatRightRadauRuleInternal.endpointCardinalInternal (R : HeatRightRadauRuleInternal k hk a b hab) : ℝ[X] :=
  Lagrange.basis Finset.univ R.node ⟨k-1,by omega⟩

/-- The exact degree and the Kronecker values at all physical nodes. -/
theorem HeatRightRadauRuleInternal.endpointCardinal_characterization_internal
    (R : HeatRightRadauRuleInternal k hk a b hab) :
    R.endpointCardinalInternal.natDegree=k-1 ∧
    ∀ l, R.endpointCardinalInternal.eval (R.node l) = if l.val=k-1 then 1 else 0 := by
  classical
  let last : Fin k := ⟨k-1,by omega⟩
  have hInj := R.strictMono_node.injective.injOn (s:= (Finset.univ : Finset (Fin k)))
  constructor
  · simpa [HeatRightRadauRuleInternal.endpointCardinalInternal] using
      Lagrange.natDegree_basis hInj (Finset.mem_univ last)
  · intro l
    by_cases h : l=last
    · subst l
      simpa [HeatRightRadauRuleInternal.endpointCardinalInternal,last] using
        Lagrange.eval_basis_self hInj (Finset.mem_univ last)
    · have hv : l.val≠k-1 := fun e => h (Fin.ext e)
      rw [if_neg hv]
      exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ l)

/-- All degree-≤k−1 physical scalar polynomials pair with the cardinal
as the outgoing quadrature weight times their outgoing value. -/
theorem HeatRightRadauRuleInternal.endpointCardinal_integral_internal
    (R : HeatRightRadauRuleInternal k hk a b hab) (p : ℝ[X]) (hp : p.natDegree≤k-1) :
    (∫ t in a..b, p.eval t*R.endpointCardinalInternal.eval t)=(b-a)/(k:ℝ)^2*p.eval b := by
  classical
  let last : Fin k := ⟨k-1,by omega⟩
  obtain ⟨hd,hvals⟩ := R.endpointCardinal_characterization_internal
  have hdeg : (p*R.endpointCardinalInternal).natDegree≤2*k-2 :=
    natDegree_mul_le.trans (by omega)
  simpa only [eval_mul] using (R.quadrature_exact _ hdeg).trans (by
    rw [Finset.sum_eq_single last]
    · rw [eval_mul,hvals last,if_pos rfl,mul_one]
      exact congrArg₂ (·*·) R.last_weight (congrArg (fun t => p.eval t) R.last_eq_right)
    · intro l _ hne
      have hv : l.val≠k-1 := fun e => hne (Fin.ext e)
      simp only [eval_mul,hvals,if_neg hv,mul_zero]
    · simp)

end Rule

/-- The moment identity for the actual selected interpolant under every
scalar linear functional on the coefficient fiber. The equality includes
the source weight and endpoint evaluation of the original degree-k polynomial. -/
theorem TimePartition.radauAdjointEndpointCardinal_identity_internal
    {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →ₗ[ℝ] ℝ)
    (F : PolynomialModule ℝ E) (hF : ∀ n, j+2<n → F.coeff n=0) :
    let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
    let Φ := P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩
    let G := (P.radauInterpolantPolynomialInternal i j F).val
    (∫ t in P.cut i.castSucc..P.cut i.succ, L (PolynomialModule.eval t G)*R.endpointCardinalInternal.eval t) =
      P.slabLength i/((j+2:ℕ):ℝ)^2*L (PolynomialModule.eval (P.cut i.succ) F) ∧
    (∫ t in P.cut i.castSucc..P.cut i.succ, L (PolynomialModule.eval t G)*R.endpointCardinalInternal.eval t) =
      ∫ t in P.cut i.castSucc..P.cut i.succ, L (PolynomialModule.eval t F)*Φ.value t := by
  intro R Φ G
  let toP (A : PolynomialModule ℝ E) : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L A)
  have eval' (A : PolynomialModule ℝ E) (t : ℝ) : (toP A).eval t=L (PolynomialModule.eval t A) := by
    let B := PolynomialModule.map ℝ L A
    have he : (PolynomialModule.equivPolynomial B).eval t=PolynomialModule.eval t B := by
      simp only [Polynomial.eval_eq_sum,PolynomialModule.eval]
      change B.coeff.sum (fun e x => x*t^e)=B.coeff.sum (fun e x => t^e • x)
      simp [smul_eq_mul,mul_comm]
    exact he.trans (PolynomialModule.eval_map ℝ L A t)
  have degree (A : PolynomialModule ℝ E) (d : ℕ) (hA : ∀ n, d<n → A.coeff n=0) :
      (toP A).natDegree≤d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    change L (A.coeff n)=0
    rw [hA n hn,map_zero]
  let last : Fin (j+2) := ⟨j+2-1,by omega⟩
  have eqEnd : PolynomialModule.eval (P.cut i.succ) G=PolynomialModule.eval (P.cut i.succ) F := by
    have h := (P.radauInterpolantPolynomial_characterization_internal i j F).2 last
    have hn : P.rightRadauNode i j last=P.cut i.succ := by
      rw [← P.rightRadauSelectedPhysicalRuleAllInternal_node i j]
      exact R.last_eq_right
    rwa [hn] at h
  have hG (n) (hn : j+1<n) : G.coeff n=0 := (P.radauInterpolantPolynomialInternal i j F).property n hn
  have hcard := R.endpointCardinal_integral_internal (toP G) (by simpa using degree G (j+1) hG)
  simp_rw [eval'] at hcard
  rw [eqEnd] at hcard
  have hmom := Φ.moment (toP F) (degree F (j+2) hF)
  simp_rw [eval'] at hmom
  exact ⟨hcard,hcard.trans hmom.symm⟩

end SpaceTimeOptimality.Optimality
