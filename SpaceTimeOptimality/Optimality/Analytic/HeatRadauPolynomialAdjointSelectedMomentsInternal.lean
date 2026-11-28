module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointGraphFormInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolutionCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InnerCharacterization

/-! From the original selected solver's nodal heat equations to its global
ordinary Radau moment. The endpoint test belongs to the reduced FE mesh. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "Ordinary" => OneDimRadauTestRHS domain roots T Q p k

/-- Original collocation gives the full ordinary variational equation by
Radau quadrature on each physical slab, for every admissible D(Q) test. -/
theorem oneDimRadauPolynomialAdjoint_ordinary_moment_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val))) (u₀ : SpatialL2 n₁ Ω)
    (u : Trial) (h : oneDimRadauCollocationEquation domain roots T Q p k f u₀ u) (z : Ordinary) :
    let ψ i := ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k z) i).val
    let F i := (heatTemporalProjectLoadOnSlab n₁ Ω T Q.time k.val f i).val
    let G i := (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (F i)).val
    oneDimOrdinaryRadauResidualInternal Q p k u z =
      ∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ (PolynomialModule.eval t (G i)) (PolynomialModule.eval t (ψ i)).value.val := by
  let : InnerProductSpace ℝ (SpatialL2 n₁ Ω) := by unfold SpatialL2; infer_instance
  intro ψ F G
  apply Finset.sum_congr rfl
  intro i _
  let j := k.val-2
  let d := j+1
  let V := spatialH10ValueLinear n₁ Ω
  let U := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i
  let D := heatPolynomialModuleDerivativeInternal U.choose
  let A := (Q.time.radauInterpolantPolynomialInternal i j U.choose).val
  let R := Q.time.rightRadauSelectedPhysicalRuleAllInternal i j
  let e (t : ℝ) := PolynomialModule.eval t (ψ i)
  have hnode : R.node=Q.time.rightRadauNode i j := Q.time.rightRadauSelectedPhysicalRuleAllInternal_node i j
  have hd (m) (hm : d<m) : D.coeff m=0 := heatPolynomialModuleDerivative_coeff_eq_zero U.choose d
    (fun n hn => U.choose_spec.1.1 n (by dsimp [d,j] at hn; have := k.property; omega)) m hm
  have hz := ((oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k z) i).property
  have hq (m) (hm : d<m) : (ψ i).coeff m=0 := hz.1 m hm
  have hdeg : d+d≤2*(j+2)-2 := by dsimp [d]; omega
  have hm := R.integral_inner_eval_map_internal V D (ψ i) d d hd hq hdeg
  have ha := R.integral_inner_eval A (ψ i) d d (Q.time.radauInterpolantPolynomialInternal i j U.choose).property hq hdeg
  let Hψ := PolynomialModule.map ℝ V (ψ i)
  have hHψ (m) (hm : d<m) : Hψ.coeff m=0 := by change V ((ψ i).coeff m)=0; rw [hq m hm,map_zero]
  have hV (t : ℝ) : PolynomialModule.eval t Hψ=V (e t) := PolynomialModule.eval_map ℝ V (ψ i) t
  have hf := R.integral_inner_eval (G i) Hψ d d (Q.time.radauInterpolantPolynomialInternal i j (F i)).property hHψ hdeg
  simp only [hV] at hf
  have hA (l) : PolynomialModule.eval (R.node l) A=PolynomialModule.eval (R.node l) U.choose := by
    rw [hnode]; exact (Q.time.radauInterpolantPolynomial_characterization_internal i j U.choose).2 l
  have hG (l) : PolynomialModule.eval (R.node l) (G i)=PolynomialModule.eval (R.node l) (F i) := by
    rw [hnode]; exact (Q.time.radauInterpolantPolynomial_characterization_internal i j (F i)).2 l
  obtain ⟨hearly,hlast⟩ := h.2 i U.choose U.choose_spec.1.1 U.choose_spec.1.2.1 U.choose_spec.1.2.2
  have toFE {M : OneDimForestMesh domain roots} {v : SpatialH10 n₁ Ω}
      (hm : v∈oneDimConformingFESpaceSubmodule domain roots p M) : v∈oneDimConformingFESpace domain roots p M := by
    change v∈(oneDimConformingFESpaceSubmodule domain roots p M : Set (SpatialH10 n₁ Ω)) at hm
    rwa [oneDimConformingFESpaceSubmodule_coe] at hm
  have stage (t) (ht : t ∈ Set.range R.node) :
      inner ℝ (V (PolynomialModule.eval t D)) (V (e t)) + inner ℝ (PolynomialModule.eval t U.choose) (e t) =
        inner ℝ (PolynomialModule.eval t (F i)) (V (e t)) := by
    rw [SpatialH10.inner_eq_gradientInner n₁ Ω (PolynomialModule.eval t U.choose) (e t)]
    obtain ⟨l,rfl⟩ := ht
    rw [hnode]
    by_cases hl : l = Fin.last (j+1)
    · subst l
      rw [Q.time.rightRadauNode_last]
      simpa only [V,spatialH10ValueLinear_apply,D,F,oneDimRadauCollocationEquation_fderiv_apply_one_internal,oneDimRadauCollocationEquation_gradient_pairing_internal] using hlast (e (Q.time.cut i.succ)) (toFE hz.2.2)
    · simpa only [V,spatialH10ValueLinear_apply,D,F,oneDimRadauCollocationEquation_fderiv_apply_one_internal,oneDimRadauCollocationEquation_gradient_pairing_internal] using
        hearly l hl (e (Q.time.rightRadauNode i j l)) (toFE (hz.2.1 _ (Q.time.rightRadauNode_mem_slab i j l)))
  refine Eq.trans (congrArg₂ (·+·) hm ha) (Eq.trans ?_ hf.symm)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_add,hA,hG]
  exact congrArg (R.weight l * ·) (stage _ ⟨l,rfl⟩)

end SpaceTimeOptimality.Optimality
