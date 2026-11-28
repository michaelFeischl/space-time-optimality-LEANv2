module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabShiftedCollocationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS

/-! Physical time integrals in the homogeneous Petrov--Galerkin equation
for the original data minus the common first-slab lift. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
  (e : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)

/-- Physical mass-derivative, stiffness and projected-load test integrals, in
that order. The two interpolants are the model's selected Radau interpolants
on the half-open slab, represented in global physical time coordinates. -/
noncomputable def oneDimFirstSlabShiftedRadauMomentTermsInternal (i : Fin Q.time.slabCount)
    (ψ : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)) : ℝ × ℝ × ℝ := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
  let E := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i).choose
  let E' := heatPolynomialModuleDerivativeInternal E
  let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
  let RE := (Q.time.radauInterpolantPolynomialInternal i (k.val-2) E).val
  let RS := (Q.time.radauInterpolantPolynomialInternal i (k.val-2) S).val
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  exact ⟨∫ t in a..b, inner ℝ (PolynomialModule.eval t E').value.val (PolynomialModule.eval t ψ).value.val,
    ∫ t in a..b, inner ℝ ((PolynomialModule.eval t RE).gradient n domain.openDomain) ((PolynomialModule.eval t ψ).gradient n domain.openDomain),
    ∫ t in a..b, (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t RS) (PolynomialModule.eval t ψ)⟩

/-- A full degree-(k−1) varying test satisfies the exact shifted moment
equation on a physical slab whenever its endpoint belongs to the reduced FE space. -/
theorem oneDimFirstSlabShiftedRadauMoment_on_slab_internal
    (he : OneDimFirstSlabShiftedCollocationInternal P p k u₀ h₀ Q hQ f e)
    (i : Fin Q.time.slabCount) (ψ : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain))
    (hψ : ∀ m, k.val≤m → ψ.coeff m=0)
    (hspace : ∀ t∈Q.time.slab i, PolynomialModule.eval t ψ ∈ oneDimConformingFESpace domain roots p (Q.spatial i))
    (hend : PolynomialModule.eval (Q.time.cut i.succ) ψ ∈ oneDimConformingFESpace domain roots p (Q.reducedSpatial i)) :
    let terms := oneDimFirstSlabShiftedRadauMomentTermsInternal P p k u₀ h₀ Q hQ f e i ψ
    terms.1 + terms.2.1 = terms.2.2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
  let j := k.val-2
  let d := j+1
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  let V := spatialH10ValueLinear n domain.openDomain
  let G := spatialH10GradientLinear n domain.openDomain
  let E := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i).choose
  let E' := heatPolynomialModuleDerivativeInternal E
  let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
  let RE := (Q.time.radauInterpolantPolynomialInternal i j E).val
  let RS := (Q.time.radauInterpolantPolynomialInternal i j S).val
  let R := Q.time.rightRadauSelectedPhysicalRuleAllInternal i j
  have hnode : R.node=Q.time.rightRadauNode i j := Q.time.rightRadauSelectedPhysicalRuleAllInternal_node i j
  have hd (m) (hm : d<m) : E'.coeff m=0 :=
    heatPolynomialModuleDerivative_coeff_eq_zero E d
      (fun l hl => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i).choose_spec.1.1 l (by dsimp [d,j] at hl; have := k.property; omega)) m hm
  have hq (m) (hm : d<m) : ψ.coeff m=0 := hψ m (by dsimp [d,j] at hm; have := k.property; omega)
  have hdeg : d+d≤2*(j+2)-2 := by dsimp [d]; omega
  have hm := R.integral_inner_eval_map_internal V E' ψ d d hd hq hdeg
  have hg := R.integral_inner_eval_map_internal G RE ψ d d (Q.time.radauInterpolantPolynomialInternal i j E).property hq hdeg
  have hf := R.integral_dual_eval_internal (Z := SpatialH10 n domain.openDomain) RS ψ d d
    (Q.time.radauInterpolantPolynomialInternal i j S).property hq hdeg
  let ev (F : PolynomialModule ℝ (SpatialH10 n domain.openDomain)) t := PolynomialModule.eval t F
  let evS (F : PolynomialModule ℝ (SpatialH10Dual n domain.openDomain)) t := (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t F)
  have hRE (l) : ev RE (R.node l) = ev E (R.node l) := by
    rw [hnode]
    exact (Q.time.radauInterpolantPolynomial_characterization_internal i j E).2 l
  have hRS (l) : evS RS (R.node l) = evS S (R.node l) := by
    rw [hnode]
    exact (Q.time.radauInterpolantPolynomial_characterization_internal i j S).2 l
  have stage (l) : heatPolynomialWeakTestInternal n domain.openDomain E (R.node l) (ev ψ (R.node l)) =
      evS S (R.node l) (ev ψ (R.node l)) := by
    rw [hnode]
    by_cases hl : l=Fin.last (j+1)
    · subst l
      rw [Q.time.rightRadauNode_last]
      exact (he.2 i).2 _ hend
    · exact (he.2 i).1 l hl _ (hspace _ (Q.time.rightRadauNode_mem_slab i j l))
  change (∫ t in a..b, inner ℝ (V (ev E' t)) (V (ev ψ t))) +
    (∫ t in a..b, inner ℝ (G (ev RE t)) (G (ev ψ t))) = ∫ t in a..b, evS RS t (ev ψ t)
  calc
    _ = (∑ l, R.weight l * inner ℝ (V (ev E' (R.node l))) (V (ev ψ (R.node l)))) +
      (∑ l, R.weight l * inner ℝ (G (ev RE (R.node l))) (G (ev ψ (R.node l)))) := congrArg₂ (·+·) hm hg
    _ = ∑ l, R.weight l * evS RS (R.node l) (ev ψ (R.node l)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [← mul_add,hRE,hRS]
      exact congrArg (R.weight l * ·) (stage l)
    _ = _ := hf.symm

/-- Every genuine global D(Q) test satisfies the summed moment equation for
the difference of the original selected solution and common refined lift.
The slab polynomials of the test are taken from its actual L² restrictions. -/
theorem oneDimFirstSlabShiftedRadauMoments_selected_internal
    (Cgrad : {c : ℝ // 1≤c}) (CrCFL : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cgrad CrCFL P)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :
    let u := oneDimRadauSolution domain roots T p k Cgrad CrCFL P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ M.val M.property.1
    ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots T M.val p k,
      e.val.val=u.val.val-w.val.val ∧ oneDimRadauTrialInitialHTrace domain roots T M.val p k e=0 ∧
      ∀ v : OneDimRadauTestRHS domain roots T M.val p k,
        let terms := fun i => oneDimFirstSlabShiftedRadauMomentTermsInternal P p k u₀ h₀ M.val M.property.1 f e i (v.property i).choose
        (∑ i, (terms i).1) + (∑ i, (terms i).2.1) = ∑ i, (terms i).2.2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro u w
  obtain ⟨e,hval,_,he⟩ := oneDimFirstSlabShiftedCollocation_exists_internal P p k u₀ h₀ Cgrad CrCFL hP M f
  refine ⟨e,hval,he.1,?_⟩
  intro v terms
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hv := (v.property i).choose_spec
  exact oneDimFirstSlabShiftedRadauMoment_on_slab_internal P p k u₀ h₀ M.val M.property.1 f e he i
    (v.property i).choose hv.1 hv.2.1 hv.2.2.2

end SpaceTimeOptimality.Optimality
