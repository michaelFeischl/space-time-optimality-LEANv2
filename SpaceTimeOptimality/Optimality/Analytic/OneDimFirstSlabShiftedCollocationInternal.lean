module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingProjectedLoadInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialDifferenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolutionCharacterization

/-! Shift the actual discrete solution to homogeneous initial trace, testing
the projected dual forcing in the two physical Radau test spaces. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The physical mass derivative and stiffness evaluated at a single time. -/
noncomputable def heatPolynomialWeakTestInternal (n : {d : ℕ // 0<d})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    (S : PolynomialModule ℝ (SpatialH10 n Ω)) (t : ℝ) (z : SpatialH10 n Ω) : ℝ :=
  inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S)).value.val z.value.val +
    inner ℝ ((PolynomialModule.eval t S).gradient n Ω) (z.gradient n Ω)

private theorem weakTest_sub (n : {d : ℕ // 0<d})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (S L : PolynomialModule ℝ (SpatialH10 n Ω)) (t : ℝ) (z : SpatialH10 n Ω) :
    heatPolynomialWeakTestInternal n Ω (S-L) t z =
      heatPolynomialWeakTestInternal n Ω S t z - heatPolynomialWeakTestInternal n Ω L t z := by
  have hD : PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (S-L)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S) -
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal L) := by
    apply (heatPolynomialModule_hasDerivAt_eval_internal (S-L) t).unique
    simp only [map_sub]
    exact (heatPolynomialModule_hasDerivAt_eval_internal S t).sub (heatPolynomialModule_hasDerivAt_eval_internal L t)
  let V := spatialH10ValueLinear n Ω
  let G := spatialH10GradientLinear n Ω
  change inner ℝ (V _) (V z) + inner ℝ (G _) (G z) =
    (inner ℝ (V _) (V z) + inner ℝ (G _) (G z)) - (inner ℝ (V _) (V z) + inner ℝ (G _) (G z))
  rw [hD,map_sub,map_sub,map_sub,inner_sub_left,inner_sub_left]
  ring

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))

/-- The continuous dual polynomial for the projected shifted physical load. -/
noncomputable def oneDimFirstSlabShiftedLoadPolynomialInternal (i : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    PolynomialModule ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
  let J := spatialGelfandPivotCLMInternal n domain.openDomain
  let H := heatTemporalProjectLoadOnSlab n domain.openDomain T Q.time k.val f i
  exact PolynomialModule.map ℝ J.toLinearMap H.val -
    oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ i

/-- The representative has the correct degree and represents the physical
orthogonal projection of the restricted load minus the dual lift correction. -/
theorem oneDimFirstSlabShiftedLoadPolynomial_projection_internal (i : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
    letI := spatialH10DualRieszInnerInternal n domain.openDomain
    letI : CompleteSpace (SpatialH10Dual n domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let J := spatialGelfandPivotCLMInternal n domain.openDomain
    let g := J.compLp (heatRestrictLoadToSlab n domain.openDomain T Q.time f i)
    let F := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ i
    let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
    let π := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n domain.openDomain) k.val a b (Q.time.cut_strictMono i.castSucc_lt_succ)
    (∀ m, k.val<m → S.coeff m=0) ∧
      ⇑(π (g-F)) =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t S := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n
  let := spatialH10DualRieszInnerInternal n domain.openDomain
  let : CompleteSpace (SpatialH10Dual n domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro a b J g F S π
  let H := PolynomialModule.map ℝ J.toLinearMap (heatTemporalProjectLoadOnSlab n domain.openDomain T Q.time k.val f i).val
  let W := oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ i
  have h := heatTemporalProjectLoadOnSlab_dual_test_internal n domain.openDomain T Q.time k.val f i
  have hπ : π F=F := oneDimFirstSlabLiftingFunctional_projected_internal P p k u₀ h₀ Q hQ i
  change (∀ m, k.val<m → (H-W).coeff m=0) ∧
    ⇑(π (g-F)) =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t (H-W)
  constructor
  · intro m hm
    change H.coeff m - W.coeff m = 0
    rw [h.1 m hm,show W.coeff m=0 from oneDimFirstSlabLiftingFunctional_degree_internal P p k u₀ h₀ Q hQ i m (by have := k.property; omega),sub_zero]
  · rw [map_sub,hπ]
    filter_upwards [Lp.coeFn_sub (π g) F,h.2.1,oneDimFirstSlabLiftingFunctionalLpInternal_ae P p k u₀ h₀ Q hQ i] with t hd hg hw
    exact hd.trans (by rw [Pi.sub_apply,hg,hw,map_sub])

private theorem shiftedLoad_test_sub (i : Fin Q.time.slabCount)
    (t : ℝ) (z : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
    let H := heatTemporalProjectLoadOnSlab n domain.openDomain T Q.time k.val f i
    let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
    let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v i).choose
    let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
    (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t S) z =
      inner ℝ (PolynomialModule.eval t H.val) z.value.val - heatPolynomialWeakTestInternal n domain.openDomain L t z := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n H v L S
  let J := spatialGelfandPivotCLMInternal n domain.openDomain
  let V := spatialH10ValueContinuousInternal n domain.openDomain
  let A := heatVariationalLaplacianInternal n domain.openDomain
  let B := J.comp V
  let D := heatPolynomialModuleDerivativeInternal L
  let applyZ (g : SpatialH10Dual n domain.openDomain) := (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from g) z
  change applyZ (PolynomialModule.eval t (PolynomialModule.map ℝ J.toLinearMap H.val -
    (PolynomialModule.map ℝ B.toLinearMap D + PolynomialModule.map ℝ A.toLinearMap L))) = _
  let U := PolynomialModule.map ℝ J.toLinearMap H.val
  let X := PolynomialModule.map ℝ B.toLinearMap D
  let Y := PolynomialModule.map ℝ A.toLinearMap L
  have hu : PolynomialModule.eval t U = J (PolynomialModule.eval t H.val) :=
    PolynomialModule.eval_map ℝ J.toLinearMap H.val t
  have hx : PolynomialModule.eval t X = B (PolynomialModule.eval t D) :=
    PolynomialModule.eval_map ℝ B.toLinearMap D t
  have hy : PolynomialModule.eval t Y = A (PolynomialModule.eval t L) :=
    PolynomialModule.eval_map ℝ A.toLinearMap L t
  have he : PolynomialModule.eval t (U-(X+Y)) =
      J (PolynomialModule.eval t H.val) - (B (PolynomialModule.eval t D) + A (PolynomialModule.eval t L)) :=
    (map_sub (PolynomialModule.eval t) _ _).trans (congrArg₂ (·-·) hu
      ((map_add (PolynomialModule.eval t) X Y).trans (congrArg₂ (·+·) hx hy)))
  apply (congrArg applyZ he).trans
  change applyZ (J (PolynomialModule.eval t H.val)) -
    (applyZ (J (V (PolynomialModule.eval t D))) + applyZ (A (PolynomialModule.eval t L))) = _
  rw [show applyZ (J (PolynomialModule.eval t H.val)) = _ from spatialGelfandPivotCLMInternal_apply_apply n domain.openDomain _ z,
    show applyZ (J (V (PolynomialModule.eval t D))) = _ from spatialGelfandPivotCLMInternal_apply_apply n domain.openDomain _ z,
    show applyZ (A (PolynomialModule.eval t L)) = _ from heatVariationalLaplacianInternal_apply n domain.openDomain _ z]
  rfl

/-- Zero physical initial H trace and the shifted weak equations at all
ordinary stages and the reduced outgoing stage. -/
def OneDimFirstSlabShiftedCollocationInternal (e : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) : Prop := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
  exact oneDimRadauTrialInitialHTrace domain roots T Q p k e = 0 ∧ ∀ i : Fin Q.time.slabCount,
    let E := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i).choose
    let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
    let eqn := fun t (z : SpatialH10 n domain.openDomain) => heatPolynomialWeakTestInternal n domain.openDomain E t z =
      (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t S) z
    (∀ a : Fin (k.val-2+2), a≠Fin.last (k.val-2+1) → ∀ z ∈ oneDimConformingFESpace domain roots p (Q.spatial i),
      eqn (Q.time.rightRadauNode i (k.val-2) a) z) ∧
    (∀ z ∈ oneDimConformingFESpace domain roots p (Q.reducedSpatial i), eqn (Q.time.cut i.succ) z)

/-- Subtract the common lift from the model-selected solution. The resulting
genuine trial has the difference class and continuous representative, and
satisfies the shifted collocation equations with the projected dual data. -/
theorem oneDimFirstSlabShiftedCollocation_exists_internal
    (Cgrad : {c : ℝ // 1≤c}) (CrCFL : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cgrad CrCFL P)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let u := oneDimRadauSolution domain roots T p k Cgrad CrCFL P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ M.val M.property.1
    let rep := oneDimRadauTrialContinuousRepresentative domain roots T M.val p k
    ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots T M.val p k,
      e.val.val = u.val.val - w.val.val ∧ rep e = rep u - rep w ∧
      OneDimFirstSlabShiftedCollocationInternal P p k u₀ h₀ M.val M.property.1 f e := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro u w rep
  let n : {d : ℕ // 0<d} := ⟨1,Nat.zero_lt_one⟩
  let localPoly := fun v i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T M.val p k v i).choose
  have hu := (oneDimRadauSolution_iff domain roots T p k Cgrad CrCFL P hP M f u₀.value.val u).mpr rfl
  obtain ⟨e,hval,hrep,hpoly⟩ := oneDimRadauTrial_difference_internal M.val p k u w
  refine ⟨e,hval,hrep,?_,?_⟩
  · let V := spatialH10ValueLinear n domain.openDomain
    let zeroTime : Icc (0:ℝ) T.val := ⟨0,le_rfl,T.property.le⟩
    have hi : V (rep u zeroTime) = u₀.value.val :=
      oneDimRadauCollocationEquation_initialTrace_of_reachable domain roots T P M.val p k f u₀.value.val u M.property.1 ⟨u₀,h₀,rfl⟩ hu
    have hw : rep w zeroTime = u₀ := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ M.val M.property.1).choose_spec.1.2.2.1
    change V (rep e zeroTime) = 0
    change rep e = rep u - rep w at hrep
    rw [hrep]
    change V (rep u zeroTime-rep w zeroTime)=0
    rw [map_sub,hi,hw,show V u₀=u₀.value.val from rfl,sub_self]
  · intro i
    let H := heatTemporalProjectLoadOnSlab n domain.openDomain T M.val.time k.val f i
    let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ M.val M.property.1 f i
    let hs := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T M.val p k u i).choose_spec.1
    obtain ⟨early,last⟩ := hu.2 i (localPoly u i) hs.1 hs.2.1 hs.2.2
    have shift (t : ℝ) (z : SpatialH10 n domain.openDomain)
        (hnode : heatPolynomialWeakTestInternal n domain.openDomain (localPoly u i) t z = inner ℝ (PolynomialModule.eval t H.val) z.value.val) :
        heatPolynomialWeakTestInternal n domain.openDomain (localPoly e i) t z =
          (show SpatialH10 n domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t S) z := by
      have he : localPoly e i = localPoly u i - localPoly w i := hpoly i
      rw [he,weakTest_sub,hnode]
      exact (shiftedLoad_test_sub P p k u₀ h₀ M.val M.property.1 f i t z).symm
    constructor
    · intro a ha z hz
      apply shift
      simpa only [heatPolynomialWeakTestInternal,oneDimRadauCollocationEquation_fderiv_apply_one_internal] using early a ha z hz
    · intro z hz
      apply shift
      simpa only [heatPolynomialWeakTestInternal,oneDimRadauCollocationEquation_fderiv_apply_one_internal] using last z hz

end SpaceTimeOptimality.Optimality
