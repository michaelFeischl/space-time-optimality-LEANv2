module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabShiftedRadauMomentsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointFormTransferInternal

/-! The common first-slab lift converts the physical selected interval solver
to the standard heat equation tested with the actual Radau adjoint functions. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))

/-- The standard physical mass, stiffness and dual load integrals with the
actual alternative trace-preserving broken test on one physical slab. -/
noncomputable def oneDimShiftedAlternateMomentTermsInternal
    (e : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) (i : Fin Q.time.slabCount)
    (ψ : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)) : ℝ × ℝ × ℝ := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let U := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i).choose
  let v := Q.time.radauAdjointLocalInternal i (k.val-2) ψ
  let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  exact ⟨∫ t in a..b, inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal U)).value.val (v t).value.val,
    ∫ t in a..b, inner ℝ (PolynomialModule.eval t U) (v t),
    ∫ t in a..b, (show SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain →L[ℝ] ℝ from PolynomialModule.eval t S) (v t)⟩

/-- On each slab, every original D(Q) polynomial yields a genuine alternate test
of the shifted selected heat equation with its projected full dual-valued forcing. -/
theorem oneDimShiftedAlternateMoments_on_slab_internal
    (e : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (he : OneDimFirstSlabShiftedCollocationInternal P p k u₀ h₀ Q hQ f e)
    (i : Fin Q.time.slabCount) (ψ : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain))
    (hψ : ∀ m, k.val≤m → ψ.coeff m=0)
    (hs : ∀ t∈Q.time.slab i, PolynomialModule.eval t ψ ∈ oneDimConformingFESpace domain roots p (Q.spatial i))
    (hr : PolynomialModule.eval (Q.time.cut i.succ) ψ ∈ oneDimConformingFESpace domain roots p (Q.reducedSpatial i)) :
    let z := oneDimShiftedAlternateMomentTermsInternal P p k u₀ h₀ Q hQ f e i ψ
    z.1+z.2.1=z.2.2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let j := k.val-2
  let J := spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let CU := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k e i
  let U := CU.choose
  let S := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
  have hk := k.property
  have hu (m) (hm : j+2<m) : U.coeff m=0 := CU.choose_spec.1.1 m (by dsimp [j] at hm; omega)
  have hd := heatPolynomialModuleDerivative_coeff_eq_zero U (j+1) hu
  have hg := (oneDimFirstSlabShiftedLoadPolynomial_projection_internal P p k u₀ h₀ Q hQ f i).1
  apply (Q.time.radauAdjointLocal_heatForm_iff_internal i j J (heatPolynomialModuleDerivativeInternal U) U ψ S hd hu
    (fun m hm => hg m (by dsimp [j] at hm; omega)) (fun m hm => hψ m (by dsimp [j] at hm; omega))).mp
  exact oneDimFirstSlabShiftedRadauMoment_on_slab_internal P p k u₀ h₀ Q hQ f e he i ψ hψ hs hr

/-- The alternate image of each actual global D(Q) test satisfies the summed
standard heat equation for
the difference of the original selected solution and common refined lift.
The slab polynomials of the test are taken from its actual L² restrictions. -/
theorem oneDimShiftedAlternateMoments_selected_internal
    (Cgrad : {c : ℝ // 1≤c}) (CrCFL : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cgrad CrCFL P)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :
    let u := oneDimRadauSolution domain roots T p k Cgrad CrCFL P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ M.val M.property.1
    ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots T M.val p k,
      e.val.val=u.val.val-w.val.val ∧ oneDimRadauTrialInitialHTrace domain roots T M.val p k e=0 ∧
      ∀ v : OneDimRadauTestRHS domain roots T M.val p k,
        let terms := fun i => oneDimShiftedAlternateMomentTermsInternal P p k u₀ h₀ M.val M.property.1 f e i (v.property i).choose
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
  exact oneDimShiftedAlternateMoments_on_slab_internal P p k u₀ h₀ M.val M.property.1 f e he i
    (v.property i).choose hv.1 hv.2.1 hv.2.2.2

end SpaceTimeOptimality.Optimality
