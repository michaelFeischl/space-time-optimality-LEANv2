module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSpatialSlabKernelInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
import Mathlib.Tactic.Linarith

/-! Two actual fixed-mesh collocation solutions for the same data agree
throughout a slab whenever they agree at its incoming cut. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem derivative_eval_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P S : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P - S)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) -
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (P - S) t).unique
  simp only [map_sub]
  exact (heatPolynomialModule_hasDerivAt_eval_internal P t).sub
    (heatPolynomialModule_hasDerivAt_eval_internal S t)

theorem oneDimRadauCollocation_eq_on_slab_of_eq_incoming
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (i : Fin Q.time.slabCount)
    (R : HeatRightRadauRuleInternal (k.val - 2 + 2) (by omega)
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ))
    (hnodes : R.node = Q.time.rightRadauNode i (k.val - 2))
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))) (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (u u' : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u)
    (hu' : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u') :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k
    (∀ ht : Q.time.cut i.castSucc ∈ Icc (0 : ℝ) tEnd.val,
      f u ⟨Q.time.cut i.castSucc, ht⟩ = f u' ⟨Q.time.cut i.castSucc, ht⟩) →
    ∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
      ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val, f u ⟨t, ht⟩ = f u' ⟨t, ht⟩) := by
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0 < d} := ⟨1, Nat.zero_lt_succ 0⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k
  let tNode := Q.time.rightRadauNode i (k.val - 2)
  let M (l : Fin (k.val - 2 + 2)) :=
    if l = Fin.last (k.val - 2 + 1) then Q.reducedSpatial i else Q.spatial i
  let V (l : Fin (k.val - 2 + 2)) := oneDimConformingFESpaceSubmodule domain rootCount p (M l)
  let ev (P : PolynomialModule ℝ (SpatialH10 n domain.openDomain)) (l : Fin (k.val - 2 + 2)) :=
    PolynomialModule.eval (tNode l) P
  let d := fun P : PolynomialModule ℝ (SpatialH10 n domain.openDomain) =>
    heatPolynomialModuleDerivativeInternal P
  let A := spatialH10GradientLinear n domain.openDomain
  let L := spatialH10ValueLinear n domain.openDomain
  let rhs l := PolynomialModule.eval (tNode l)
    (heatTemporalProjectLoadOnSlab n domain.openDomain tEnd Q.time k.val load i).val
  have hcut (j : Fin (Q.time.slabCount + 1)) : Q.time.cut j ∈ Icc (0 : ℝ) tEnd.val := by
    constructor
    · rw [← Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le j)
    · rw [← Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last j)
  have data (x : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
      (hx : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ x) :
      ∃ P : PolynomialModule ℝ (SpatialH10 n domain.openDomain),
        (∀ m, k.val < m → P.coeff m = 0) ∧
        (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ), ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f x ⟨t, ht⟩ = PolynomialModule.eval t P) ∧
        ∀ l, ev P l ∈ V l ∧ ∀ v ∈ V l, inner ℝ (L (ev (d P) l)) (L v) +
          inner ℝ (A (ev P l)) (A v) = inner ℝ (rhs l) (L v) := by
    obtain ⟨P, ⟨hdeg, hFE, htrace⟩, _⟩ :=
      oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain rootCount tEnd Q p k x i
    obtain ⟨early, last⟩ := hx.2 i P hdeg hFE htrace
    refine ⟨P, hdeg, htrace, ?_⟩
    intro l
    have hmem (z : SpatialH10 n domain.openDomain) :
        z ∈ V l ↔ z ∈ oneDimConformingFESpace domain rootCount p (M l) := by
      change z ∈ (oneDimConformingFESpaceSubmodule domain rootCount p (M l) : Set _) ↔ _
      rw [oneDimConformingFESpaceSubmodule_coe]
    by_cases hl : l = Fin.last (k.val - 2 + 1)
    · subst l
      have hM : M (Fin.last _) = Q.reducedSpatial i := if_pos rfl
      have ht : tNode (Fin.last _) = Q.time.cut i.succ := Q.time.rightRadauNode_last i _
      obtain ⟨g, ⟨hg, hr⟩, _⟩ := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
        domain rootCount tEnd Q p k x
      have he := (oneDimRadauTrialContinuousRepresentative_iff domain rootCount tEnd Q p k x g).mpr hg
      have hred := hr i
      rw [he, htrace _ ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le, le_rfl⟩] at hred
      constructor
      · apply (hmem _).2
        simpa only [ev, ht, hM] using hred
      · intro v hv
        have hv' := (hmem v).mp hv
        rw [hM] at hv'
        simpa only [ev, rhs, ht, d, A, L, spatialH10GradientLinear_apply,
          spatialH10ValueLinear_apply, oneDimRadauCollocationEquation_fderiv_apply_one_internal] using last v hv'
    · have hM : M l = Q.spatial i := if_neg hl
      constructor
      · apply (hmem _).2
        rw [hM]
        exact hFE _ (Q.time.rightRadauNode_mem_slab i _ l)
      · intro v hv
        have hv' := (hmem v).mp hv
        rw [hM] at hv'
        simpa only [ev, rhs, tNode, d, A, L, spatialH10GradientLinear_apply,
          spatialH10ValueLinear_apply, oneDimRadauCollocationEquation_fderiv_apply_one_internal]
          using early l hl v hv'
  intro _ left
  obtain ⟨P, hP, trP, testP⟩ := data u hu
  obtain ⟨S, hS, trS, testS⟩ := data u' hu'
  have hle := (Q.time.cut_strictMono i.castSucc_lt_succ).le
  have hleft := (trP _ ⟨le_rfl, hle⟩ (hcut i.castSucc)).symm.trans
    ((left (hcut i.castSucc)).trans (trS _ ⟨le_rfl, hle⟩ (hcut i.castSucc)))
  have hEq : P - S = 0 := by
    apply R.spatialPolynomial_eq_zero_of_homogeneous_stages n domain.openDomain
    · intro m hm
      change P.coeff m - S.coeff m = 0
      rw [hP m (by omega), hS m (by omega), sub_zero]
    · rw [map_sub, hleft, sub_self]
    · intro l
      rw [hnodes, derivative_eval_sub, map_sub]
      let v := ev P l - ev S l
      have hv : v ∈ V l := (V l).sub_mem (testP l).1 (testS l).1
      have delta := ((testP l).2 v hv).trans ((testS l).2 v hv).symm
      change inner ℝ (L (ev (d P) l - ev (d S) l)) (L v) + ‖A v‖ ^ 2 = 0
      rw [map_sub, inner_sub_left, ← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; lhs; rw [show v = ev P l - ev S l from rfl, map_sub]
      rw [inner_sub_left]
      linarith
  intro t ht hglobal
  rw [trP t ht hglobal, trS t ht hglobal, sub_eq_zero.mp hEq]

end SpaceTimeOptimality.Optimality
