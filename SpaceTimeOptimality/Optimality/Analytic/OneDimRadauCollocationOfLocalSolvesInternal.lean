module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauLocalTestEquationsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialOfMatchingSlabsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSequentialSlabsInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal

/-! A solution on each slab for every incoming FE value supplies a global
solution of the exact 1D collocation equation, with its projected H datum. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimRadauCollocation_exists_of_local_solves
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hlocal : ∀ i x, x ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) →
      ∃ P : PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
        ((∀ m, k.val < m → P.coeff m = 0) ∧
          (∀ t ∈ Q.time.slab i, PolynomialModule.eval t P ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
          oneDimRadauLocalTestEquationsInternal domain rootCount tEnd Q p k i load P) ∧
        PolynomialModule.eval (Q.time.cut i.castSucc) P = x ∧
          PolynomialModule.eval (Q.time.cut i.succ) P ∈
            oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i)) :
    ∃ u, oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let i₀ : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
  let z := oneDimSpatialL2Projection domain rootCount p (Q.spatial i₀) u₀
  obtain ⟨x₀, hx, hvalue⟩ := ((oneDimSpatialL2Projection_iff domain rootCount p
    (Q.spatial i₀) u₀ z).mpr rfl).1
  obtain ⟨P, hP, hfirst, hmatch⟩ :=
    oneDimRadau_exists_compatible_local_polynomials domain rootCount tEnd Q p _ x₀ hx hlocal
  obtain ⟨u, hu⟩ := oneDimRadauTrial_exists_of_matching_slab_polynomials domain rootCount tEnd Q p k P
    (fun i => (hP i).1) (fun i => (hP i).2.1) hmatch
  refine ⟨u, ?_, ?_⟩
  · change (oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
      ⟨0, le_rfl, tEnd.property.le⟩).value.val = z
    have h₀ : (0 : ℝ) ∈ Icc (Q.time.cut i₀.castSucc) (Q.time.cut i₀.succ) := by
      have ha : Q.time.cut i₀.castSucc = 0 := Q.time.cut_zero
      exact ⟨ha.le, ha ▸ (Q.time.cut_strictMono i₀.castSucc_lt_succ).le⟩
    rw [hu i₀ 0 h₀ _, hfirst]
    exact hvalue
  · intro i S _ _ htrace
    have ha : (0 : ℝ) ≤ Q.time.cut i.castSucc := by
      rw [← Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
    have hb : Q.time.cut i.succ ≤ tEnd.val := by
      rw [← Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)
    have heq : S = P i := by
      apply heatPolynomialModule_eq_of_eqOn_Ioo_internal S (P i) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
      intro t ht
      have hi : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := ⟨ht.1.le, ht.2.le⟩
      have hglob : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ha.trans hi.1, hi.2.trans hb⟩
      exact (htrace t hi hglob).symm.trans (hu i t hi hglob)
    subst S
    have stage := (hP i).2.2
    constructor
    · intro l hl v hv
      simpa only [oneDimRadauCollocationEquation_fderiv_apply_one_internal] using
        stage l v (by simpa only [if_neg hl] using hv)
    · intro v hv
      simpa only [oneDimRadauCollocationEquation_fderiv_apply_one_internal, Q.time.rightRadauNode_last] using
        stage (Fin.last _) v (by simpa only [if_pos rfl, if_true] using hv)

end SpaceTimeOptimality.Optimality
