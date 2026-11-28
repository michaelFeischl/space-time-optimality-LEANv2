module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.TimePartitionContinuousGluingInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal

/-! Matching local FE polynomials yield a global trial, with pointwise
agreement at every cut in addition to the slab interiors. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimRadauTrial_exists_of_matching_slab_polynomials
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain))
    (hdeg : ∀ i m, k.val < m → (P i).coeff m = 0)
    (hFE : ∀ i t, t ∈ Q.time.slab i → PolynomialModule.eval t (P i) ∈
      oneDimConformingFESpace domain rootCount p (Q.spatial i))
    (hmatch : ∀ i j : Fin Q.time.slabCount, i.succ = j.castSucc →
      PolynomialModule.eval (Q.time.cut i.succ) (P i) =
        PolynomialModule.eval (Q.time.cut j.castSucc) (P j)) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k,
      ∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u ⟨t, ht⟩ =
            PolynomialModule.eval t (P i)) := by
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let F (i : Fin Q.time.slabCount) : ContinuousMap (Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ))
      (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
    ⟨fun t => PolynomialModule.eval t.val (P i),
      (heatTemporalPolynomial_eval_continuous_internal (P i)).comp continuous_subtype_val⟩
  obtain ⟨f, hf, _⟩ := Q.time.existsUnique_continuousMap_of_closedSlab_agree F
    (fun i j h _ _ => hmatch i j h)
  obtain ⟨u, hu⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials
    domain rootCount tEnd Q p k f P hdeg hFE
      (fun i t ht hglobal => hf i t ⟨ht.1.le, ht.2⟩ hglobal)
  exact ⟨u, fun i t ht hglobal => (congrArg (fun g => g ⟨t, hglobal⟩) hu).trans (hf i t ht hglobal)⟩

end SpaceTimeOptimality.Optimality
