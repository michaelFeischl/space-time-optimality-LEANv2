module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialEnergyFTCInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra

/-! Endpoint energy for the actual continuous piecewise polynomial trial in the
spatial L² pivot, as used in the proof of the Radau companion paper. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- The H-valued restrictions of a trial have a common trace on each cut.
The sum of their derivative pairings equals its physical endpoint energy change. -/
theorem oneDimRadauTrial_exists_slab_polynomial_energy
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let v := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
    ∃ q : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialL2 ⟨1, by decide⟩ domain.openDomain),
      (∀ i m, k.val < m → (q i).coeff m = 0) ∧
      (∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val, PolynomialModule.eval t (q i) = (v ⟨t, ht⟩).value.val) ∧
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (q i)))
        (PolynomialModule.eval t (q i))) =
        (‖(v ⟨tEnd.val, tEnd.property.le, le_rfl⟩).value.val‖ ^ 2 -
          ‖(v ⟨0, le_rfl, tEnd.property.le⟩).value.val‖ ^ 2) / 2) := by
  classical
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let v := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  have hp i := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal
    domain rootCount tEnd Q p k u i).exists
  choose P hP using hp
  let q := fun i => PolynomialModule.map ℝ (spatialH10ValueLinear ⟨1, by decide⟩ domain.openDomain) (P i)
  have heq i t (hi : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ))
      (ht : t ∈ Icc (0 : ℝ) tEnd.val) :
      PolynomialModule.eval t (q i) = (v ⟨t, ht⟩).value.val := by
    calc
      _ = spatialH10ValueLinear ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
          (PolynomialModule.eval t (P i)) :=
        PolynomialModule.eval_map ℝ _ (P i) t
      _ = _ := (congrArg (spatialH10ValueLinear ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
        ((hP i).2.2 t hi ht)).symm
  refine ⟨q, ?_, heq, ?_⟩
  · intro i m hm
    change (spatialH10ValueLinear _ _) ((P i).coeff m) = 0
    rw [(hP i).1 m hm, map_zero]
  have hcut (j : Fin (Q.time.slabCount + 1)) : Q.time.cut j ∈ Icc (0 : ℝ) tEnd.val := by
    constructor
    · rw [← Q.time.cut_zero]
      exact Q.time.cut_strictMono.monotone (Fin.zero_le j)
    · rw [← Q.time.cut_last]
      exact Q.time.cut_strictMono.monotone (Fin.le_last j)
  let w := fun j => (v ⟨Q.time.cut j, hcut j⟩).value.val
  have hle (i : Fin Q.time.slabCount) := (Q.time.cut_strictMono i.castSucc_lt_succ).le
  have h := Q.time.sum_slab_polynomial_energy q w
    (fun i => heq i _ ⟨le_rfl, hle i⟩ _) (fun i => heq i _ ⟨hle i, le_rfl⟩ _)
  have hz : (⟨Q.time.cut 0, hcut 0⟩ : Icc (0 : ℝ) tEnd.val) =
      ⟨0, le_rfl, tEnd.property.le⟩ := Subtype.ext Q.time.cut_zero
  have he : (⟨Q.time.cut (Fin.last _), hcut (Fin.last _)⟩ : Icc (0 : ℝ) tEnd.val) =
      ⟨tEnd.val, tEnd.property.le, le_rfl⟩ := Subtype.ext Q.time.cut_last
  simpa only [w, hz, he] using h

end SpaceTimeOptimality.Optimality
