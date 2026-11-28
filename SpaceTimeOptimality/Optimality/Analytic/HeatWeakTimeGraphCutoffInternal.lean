module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedIncrementInternal
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A smooth cutoff inside the reflected time interval
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A smooth scalar cutoff equals one on the original closed interval and
has topological support strictly inside the enlarged reflected interval. -/
theorem heatTimeReflectedSmoothCutoff_exists_internal
    (T : ℝ) (hT : 0 < T) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (-T) (2 * T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, χ t = 1) := by
  let a : ℝ := -(T / 2)
  let b : ℝ := 3 * T / 2
  have hinner : Icc (0 : ℝ) T ⊆ Ioo a b := by
    intro t ht
    constructor <;> dsimp [a, b] <;> linarith [ht.1, ht.2]
  obtain ⟨χ, hχsmooth, _hχrange, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) isOpen_Ioo isClosed_Icc hinner
  have hχcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    rw [hχsupport]
    exact Ioo_subset_Icc_self
  have hχtsupport : tsupport χ ⊆ Ioo (-T) (2 * T) := by
    have hclosure : tsupport χ ⊆ Icc a b := by
      rw [tsupport, hχsupport]
      exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
    intro t ht
    have htab := hclosure ht
    constructor <;> dsimp [a, b] at htab ⊢ <;> linarith [htab.1, htab.2]
  exact ⟨χ, hχsmooth, hχcompact, hχtsupport,
    fun t ht => (hχone t).mp ht⟩

/-- Multiplying a compact time test by a smooth cutoff remains an admissible
compact time test; its classical derivative contains both product terms. -/
theorem heatTimeCutoffTest_exists_internal
    (a b : ℝ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
    ∃ ψ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∀ t, ψ t = χ t * φ t) ∧
      (∀ t, deriv ψ t = deriv χ t * φ t + χ t * deriv φ t) := by
  let ψ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤ :=
    ⟨fun t => χ t * φ t, hχ.mul φ.contDiff,
      φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  refine ⟨ψ, (fun _ => rfl), ?_⟩
  intro t
  change deriv (fun s => χ s * φ s) t = _
  exact deriv_fun_mul (hχ.differentiable (by simp) t)
    (φ.contDiff.differentiable (by simp) t)

end SpaceTimeOptimality.Optimality
