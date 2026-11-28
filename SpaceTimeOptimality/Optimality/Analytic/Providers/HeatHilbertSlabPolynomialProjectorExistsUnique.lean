module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! Existence and uniqueness of orthogonal projection onto the actual polynomial classes. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

universe u

/-- The closed coefficient image determines one orthogonal projector on the whole slab space. -/
theorem heatHilbertSlabPolynomialProjector_existsUnique :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (j : ℕ) (a b : ℝ) (_hab : a < b),
      ∃! P : Lp E 2 (volume.restrict (Ioo a b)) →L[ℝ]
          Lp E 2 (volume.restrict (Ioo a b)),
        ∀ f : Lp E 2 (volume.restrict (Ioo a b)),
          (∃ c : Fin (j + 1) → E,
            heatHilbertSlabPolynomialEvalLp_internal j a b c = P f) ∧
          ∀ d : Fin (j + 1) → E,
            inner ℝ (f - P f) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  intro E _ _ _ j a b hab
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  have mem_iff (v : Lp E 2 (volume.restrict (Ioo a b))) :
      v ∈ S.toSubmodule ↔ ∃ c, heatHilbertSlabPolynomialEvalLp_internal j a b c = v :=
    Iff.rfl
  refine ⟨S.toSubmodule.starProjection, ?_, ?_⟩
  · intro f
    refine ⟨(mem_iff _).mp (S.toSubmodule.starProjection_apply_mem f), ?_⟩
    intro d
    exact Submodule.starProjection_inner_eq_zero f _
      ((mem_iff _).mpr ⟨d, rfl⟩)
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨hvalue, htests⟩ := hQ f
    apply Eq.symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((mem_iff _).mpr hvalue)
    intro v hv
    obtain ⟨d, rfl⟩ := (mem_iff v).mp hv
    exact htests d

end SpaceTimeOptimality.Optimality.Provider
