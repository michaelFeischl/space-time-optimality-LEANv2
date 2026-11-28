module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjector
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectorExistsUnique

/-! The named temporal polynomial projector is characterized on every Bochner datum and candidate. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

universe u

/-- Range and residual orthogonality characterize the value of the named orthogonal projector. -/
theorem heatHilbertSlabPolynomialProjector_apply_eq_iff :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (j : ℕ) (a b : ℝ) (hab : a < b) (f v : Lp E 2 (volume.restrict (Ioo a b))),
      heatHilbertSlabPolynomialProjector j a b hab f = v ↔
        (∃ c : Fin (j + 1) → E, heatHilbertSlabPolynomialEvalLp_internal j a b c = v) ∧
        ∀ d : Fin (j + 1) → E,
          inner ℝ (f - v) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  intro E _ _ _ j a b hab
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  let P := heatHilbertSlabPolynomialProjector (E := E) j a b hab
  have mem_iff (w : Lp E 2 (volume.restrict (Ioo a b))) :
      w ∈ S.toSubmodule ↔ ∃ c, heatHilbertSlabPolynomialEvalLp_internal j a b c = w :=
    Iff.rfl
  obtain ⟨Q, hQ, unique⟩ :=
    SpaceTimeOptimality.Optimality.heatHilbertSlabPolynomialProjector_existsUnique (E := E) j a b hab
  have identified : P = Q := by
    apply unique P
    intro g
    refine ⟨(mem_iff _).mp (S.toSubmodule.starProjection_apply_mem g), ?_⟩
    intro d
    exact Submodule.starProjection_inner_eq_zero g _ ((mem_iff _).mpr ⟨d, rfl⟩)
  intro f v
  change P f = v ↔ _
  constructor
  · intro h
    rw [← h, identified]
    exact hQ f
  · rintro ⟨hvalue, htests⟩
    change S.toSubmodule.starProjection f = v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((mem_iff _).mpr hvalue)
    intro w hw
    obtain ⟨d, rfl⟩ := (mem_iff w).mp hw
    exact htests d

end SpaceTimeOptimality.Optimality.Provider
