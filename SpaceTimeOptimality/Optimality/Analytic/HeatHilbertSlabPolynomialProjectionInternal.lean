module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCharacterization

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedSubmodule

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedRangeInternal

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialCoeffEvalLinear

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLawsInternal

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLp

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialVectorGramInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Polynomial evaluation has closed range in Bochner L² on a positive time slab,
for an arbitrary complete real Hilbert coefficient space. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality


theorem heatHilbertSlabPolynomialEvalLp_injective_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    Function.Injective (heatHilbertSlabPolynomialEvalLp_internal (E := E) j a b) := by
  obtain ⟨δ, hδ, hLower⟩ :=
    heatHilbertSlabPolynomial_evalLp_lower_norm_internal (E := E) j a b hab
  intro c d hcd
  have hsub : heatHilbertSlabPolynomialEvalLp_internal j a b (c - d) = 0 := by
    rw [heatHilbertSlabPolynomial_evalLp_sub_internal, hcd, sub_self]
  have hnorm : ‖c - d‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hsub, norm_zero, mul_zero] using hLower (c - d)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Every Bochner L² class has exactly one degree-`≤j` coefficient vector
whose evaluated polynomial has the source L² orthogonality against all
degree-`≤j` polynomial evaluations. -/
theorem heatHilbertSlabPolynomialProjection_existsUnique_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ∃! c : Fin (j + 1) → E,
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - heatHilbertSlabPolynomialEvalLp_internal j a b c)
          (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  let L := heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b
  have hproj : S.starProjection f ∈ S := S.starProjection_apply_mem f
  change S.starProjection f ∈ L.range at hproj
  obtain ⟨c, hc⟩ := hproj
  refine ⟨c, ?_, ?_⟩
  · intro d
    have hd : heatHilbertSlabPolynomialEvalLp_internal j a b d ∈ S := by
      change heatHilbertSlabPolynomialEvalLp_internal j a b d ∈ L.range
      exact ⟨d, rfl⟩
    change inner ℝ (f - L c) (L d) = 0
    rw [hc]
    exact S.starProjection_inner_eq_zero f (L d) hd
  · intro d hd
    have hdm : heatHilbertSlabPolynomialEvalLp_internal j a b d ∈ S := by
      change heatHilbertSlabPolynomialEvalLp_internal j a b d ∈ L.range
      exact ⟨d, rfl⟩
    have horth : ∀ w ∈ S, inner ℝ (f - L d) w = 0 := by
      intro w hw
      change w ∈ L.range at hw
      obtain ⟨e, he⟩ := hw
      rw [← he]
      exact hd e
    have heq : S.starProjection f = L d :=
      S.eq_starProjection_of_mem_of_inner_eq_zero hdm horth
    apply heatHilbertSlabPolynomialEvalLp_injective_internal j a b hab
    exact (hc.trans heq).symm

end SpaceTimeOptimality.Optimality
