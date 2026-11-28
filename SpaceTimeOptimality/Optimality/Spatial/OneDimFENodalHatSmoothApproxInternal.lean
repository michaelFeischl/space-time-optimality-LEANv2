module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFENodalHatMeanCorrectionInternal
public import Mathlib.Geometry.Manifold.SmoothApprox

/-! Smooth compact-support approximation inside the *same* spatial interval.
This is the support-preserving step needed before mean correction. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A continuous scalar function already compactly supported strictly inside
the spatial domain admits a smooth test approximation with the same support
restriction and arbitrarily small pointwise error. -/
theorem oneDimFENodalHat_continuousCompact_exists_smoothApprox_internal
    {A B : ℝ} {f : ℝ → ℝ}
    (hfcont : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupp : tsupport f ⊆ Ioo A B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : TestFunction (⟨Ioo A B, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      ∀ x : ℝ, dist (f x) (g x) ≤ ε := by
  obtain ⟨g, hgdiff, hgclose, hgsupp⟩ :=
    hfcont.exists_contDiff_approx ⊤ (ε := fun _ => ε) (by fun_prop)
      (by intro; exact hε)
  have hgcompact : HasCompactSupport g := hfcompact.mono hgsupp
  have hgts : tsupport g ⊆ tsupport f := closure_mono hgsupp
  refine ⟨⟨g,hgdiff,hgcompact,hgts.trans hfsupp⟩,?_⟩
  intro x
  change dist (f x) (g x) ≤ ε
  simpa only [dist_comm] using (hgclose x).le

end SpaceTimeOptimality.Optimality
