module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The conforming FE polynomial predicate has the same truth value for any
`L²` representative of the nominal value as for Mathlib's chosen `Lp`
representative. -/
theorem oneDimConformingFESpace_iff_representative
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : MemLp g 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))))
    (hclass : hg.toLp g = u.value.val) :
    u ∈ oneDimConformingFESpace domain rootCount p M ↔
      ∀ T ∈ M.cells, ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
        ∀ᵐ x ∂((volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
          T.oneDimClosedCell), g x = q.1.eval (x 0) := by
  let f : Lp ℝ 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    u.value.val
  have hfg : (f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))] g := by
    have heq : hg.toLp g = f := hclass
    rw [← heq]
    exact hg.coeFn_toLp
  exact oneDimFE_polynomial_representative_congr domain rootCount p M hfg

end SpaceTimeOptimality.Optimality
