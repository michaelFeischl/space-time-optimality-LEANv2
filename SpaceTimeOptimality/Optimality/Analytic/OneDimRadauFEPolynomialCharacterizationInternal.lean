module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal

/-!
# FE-valued temporal polynomials on a one-dimensional actual spatial mesh

Membership of every temporal coefficient in the fixed slab's conforming
spatial FE space is equivalent to FE-valued evaluation throughout a nonempty
time interval. This is a proof-only bridge for the source's local polynomial
space; it does not define an `L²` class or a trial space.
-/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- On a positive time interval, a temporal polynomial is FE-valued exactly
when all of its coefficients belong to the same one-dimensional spatial FE
space. -/
theorem oneDimRadauPolynomial_coeff_mem_iff_eval_mem_Ioo_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (P : PolynomialModule ℝ
      (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain))
    (a b : ℝ) (hab : a < b) :
    (∀ m : ℕ, P.coeff m ∈ oneDimConformingFESpace domain rootCount p M) ↔
      (∀ t ∈ Ioo a b,
        PolynomialModule.eval t P ∈
          oneDimConformingFESpace domain rootCount p M) := by
  let S := oneDimConformingFESpaceSubmodule domain rootCount p M
  have hmem (x : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
      x ∈ S ↔ x ∈ oneDimConformingFESpace domain rootCount p M := by
    change x ∈ (S : Set _) ↔ _
    rw [show (S : Set _) = oneDimConformingFESpace domain rootCount p M from
      oneDimConformingFESpaceSubmodule_coe domain rootCount p M]
  constructor
  · intro hcoeff t _
    have hS : ∀ m : ℕ, P.coeff m ∈ S := by
      intro m
      exact (hmem _).2 (hcoeff m)
    have ht := heatPolynomialModule_eval_mem_submodule_internal S P hS t
    exact (hmem _).1 ht
  · intro heval m
    have hS : ∀ t ∈ Ioo a b, PolynomialModule.eval t P ∈ S := by
      intro t ht
      exact (hmem _).2 (heval t ht)
    have hm := heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal
      S P a b hab hS m
    exact (hmem _).1 hm

end SpaceTimeOptimality.Optimality
