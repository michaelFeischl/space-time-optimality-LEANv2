module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralModesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

/-! Each projected comparison slab polynomial is an actual polynomial
with coefficients in its core FE space and the same temporal degree bound. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

theorem planeNVBSpatialTransfer_corePolynomial_internal (k : ℕ)
    (w : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hk : ∀ l,k<l → w.coeff l=0) :
    let b := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap w
    (∀ l,k<l → b.coeff l=0) ∧
      ∀ t : ℝ,PolynomialModule.eval t b=M.massProjectorInternal p (PolynomialModule.eval t w) := by
  intro b
  refine ⟨?_,PolynomialModule.eval_map ℝ (M.massProjectorInternal p).toLinearMap w⟩
  intro l hl
  change M.massProjectorInternal p (w.coeff l)=0
  rw [hk l hl,map_zero]

end SpaceTimeOptimality.Optimality
