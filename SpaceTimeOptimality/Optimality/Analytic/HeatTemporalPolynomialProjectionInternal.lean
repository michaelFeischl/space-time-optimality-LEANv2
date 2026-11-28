module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalRangeInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Closed temporal polynomial subspace and canonical orthogonal projection
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The degree-bounded polynomial evaluation from its complete finite
product of spatial `L²` coefficients is continuous. -/
noncomputable def heatTemporalPolynomial_coeffEvalCLM_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) :
    (Fin (j + 1) → SpatialL2 n Ω) →L[ℝ]
      Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) :=
  (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b).mkContinuous
    (Real.sqrt (∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
      ∂(volume.restrict (Ioo a b))))
    (fun c => heatTemporalPolynomial_evalLp_upper_norm_internal n Ω j a b c)

/-- The actual temporal polynomial `Lp` image is a closed real subspace.
The spatial `L²` coefficient carrier is allowed to be infinite-dimensional. -/
noncomputable def heatTemporalPolynomial_closedSubmodule_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ClosedSubmodule ℝ (Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b))) :=
  ⟨(heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b).range,
    by
      change IsClosed (Set.range (fun c : Fin (j + 1) → SpatialL2 n Ω =>
        (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b))
      exact heatTemporalPolynomial_evalLp_closed_range_internal n Ω j a b hab⟩

/-- Canonical temporal `L²` orthogonal projection onto the exact
degree-`≤j` polynomial image on a positive physical time slab. -/
noncomputable def heatTemporalPolynomial_orthogonalProjection_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) := by
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  letI : CompleteSpace (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  exact (heatTemporalPolynomial_closedSubmodule_internal n Ω j a b hab).starProjection

end SpaceTimeOptimality.Optimality
