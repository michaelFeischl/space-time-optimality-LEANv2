module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphValueH

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphInternal
public import Mathlib.MeasureTheory.Measure.OpenPos

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The `L²(H)` class is the value embedding of the `L²(V)` class almost everywhere. -/
theorem heatWeakTimeGraphValueHInternal_ae
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tEnd.val)),
      (heatWeakTimeGraphValueHInternal n Ω tEnd u) t =
        (spatialH10ValueContinuousInternal n Ω)
          ((show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from u.val) t) := by
  exact (spatialH10ValueContinuousInternal n Ω).coeFn_compLp u.val

/-- Any two continuous `H` representatives of the graph value agree even at
both time endpoints. Existence of such a representative is a separate theorem. -/
theorem heatWeakTimeGraphValueHInternal_continuousRepresentative_unique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd)
    (r s : ℝ → SpatialL2 n Ω)
    (hr : ContinuousOn r (Set.Icc 0 tEnd.val))
    (hs : ContinuousOn s (Set.Icc 0 tEnd.val))
    (hr_ae : (heatWeakTimeGraphValueHInternal n Ω tEnd u : ℝ → SpatialL2 n Ω)
      =ᵐ[volume.restrict (Set.Ioo 0 tEnd.val)] r)
    (hs_ae : (heatWeakTimeGraphValueHInternal n Ω tEnd u : ℝ → SpatialL2 n Ω)
      =ᵐ[volume.restrict (Set.Ioo 0 tEnd.val)] s) :
    Set.EqOn r s (Set.Icc 0 tEnd.val) := by
  have hrs : r =ᵐ[volume.restrict (Set.Ioo 0 tEnd.val)] s :=
    hr_ae.symm.trans hs_ae
  have hIoo : Set.EqOn r s (Set.Ioo 0 tEnd.val) :=
    Measure.eqOn_Ioo_of_ae_eq volume hrs
      (hr.mono Set.Ioo_subset_Icc_self)
      (hs.mono Set.Ioo_subset_Icc_self)
  apply hIoo.of_subset_closure hr hs Set.Ioo_subset_Icc_self
  rw [closure_Ioo (ne_of_lt tEnd.property)]

end SpaceTimeOptimality.Optimality
