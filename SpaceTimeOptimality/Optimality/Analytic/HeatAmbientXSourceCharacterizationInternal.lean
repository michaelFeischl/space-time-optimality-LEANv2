module

public import SpaceTimeOptimality.Optimality.Analytic.HeatFTCPivotHTraceZeroInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairsDerivativeUniqueInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The proposed same-value FTC intersection condition is equivalent to the
actual compact-test weak time-derivative relation, with the same `L²(V)`
value class and no additional regularity premise. -/
theorem heatAmbientXFTCIntersection_iff_weakDerivative_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd) :
    (∃ p : HeatBochnerH1VDualFTCPairs n Ω tEnd,
      p.val.1 = heatTimePivotLpInternal n Ω tEnd u) ↔
    (∃ du : HeatTimeL2VDual n Ω tEnd,
      HasHeatWeakTimeDerivativeInternal n Ω tEnd u du) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val.2, heatFTC_pivot_weak_internal n Ω tEnd u p hp⟩
  · rintro ⟨du, hdu⟩
    have hFTC := (heatWeakTimeDerivative_iff_VDualFTC_internal
      n Ω tEnd u du).mp hdu
    exact ⟨⟨(heatTimePivotLpInternal n Ω tEnd u, du), hFTC⟩, rfl⟩

/-- Any two FTC pairs over the same proposed ambient-X value have the same
actual `L²(V*)` derivative class. -/
theorem heatAmbientXFTCIntersection_derivative_unique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd)
    (p q : HeatBochnerH1VDualFTCPairs n Ω tEnd)
    (hp : p.val.1 = heatTimePivotLpInternal n Ω tEnd u)
    (hq : q.val.1 = heatTimePivotLpInternal n Ω tEnd u) :
    p.val.2 = q.val.2 :=
  heatBochnerH1VDualFTCPairs_derivative_unique_internal
    n Ω tEnd p q (hp.trans hq.symm)

/-- The complete FTC pair itself is uniquely determined by the proposed
same-value ambient-X element; its representative is still an existential
property of that pair, not a stored extra field. -/
theorem heatAmbientXFTCIntersection_pair_unique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd)
    (p q : HeatBochnerH1VDualFTCPairs n Ω tEnd)
    (hp : p.val.1 = heatTimePivotLpInternal n Ω tEnd u)
    (hq : q.val.1 = heatTimePivotLpInternal n Ω tEnd u) :
    p = q := by
  apply Subtype.ext
  apply Prod.ext
  · exact hp.trans hq.symm
  · exact heatAmbientXFTCIntersection_derivative_unique_internal
      n Ω tEnd u p q hp hq

/-- Equivalently, a value belongs to the proposed ambient intersection
exactly when it has one unique finite-interval FTC pair over its pivot. -/
theorem heatAmbientXFTCIntersection_existsUnique_iff_weakDerivative_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd) :
    (∃! p : HeatBochnerH1VDualFTCPairs n Ω tEnd,
      p.val.1 = heatTimePivotLpInternal n Ω tEnd u) ↔
    (∃ du : HeatTimeL2VDual n Ω tEnd,
      HasHeatWeakTimeDerivativeInternal n Ω tEnd u du) := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact (heatAmbientXFTCIntersection_iff_weakDerivative_internal
      n Ω tEnd u).mp ⟨p, hp⟩
  · intro h
    obtain ⟨p, hp⟩ := (heatAmbientXFTCIntersection_iff_weakDerivative_internal
      n Ω tEnd u).mpr h
    exact ⟨p, hp, fun q hq =>
      heatAmbientXFTCIntersection_pair_unique_internal n Ω tEnd u q p hq hp⟩

end SpaceTimeOptimality.Optimality
