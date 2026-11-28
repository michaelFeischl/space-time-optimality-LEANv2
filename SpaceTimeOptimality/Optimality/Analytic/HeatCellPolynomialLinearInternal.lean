module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialUniquenessInternal

/-! Linear recovery of a cell polynomial from the physical FE value germ.
The range premise is discharged from the installed FE condition at each
actual simplex in the spatial specialization. -/

public section

open Set MeasureTheory Filter TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q})
    (T : Set (EuclideanSpace ℝ (Fin n.val)))

/-- The inverse of the injective polynomial-germ map on its range,
composed with the FE value germ. -/
noncomputable def heatCellPolynomialLinearOfRangeInternal
    (S : Submodule ℝ (SpatialH10 n Ω))
    (hS : ∀ u : S,
      heatCellSobolevValueGermInternal n Ω T u.val ∈
        LinearMap.range (heatCellPolynomialValueGermInternal n Ω p T))
    (hT : Function.Injective (heatCellPolynomialValueGermInternal n Ω p T)) :
    S →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val := by
  let L := heatCellPolynomialValueGermInternal n Ω p T
  let E : MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val ≃ₗ[ℝ]
      LinearMap.range L :=
    LinearEquiv.ofBijective L.rangeRestrict ⟨fun _ _ h => hT (congrArg Subtype.val h),
      fun y => by obtain ⟨q,hq⟩ := y.property; exact ⟨q, Subtype.ext hq⟩⟩
  let G : S →ₗ[ℝ] LinearMap.range L :=
    ((heatCellSobolevValueGermInternal n Ω T).comp S.subtype).codRestrict
      (LinearMap.range L) hS
  exact E.symm.toLinearMap.comp G

/-- Recovery has exactly the original almost-everywhere value germ. -/
theorem heatCellPolynomialLinearOfRange_germ_internal
    (S : Submodule ℝ (SpatialH10 n Ω))
    (hS : ∀ u : S,
      heatCellSobolevValueGermInternal n Ω T u.val ∈
        LinearMap.range (heatCellPolynomialValueGermInternal n Ω p T))
    (hT : Function.Injective (heatCellPolynomialValueGermInternal n Ω p T))
    (u : S) :
    heatCellPolynomialValueGermInternal n Ω p T
      (heatCellPolynomialLinearOfRangeInternal n Ω p T S hS hT u) =
      heatCellSobolevValueGermInternal n Ω T u.val := by
  let L := heatCellPolynomialValueGermInternal n Ω p T
  let E : MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val ≃ₗ[ℝ]
      LinearMap.range L :=
    LinearEquiv.ofBijective L.rangeRestrict ⟨fun _ _ h => hT (congrArg Subtype.val h),
      fun y => by obtain ⟨q,hq⟩ := y.property; exact ⟨q, Subtype.ext hq⟩⟩
  change L (E.symm (((heatCellSobolevValueGermInternal n Ω T).comp S.subtype).codRestrict
    (LinearMap.range L) hS u)) = _
  have h := E.apply_symm_apply (((heatCellSobolevValueGermInternal n Ω T).comp S.subtype).codRestrict
    (LinearMap.range L) hS u)
  exact congrArg Subtype.val h

end SpaceTimeOptimality.Optimality
