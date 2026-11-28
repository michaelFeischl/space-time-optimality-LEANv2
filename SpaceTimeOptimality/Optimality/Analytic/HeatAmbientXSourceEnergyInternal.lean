module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXFTCIntersection
public import SpaceTimeOptimality.Optimality.Analytic.HeatFTCPivotHTraceZeroInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VGradientNormSqIntegralInternal

/-! The three-term squared energy printed for the source ambient trial space.
This internal scalar expression does not install a norm or completeness. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The source's derivative, spatial-gradient, and initial-H-trace squared
terms on the same ambient weak-time element. -/
noncomputable def heatAmbientXSourceEnergyInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (x : HeatAmbientXFTCIntersection n Ω tEnd) : ℝ := by
  let u : HeatTimeL2V n Ω tEnd := x.val.1
  let du : HeatTimeL2VDual n Ω tEnd := x.val.2.val.2
  let g : HeatWeakTimeGraphInternal n Ω tEnd :=
    ⟨u, ⟨du, heatFTC_pivot_weak_internal n Ω tEnd u x.val.2 x.property⟩⟩
  let GH : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) :=
    Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)
  exact ‖(show Lp (SpatialH10Dual n Ω) 2
    (volume.restrict (Ioo 0 tEnd.val)) from du)‖ ^ (2 : ℕ) +
    ‖(show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) from u)‖ ^ (2 : ℕ) +
    ‖GH ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩‖ ^ (2 : ℕ)

/-- The middle term is the actual time integral of the spatial-gradient
norm squared, with the same derivative and selected H trace as above. -/
theorem heatAmbientXSourceEnergyInternal_eq_gradient_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (x : HeatAmbientXFTCIntersection n Ω tEnd) :
    let g : HeatWeakTimeGraphInternal n Ω tEnd :=
      ⟨x.val.1, ⟨x.val.2.val.2,
        heatFTC_pivot_weak_internal n Ω tEnd x.val.1 x.val.2 x.property⟩⟩
    let GH : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) :=
      Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)
    heatAmbientXSourceEnergyInternal n Ω tEnd x =
      ‖(show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from x.val.2.val.2)‖ ^ (2 : ℕ) +
      (∫ t : ℝ,
        ‖(show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from x.val.1) t
          |>.gradient n Ω‖ ^ (2 : ℕ)
        ∂(volume.restrict (Ioo 0 tEnd.val))) +
      ‖GH ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩‖ ^ (2 : ℕ) := by
  dsimp only
  unfold heatAmbientXSourceEnergyInternal
  dsimp only
  rw [heatTimeL2V_gradient_norm_sq_integral_internal n Ω tEnd x.val.1]

/-- Each of the three genuine squared terms is nonnegative. -/
theorem heatAmbientXSourceEnergyInternal_nonneg
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (x : HeatAmbientXFTCIntersection n Ω tEnd) :
    0 ≤ heatAmbientXSourceEnergyInternal n Ω tEnd x := by
  unfold heatAmbientXSourceEnergyInternal
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end SpaceTimeOptimality.Optimality
