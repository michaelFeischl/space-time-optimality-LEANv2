module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceActualInternal

/-!
# Passing the smooth heat energy estimate to a graph limit

This internal estimate is the limit-passage step for a quantitative H trace
bound. The limits here are whole-line L² classes; identifying their norms with
the source-interval graph norms is a separate localization step.
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped Interval ENNReal Topology

namespace SpaceTimeOptimality.Optimality

/-- The cutoff reflected derivative is exactly the original derivative at
every interior source time. This is the pointwise localization needed before
restricting its whole-line L² class. -/
theorem heatCutoffReflectedDerivative_eq_original_interior_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχone : ∀ t ∈ Icc (0 : ℝ) T, χ t = 1)
    (d H : ℝ → E) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    (χ t) • (heatTimeSignedReflectedDerivativeInternal T d t) +
      (deriv χ t) • H t = d t := by
  have hχ : χ t = 1 := hχone t ⟨ht.1.le, ht.2.le⟩
  have hχderiv : deriv χ t = 0 := by
    have heq : (Ioo (0 : ℝ) T).EqOn χ (fun _ => 1) :=
      fun s hs => hχone s ⟨hs.1.le, hs.2.le⟩
    simpa using (heq.deriv isOpen_Ioo ht)
  rw [hχ, hχderiv,
    heatTimeSignedReflectedDerivativeInternal_eq_middle T hT d t ht]
  simp

/-- A strong two-component L² limit of smooth pivot-compatible pairs retains
the initial-free H energy estimate at zero. -/
theorem heatSmoothGraph_limit_energy_zero_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 volume)
    (hW : ∀ m, MemLp (w m) 2 volume)
    (hderiv : ∀ m s,
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s)
    (G : SpatialL2 n Ω)
    (U : Lp (SpatialH10 n Ω) 2 volume)
    (W : Lp (SpatialH10Dual n Ω) 2 volume)
    (hG : Tendsto (fun m =>
      (spatialH10ValueContinuousInternal n Ω) (u m 0)) atTop (𝓝 G))
    (hUlim : Tendsto (fun m => (hU m).toLp (u m)) atTop (𝓝 U))
    (hWlim : Tendsto (fun m => (hW m).toLp (w m)) atTop (𝓝 W)) :
    ‖G‖ ^ (2 : ℕ) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) * ‖U‖ ^ (2 : ℕ)) / T +
        (‖W‖ ^ (2 : ℕ) + ‖U‖ ^ (2 : ℕ)) := by
  let L := spatialH10ValueContinuousInternal n Ω
  let A : ℝ := ‖L‖ ^ (2 : ℕ)
  have hleft : Tendsto (fun m => ‖L (u m 0)‖ ^ (2 : ℕ))
      atTop (𝓝 (‖G‖ ^ (2 : ℕ))) := by
    exact (tendsto_norm.comp hG).pow 2
  have hright : Tendsto
      (fun m => (A * ‖(hU m).toLp (u m)‖ ^ (2 : ℕ)) / T +
        (‖(hW m).toLp (w m)‖ ^ (2 : ℕ) +
          ‖(hU m).toLp (u m)‖ ^ (2 : ℕ)))
      atTop (𝓝 ((A * ‖U‖ ^ (2 : ℕ)) / T +
        (‖W‖ ^ (2 : ℕ) + ‖U‖ ^ (2 : ℕ)))) := by
    have hUn : Tendsto (fun m => ‖(hU m).toLp (u m)‖ ^ (2 : ℕ))
        atTop (𝓝 (‖U‖ ^ (2 : ℕ))) := (tendsto_norm.comp hUlim).pow 2
    have hWn : Tendsto (fun m => ‖(hW m).toLp (w m)‖ ^ (2 : ℕ))
        atTop (𝓝 (‖W‖ ^ (2 : ℕ))) := (tendsto_norm.comp hWlim).pow 2
    exact ((tendsto_const_nhds.mul hUn).div_const T).add (hWn.add hUn)
  have hpoint (m : ℕ) :
      ‖L (u m 0)‖ ^ (2 : ℕ) ≤
        (A * ‖(hU m).toLp (u m)‖ ^ (2 : ℕ)) / T +
          (‖(hW m).toLp (w m)‖ ^ (2 : ℕ) +
            ‖(hU m).toLp (u m)‖ ^ (2 : ℕ)) := by
    have hd : MemLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω
          (L (deriv (u m) s))) 2 volume := by
      have heq : (fun s => spatialGelfandPivotCLMInternal n Ω
          (L (deriv (u m) s))) = w m := funext (hderiv m)
      rw [heq]
      exact hW m
    have hE := heatSmoothValue_energy_uniform_wholeLineL2_internal
      n Ω (u m) (hu m) (hU m) hd T 0 hT ⟨le_refl _, hT.le⟩
    have hDclass : hd.toLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω (L (deriv (u m) s))) =
        (hW m).toLp (w m) := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (hderiv m)
    rw [hDclass] at hE
    simpa only [L, A] using hE
  exact le_of_tendsto_of_tendsto' hleft hright hpoint

end SpaceTimeOptimality.Optimality
