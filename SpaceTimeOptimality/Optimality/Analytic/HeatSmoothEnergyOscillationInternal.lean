module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothEnergyL2BoundInternal

/-!
# Initial-value-free smooth H-energy bound

An averaged low-energy time replaces the uncontrolled initial value in the
smooth Gelfand-triple energy estimate.
-/

public section

open TopologicalSpace MeasureTheory
open scoped Interval

namespace SpaceTimeOptimality.Optimality

private theorem continuous_exists_le_interval_average
    (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (hT : 0 < T) :
    ∃ s ∈ Set.Icc (0 : ℝ) T,
      f s ≤ (∫ x in (0 : ℝ)..T, f x) / T := by
  obtain ⟨s, hs, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hf.continuousOn
  refine ⟨s, hs, ?_⟩
  have hmono : (∫ x in (0 : ℝ)..T, f s) ≤
      ∫ x in (0 : ℝ)..T, f x :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
      (hf.intervalIntegrable 0 T) (fun x hx => hmin hx)
  have hmul : T * f s ≤ ∫ x in (0 : ℝ)..T, f x := by
    simpa using hmono
  exact (le_div_iff₀ hT).2 (by simpa only [mul_comm] using hmul)

private theorem continuous_energy_le_at_of_integral_deriv_bound
    (E p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (T : ℝ)
    (hfund : ∀ x : ℝ, (∫ y in (0 : ℝ)..x, p y) = E x - E 0)
    (hpq : ∀ x : ℝ, |p x| ≤ q x) (hq0 : ∀ x : ℝ, 0 ≤ q x)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    E t ≤ E s + ∫ x in (0 : ℝ)..T, q x := by
  have hdiff (a b : ℝ) : (∫ x in a..b, p x) = E b - E a := by
    have hadd : (∫ x in (0 : ℝ)..a, p x) +
        (∫ x in a..b, p x) = ∫ x in (0 : ℝ)..b, p x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hp.intervalIntegrable 0 a) (hp.intervalIntegrable a b)
    rw [hfund a, hfund b] at hadd
    linarith
  by_cases hst : s ≤ t
  · have hmono : (∫ x in s..t, p x) ≤ ∫ x in s..t, q x :=
      intervalIntegral.integral_mono hst (hp.intervalIntegrable s t)
        (hq.intervalIntegrable s t)
        (fun x => (le_abs_self (p x)).trans (hpq x))
    have hqbound : (∫ x in s..t, q x) ≤ ∫ x in (0 : ℝ)..T, q x :=
      intervalIntegral.integral_mono_interval hs.1 hst ht.2
        (Filter.Eventually.of_forall hq0) (hq.intervalIntegrable 0 T)
    rw [hdiff s t] at hmono
    linarith
  · have hts : t ≤ s := le_of_not_ge hst
    have hmono : (∫ x in t..s, -p x) ≤ ∫ x in t..s, q x :=
      intervalIntegral.integral_mono hts (hp.neg.intervalIntegrable t s)
        (hq.intervalIntegrable t s)
        (fun x => (neg_le_abs (p x)).trans (hpq x))
    have hqbound : (∫ x in t..s, q x) ≤ ∫ x in (0 : ℝ)..T, q x :=
      intervalIntegral.integral_mono_interval ht.1 hts hs.2
        (Filter.Eventually.of_forall hq0) (hq.intervalIntegrable 0 T)
    rw [intervalIntegral.integral_neg, hdiff t s] at hmono
    linarith

/-- For smooth V-valued time functions, the H-energy at every time is bounded
without an initial-value term by the two exact interval L² squared integrals. -/
theorem heatSmoothValue_energy_uniform_initial_free
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T t : ℝ) (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ 2 *
        ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2) / T +
      ∫ s in (0 : ℝ)..T,
        (‖spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ 2 +
          ‖u s‖ ^ 2) := by
  let L := spatialH10ValueContinuousInternal n Ω
  let E : ℝ → ℝ := fun s => ‖L (u s)‖ ^ 2
  let p : ℝ → ℝ := fun s =>
    2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω (L (deriv u s))) (u s)
  let q : ℝ → ℝ := fun s =>
    ‖spatialGelfandPivotCLMInternal n Ω (L (deriv u s))‖ ^ 2 + ‖u s‖ ^ 2
  have hE : Continuous E := by dsimp [E, L]; fun_prop (disch := assumption)
  have hp : Continuous p := by dsimp [p, L]; fun_prop (disch := assumption)
  have hq : Continuous q := by dsimp [q, L]; fun_prop (disch := assumption)
  have hfund (x : ℝ) : (∫ y in (0 : ℝ)..x, p y) = E x - E 0 := by
    simpa only [p, E, L] using heatSmoothValue_energy_integral_dual n Ω u hu x
  have hpq (x : ℝ) : |p x| ≤ q x := by
    exact heatSmoothValue_pivot_duality_bound_sq n Ω (u x) (deriv u x)
  have hq0 (x : ℝ) : 0 ≤ q x := by dsimp [q]; positivity
  obtain ⟨s, hs, hmean⟩ :=
    continuous_exists_le_interval_average E hE T hT
  have hosc : E t ≤ E s + ∫ x in (0 : ℝ)..T, q x :=
    continuous_energy_le_at_of_integral_deriv_bound E p q hp hq T
      hfund hpq hq0 hs ht
  have hF : Continuous (fun x : ℝ => ‖u x‖ ^ 2) := by
    fun_prop (disch := assumption)
  have hpoint (x : ℝ) : E x ≤ ‖L‖ ^ 2 * ‖u x‖ ^ 2 := by
    have hnorm := L.le_opNorm (u x)
    dsimp [E]
    calc
      ‖L (u x)‖ ^ 2 ≤ (‖L‖ * ‖u x‖) ^ 2 := by gcongr
      _ = ‖L‖ ^ 2 * ‖u x‖ ^ 2 := by ring
  have hint : (∫ x in (0 : ℝ)..T, E x) ≤
      ‖L‖ ^ 2 * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2 := by
    have hh : (∫ x in (0 : ℝ)..T, E x) ≤
        ∫ x in (0 : ℝ)..T, ‖L‖ ^ 2 * ‖u x‖ ^ 2 :=
      intervalIntegral.integral_mono hT.le
      (hE.intervalIntegrable 0 T)
      ((continuous_const.mul hF).intervalIntegrable 0 T) hpoint
    simpa only [intervalIntegral.integral_const_mul] using hh
  have hdiv : (∫ x in (0 : ℝ)..T, E x) / T ≤
      (‖L‖ ^ 2 * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2) / T :=
    div_le_div_of_nonneg_right hint hT.le
  have hbound : E t ≤
      (‖L‖ ^ 2 * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2) / T +
        ∫ x in (0 : ℝ)..T, q x := by
    linarith
  simpa only [E, q, L] using hbound

/-- The same initial-value-free bound uniformly over the complete closed
source time interval, including both endpoints. -/
theorem heatSmoothValue_energy_sSup_initial_free
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T : ℝ) (hT : 0 < T) :
    sSup ((fun t : ℝ =>
      ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2) ''
        Set.Icc 0 T) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ 2 *
        ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2) / T +
      ∫ s in (0 : ℝ)..T,
        (‖spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ 2 +
          ‖u s‖ ^ 2) := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact heatSmoothValue_energy_uniform_initial_free n Ω u hu T t hT ht

end SpaceTimeOptimality.Optimality
