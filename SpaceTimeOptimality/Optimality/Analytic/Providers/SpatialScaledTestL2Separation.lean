module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestVectorL2
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Compactly supported smooth scalar tests, scaled in every Euclidean direction,
separate points of the actual vector-valued `L²(Ω)` space. -/
theorem spatialScaledTestVectorL2Separates
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {g : SpatialVectorL2 n Ω}
    (horth : ∀ (ψ : TestFunction Ω ℝ ⊤)
      (v : EuclideanSpace ℝ (Fin n.val)),
      inner ℝ g (spatialScaledTestVectorL2 n Ω ψ v) = 0 := by assumption) :
    g = 0 := by
  let E := EuclideanSpace ℝ (Fin n.val)
  let μ : Measure E := volume.restrict (Ω : Set E)
  let g' : Lp E 2 μ := g
  have hlocal : LocallyIntegrable (g' : E → E) μ :=
    (Lp.memLp g').locallyIntegrable (by norm_num)
  have hlocalOn : LocallyIntegrableOn (g' : E → E) (Ω : Set E) μ :=
    hlocal.locallyIntegrableOn _
  have hzero : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → g' x = 0 := by
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocalOn
    intro f hf_diff hf_compact hf_supp
    let ψ : TestFunction Ω ℝ ⊤ := ⟨f, hf_diff, hf_compact, hf_supp⟩
    let I : E := ∫ x, f x • g' x ∂μ
    have hscaled_continuous : Continuous (fun x => ψ x • I) :=
      ψ.continuous.smul continuous_const
    have hscaled_compact : HasCompactSupport (fun x => ψ x • I) :=
      ψ.hasCompactSupport.smul_right
    have hscaled : MemLp (fun x => ψ x • I) 2 μ :=
      hscaled_continuous.memLp_of_hasCompactSupport hscaled_compact
    have htest : spatialScaledTestVectorL2 n Ω ψ I = hscaled.toLp _ := by
      unfold spatialScaledTestVectorL2
      rfl
    have horthI := horth ψ I
    rw [htest] at horthI
    change (∫ x, inner ℝ (g' x) ((hscaled.toLp _) x) ∂μ) = 0 at horthI
    have hpair : (∫ x, inner ℝ (g' x) (f x • I) ∂μ) = 0 := by
      calc
        _ = ∫ x, inner ℝ (g' x) ((hscaled.toLp _) x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hscaled.coeFn_toLp] with x hx
          change ((hscaled.toLp _) x) = ψ x • I at hx
          rw [hx]
          rfl
        _ = 0 := horthI
    have hInt : Integrable (fun x => f x • g' x) μ :=
      hlocal.integrable_smul_left_of_hasCompactSupport hf_diff.continuous hf_compact
    have hself : inner ℝ I I = 0 := by
      calc
        inner ℝ I I = ∫ x, inner ℝ I (f x • g' x) ∂μ := by
          exact (integral_inner hInt I).symm
        _ = ∫ x, inner ℝ (g' x) (f x • I) ∂μ := by
          congr 1
          funext x
          simp only [inner_smul_right]
          rw [real_inner_comm]
        _ = 0 := hpair
    simpa only [ψ, TestFunction.coe_mk] using
      (inner_self_eq_zero.mp hself : I = 0)
  have hmem : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) :=
    self_mem_ae_restrict Ω.isOpen.measurableSet
  have hzero' : ∀ᵐ x ∂μ, g' x = 0 := by
    filter_upwards [hzero, hmem] with x hx hxm
    exact hx hxm
  change g' = 0
  apply Lp.ext
  filter_upwards [hzero', Lp.coeFn_zero E 2 μ] with x hx hz
  exact hx.trans hz.symm


end SpaceTimeOptimality.Optimality.Provider
