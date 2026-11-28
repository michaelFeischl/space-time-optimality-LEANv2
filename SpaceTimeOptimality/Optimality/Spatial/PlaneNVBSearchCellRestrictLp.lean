module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The `L²` restriction contraction between two ordered measures. It sends
an `L²` class to the class of the same representative under the smaller
measure. -/

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The L² restriction contraction for two ordered measures, preserving
the actual representative almost everywhere in the smaller measure. -/
noncomputable def planeNVBSearchCellRestrictLpInternal {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ν ≤ μ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 μ →L[ℝ] Lp E 2 ν := by
  let R (g : Lp E 2 μ) := ((Lp.memLp g).mono_measure h).toLp g
  have hR (g : Lp E 2 μ) : ⇑(R g)=ᵐ[ν] g := ((Lp.memLp g).mono_measure h).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν := {
    toFun := R
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hR (f+g),(Lp.coeFn_add f g).filter_mono (ae_mono h),Lp.coeFn_add (R f) (R g),
        hR f,hR g] with x hv ha hw hf hg
      simp only [hv,ha,hw,Pi.add_apply,hf,hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hR (c • f),(Lp.coeFn_smul c f).filter_mono (ae_mono h),
        Lp.coeFn_smul c (R f),hR f] with x hv ha hw hf
      simpa only [Pi.smul_apply,RingHom.id_apply] using hv.trans (ha.trans ((congrArg (c • ·) hf.symm).trans hw.symm)) }
  exact L.mkContinuous 1 fun g => by
    change ‖((Lp.memLp g).mono_measure h).toLp g‖≤1*‖g‖
    rw [one_mul,Lp.norm_toLp,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne (eLpNorm_mono_measure g h)

end SpaceTimeOptimality.Optimality
