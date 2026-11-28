module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCompleteInternal
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Normed.Operator.Mul

public section

open TopologicalSpace MeasureTheory
open scoped Convolution

namespace SpaceTimeOptimality.Optimality

/-- Zero extension of an actual `L²(0,T;V)` representative is a whole-line
Bochner `L²` function. This is a statement about the AE class, not a choice of
canonical pointwise representative. -/
theorem heatTimeL2V_zeroExtension_memLp_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd) :
    MemLp ((Set.Ioo (0 : ℝ) tEnd.val).indicator
      (show ℝ → SpatialH10 n Ω from
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from u)))
      2 volume := by
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
    (Lp.memLp (show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) from u))

/-- The same exact zero extension is locally Bochner integrable, as required
by Mathlib's compact-kernel convolution differentiation theorem. -/
theorem heatTimeL2V_zeroExtension_locallyIntegrable_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd) :
    LocallyIntegrable ((Set.Ioo (0 : ℝ) tEnd.val).indicator
      (show ℝ → SpatialH10 n Ω from
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from u))) volume := by
  exact (heatTimeL2V_zeroExtension_memLp_internal n Ω tEnd u).locallyIntegrable
    (by norm_num)

/-- For the actual spatial `V` carrier, differentiation of convolution with
a compactly supported `C¹` scalar kernel acts on the kernel. This is the
smoothness half of time mollification, before identifying the weak derivative. -/
theorem heatSpatialH10_scalarKernelConvolution_hasDerivAt_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ) (hρ' : ContDiff ℝ 1 ρ)
    (f : ℝ → SpatialH10 n Ω) (hf : LocallyIntegrable f volume) (t : ℝ) :
    HasDerivAt
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      ((deriv ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) t) t := by
  exact hρ.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ' hf t

/-- A compactly supported smooth scalar kernel gives a genuinely smooth
`V`-valued convolution whenever its input is locally Bochner integrable. -/
theorem heatSpatialH10_scalarKernelConvolution_contDiff_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hρ' : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (f : ℝ → SpatialH10 n Ω) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  exact hρ.contDiff_convolution_left (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ' hf

/-- Convolution of the actual time-L² value class's zero extension with a
compactly supported smooth scalar kernel is a smooth `V`-valued function. -/
theorem heatTimeL2V_zeroExtension_convolution_contDiff_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd)
    (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hρ' : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show ℝ → SpatialH10 n Ω from
            (show Lp (SpatialH10 n Ω) 2
              (volume.restrict (Set.Ioo 0 tEnd.val)) from u)))) := by
  exact heatSpatialH10_scalarKernelConvolution_contDiff_internal n Ω ρ hρ hρ'
    _ (heatTimeL2V_zeroExtension_locallyIntegrable_internal n Ω tEnd u)

/-- The time derivative of that actual smooth zero-extension convolution is
convolution with the differentiated kernel. The separate weak-derivative
identification with the graph's `du` is still required. -/
theorem heatTimeL2V_zeroExtension_convolution_hasDerivAt_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd)
    (ρ : ℝ → ℝ) (hρ : HasCompactSupport ρ) (hρ' : ContDiff ℝ 1 ρ)
    (t : ℝ) :
    HasDerivAt
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show ℝ → SpatialH10 n Ω from
            (show Lp (SpatialH10 n Ω) 2
              (volume.restrict (Set.Ioo 0 tEnd.val)) from u))))
      ((deriv ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show ℝ → SpatialH10 n Ω from
            (show Lp (SpatialH10 n Ω) 2
              (volume.restrict (Set.Ioo 0 tEnd.val)) from u)))) t) t := by
  exact heatSpatialH10_scalarKernelConvolution_hasDerivAt_internal n Ω ρ hρ hρ'
    _ (heatTimeL2V_zeroExtension_locallyIntegrable_internal n Ω tEnd u) t

end SpaceTimeOptimality.Optimality
