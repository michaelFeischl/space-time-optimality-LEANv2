module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingFunctionalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationPrimitiveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal

/-! The actual dual functional of a piecewise affine parabolic trial is
piecewise affine too, and temporal polynomial projection reproduces it. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- A genuine L² class with a degree-bounded polynomial representative is
fixed by the full Hilbert-valued temporal projection. -/
theorem heatHilbertSlabPolynomialProjection_eq_self_of_ae_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (a b : ℝ) (hab : a < b)
    (P : PolynomialModule ℝ E) (hP : ∀ m, k < m → P.coeff m = 0)
    (z : Lp E 2 (volume.restrict (Ioo a b)))
    (hz : ⇑z =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t P) :
    heatHilbertSlabPolynomialProjection_internal k a b hab z = z := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k a b hab
  change S.starProjection z = z
  apply S.toSubmodule.starProjection_eq_self_iff.mpr
  refine ⟨fun i => P.coeff i.val, ?_⟩
  change heatHilbertSlabPolynomialEvalLp_internal k a b (fun i => P.coeff i.val) = z
  apply Lp.ext
  have h := (heatTemporalPolynomial_eval_memLp_internal
    (heatTemporalPolynomial_ofCoeffs k (fun i : Fin (k + 1) => P.coeff i.val)) a b).coeFn_toLp
  have he : (fun t => PolynomialModule.eval t
      (heatTemporalPolynomial_ofCoeffs k (fun i : Fin (k + 1) => P.coeff i.val)))
      =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t P :=
    Filter.Eventually.of_forall fun t =>
      congrArg (PolynomialModule.eval t) (heatLoadPolynomial_ofCoeffs_eq_internal P k hP)
  exact h.trans (he.trans hz.symm)

/-- For any actual parabolic X field whose slab pieces are affine, its
functional ∂ₜw + Aw has affine dual-valued polynomial representatives.
The hypotheses describe the supplied trial pieces; no equation is assumed. -/
theorem heatAffineTrialFunctional_polynomial_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0 < t}) (I : TimePartition T)
    (X : HeatAmbientXFTCIntersection n Ω T)
    (P : Fin I.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (degree : ∀ i m, 1 < m → (P i).coeff m = 0)
    (value : ∀ i, (show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 T.val)) from X.val.1) =ᵐ[volume.restrict (I.slab i)]
        fun t => PolynomialModule.eval t (P i))
    (derivative : ∀ i, ∀ᵐ t ∂volume.restrict (I.slab i),
      (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.2.val.2) t =
        ((spatialGelfandPivotCLMInternal n Ω).comp (spatialH10ValueContinuousInternal n Ω))
          (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) :
    let A := heatVariationalLaplacianInternal n Ω
    let G := (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.2.val.2) +
      A.compLp (show Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.1)
    ∃ F : Fin I.slabCount → PolynomialModule ℝ (SpatialH10Dual n Ω),
      (∀ i m, 1 < m → (F i).coeff m = 0) ∧
      (∀ i, ⇑G =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (F i)) := by
  intro A G
  let J := (spatialGelfandPivotCLMInternal n Ω).comp (spatialH10ValueContinuousInternal n Ω)
  let F (i) := PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal (P i)) +
    PolynomialModule.map ℝ A.toLinearMap (P i)
  refine ⟨F, ?_, ?_⟩
  · intro i m hm
    change J ((heatPolynomialModuleDerivativeInternal (P i)).coeff m) + A ((P i).coeff m) = 0
    rw [heatPolynomialModuleDerivative_coeff_eq_zero (P i) 1
      (fun l hl => degree i l (by omega)) m hm, degree i m hm, map_zero, map_zero, add_zero]
  · intro i
    have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    have he (t : ℝ) : PolynomialModule.eval t (F i) =
        J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))) +
          A (PolynomialModule.eval t (P i)) := by
      exact (map_add (PolynomialModule.eval t) _ _).trans (congrArg₂ (· + ·)
        (PolynomialModule.eval_map ℝ J.toLinearMap _ t)
        (PolynomialModule.eval_map ℝ A.toLinearMap (P i) t))
    filter_upwards [value i, derivative i,
      (Lp.coeFn_add (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.2.val.2)
        (A.compLp X.val.1)).filter_mono (ae_mono hμ),
      (A.coeFn_compLp X.val.1).filter_mono (ae_mono hμ)] with t hv hd hg ha
    exact hg.trans ((congrArg₂ (· + ·) hd (ha.trans (congrArg A hv))).trans (he t).symm)

end SpaceTimeOptimality.Optimality
