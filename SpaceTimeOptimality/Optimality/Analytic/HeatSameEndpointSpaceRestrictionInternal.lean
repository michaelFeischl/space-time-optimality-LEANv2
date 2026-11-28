module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjectionIff
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-! Spatial bounded maps commute with endpoint-complement projection in time. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem endpointPolynomial_evalLp_compLp
    {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Z →L[ℝ] W) (a b : ℝ) (hab : a < b) (P : PolynomialModule ℝ Z) :
    A.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P) =
      heatPolynomialModule_evalLp_Ioc_internal a b hab
        (PolynomialModule.map ℝ A.toLinearMap P) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P),
    (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal
      (PolynomialModule.map ℝ A.toLinearMap P) a b hab).coeFn_toLp] with t ht hP hQ
  change heatPolynomialModule_evalLp_Ioc_internal a b hab P t = PolynomialModule.eval t P at hP
  change heatPolynomialModule_evalLp_Ioc_internal a b hab (PolynomialModule.map ℝ A.toLinearMap P) t =
    PolynomialModule.eval t (PolynomialModule.map ℝ A.toLinearMap P) at hQ
  rw [ht, hP, hQ]
  exact (PolynomialModule.eval_map ℝ A.toLinearMap P t).symm

private theorem endpointLp_inner_compLp_adjoint
    {Z W : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : Z →L[ℝ] W) (a b : ℝ) (hab : a < b)
    (f : Lp Z 2 (volume.restrict (Ioc a b)))
    (g : Lp W 2 (volume.restrict (Ioc a b))) :
    ⟪A.compLp f, g⟫_ℝ = ⟪f, A.adjoint.compLp g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLp f, A.adjoint.coeFn_compLp g] with t ht hu
  rw [ht, hu]
  exact (ContinuousLinearMap.adjoint_inner_right A (f t) (g t)).symm

/-- Any bounded real linear spatial map commutes with the exact temporal
projection onto the orthogonal complement of right-endpoint-zero
degree-at-most-`k` polynomial classes, on the physical half-open slab. -/
theorem heatEndpointComplementProjection_compLp_internal
    {Z W : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : Z →L[ℝ] W) (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    heatEndpointComplementProjection W a b hab k (A.compLp g) =
      A.compLp (heatEndpointComplementProjection Z a b hab k g) := by
  let PZ := heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k
  let PW := heatEndpointZeroTemporalPolynomialSubmodule W a b hab k
  let EZ := heatEndpointComplementProjection Z a b hab k
  let EW := heatEndpointComplementProjection W a b hab k
  let A₂ : Lp Z 2 (volume.restrict (Ioc a b)) →L[ℝ]
      Lp W 2 (volume.restrict (Ioc a b)) := A.compLpL 2 (volume.restrict (Ioc a b))
  let L := EW.comp A₂
  have hker : PZ ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hdeg,hzero,rfl⟩
    let q' := PolynomialModule.map ℝ A.toLinearMap q
    have hdeg' : ∀ m, k < m → q'.coeff m = 0 := by
      intro m hm
      change A (q.coeff m) = 0
      rw [hdeg m hm, map_zero]
    have hzero' : PolynomialModule.eval b q' = 0 := by
      calc
        PolynomialModule.eval b q' = A (PolynomialModule.eval b q) :=
          PolynomialModule.eval_map ℝ A.toLinearMap q b
        _ = 0 := by rw [hzero, map_zero]
    have hmem : heatPolynomialModule_evalLp_Ioc_internal a b hab q' ∈ PW :=
      Submodule.subset_span ⟨q',hdeg',hzero',rfl⟩
    change EW (A.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab q)) = 0
    rw [endpointPolynomial_evalLp_compLp A a b hab q]
    change PWᗮ.starProjection (heatPolynomialModule_evalLp_Ioc_internal a b hab q') = 0
    exact PW.starProjection_orthogonal_apply_eq_zero hmem
  have hclosure : g - EZ g ∈ PZ.topologicalClosure := by
    rw [← PZ.orthogonal_orthogonal_eq_closure]
    exact PZᗮ.sub_starProjection_mem_orthogonal g
  have hzeroL : L (g - EZ g) = 0 :=
    PZ.topologicalClosure_minimal hker L.isClosed_ker hclosure
  have horth : ∀ q : PolynomialModule ℝ W,
      (∀ m : ℕ, k < m → q.coeff m = 0) → PolynomialModule.eval b q = 0 →
      ⟪A.compLp (EZ g), heatPolynomialModule_evalLp_Ioc_internal a b hab q⟫_ℝ = 0 := by
    intro q hdeg hzero
    let q' := PolynomialModule.map ℝ A.adjoint.toLinearMap q
    have hdeg' : ∀ m, k < m → q'.coeff m = 0 := by
      intro m hm
      change A.adjoint (q.coeff m) = 0
      rw [hdeg m hm, map_zero]
    have hzero' : PolynomialModule.eval b q' = 0 := by
      calc
        PolynomialModule.eval b q' = A.adjoint (PolynomialModule.eval b q) :=
          PolynomialModule.eval_map ℝ A.adjoint.toLinearMap q b
        _ = 0 := by rw [hzero, map_zero]
    have hz := ((heatEndpointComplementProjection_eq_iff Z a b hab k g (EZ g)).mp rfl).1
      q' hdeg' hzero'
    calc
      ⟪A.compLp (EZ g), heatPolynomialModule_evalLp_Ioc_internal a b hab q⟫_ℝ =
          ⟪EZ g, A.adjoint.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab q)⟫_ℝ :=
        endpointLp_inner_compLp_adjoint A a b hab (EZ g) _
      _ = ⟪EZ g, heatPolynomialModule_evalLp_Ioc_internal a b hab q'⟫_ℝ := by
        rw [endpointPolynomial_evalLp_compLp A.adjoint a b hab q]
      _ = 0 := hz
  have hfix : A.compLp (EZ g) = EW (A.compLp (EZ g)) :=
    (heatEndpointComplementProjection_eq_iff W a b hab k _ _).mpr
      ⟨horth, by simp⟩
  change EW (A₂ g) = A₂ (EZ g)
  have hzero : EW (A.compLp (g - EZ g)) = 0 := hzeroL
  change EW (A₂ (g - EZ g)) = 0 at hzero
  change A₂ (EZ g) = EW (A₂ (EZ g)) at hfix
  calc
    EW (A₂ g) = EW (A₂ (g - EZ g) + A₂ (EZ g)) := by
      congr 1
      rw [← map_add, sub_add_cancel]
    _ = EW (A₂ (g - EZ g)) + EW (A₂ (EZ g)) := map_add _ _ _
    _ = A₂ (EZ g) := by rw [hzero, ← hfix, zero_add]

/-- Restriction of a physical one-dimensional cell `L²` class to a contained
subcell, retaining its actual Lebesgue `L²` norm and a.e. values. -/
noncomputable def oneDimSubcellL2RestrictionInternal (T J : SpatialInterval)
    (hJ : J.oneDimClosedCell ⊆ T.oneDimClosedCell) :
    Lp ℝ 2 (volume.restrict T.oneDimClosedCell) →L[ℝ]
      Lp ℝ 2 (volume.restrict J.oneDimClosedCell) := by
  let μ := volume.restrict T.oneDimClosedCell
  let ν := volume.restrict J.oneDimClosedCell
  have hle : ν ≤ μ := Measure.restrict_mono_set volume hJ
  let r (f : Lp ℝ 2 μ) : Lp ℝ 2 ν := ((Lp.memLp f).mono_measure hle).toLp f
  have hr (f : Lp ℝ 2 μ) : ⇑(r f) =ᵐ[ν] f := MemLp.coeFn_toLp _
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν := {
    toFun := r
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hr (f+g), (Lp.coeFn_add f g).filter_mono (ae_mono hle),
        Lp.coeFn_add (r f) (r g), hr f, hr g] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply]
    map_smul' := by
      intro s f
      apply Lp.ext
      filter_upwards [hr (s • f), (Lp.coeFn_smul s f).filter_mono (ae_mono hle),
        Lp.coeFn_smul s (r f), hr f] with x h₁ h₂ h₃ h₄
      simpa only [Pi.smul_apply, RingHom.id_apply] using h₁.trans
        (h₂.trans ((congrArg (s • ·) h₄.symm).trans h₃.symm)) }
  exact L.mkContinuous 1 fun f => by
    change ‖((Lp.memLp f).mono_measure hle).toLp f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure f hle)

theorem oneDimSubcellL2RestrictionInternal_ae (T J : SpatialInterval)
    (hJ : J.oneDimClosedCell ⊆ T.oneDimClosedCell)
    (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    ⇑(oneDimSubcellL2RestrictionInternal T J hJ g) =ᵐ[volume.restrict J.oneDimClosedCell] g :=
  ((Lp.memLp g).mono_measure (Measure.restrict_mono_set volume hJ)).coeFn_toLp

/-- On a physical spatial subcell, restriction of the residual commutes with
the same-time-slab endpoint complement projection. -/
theorem oneDimSubcell_endpointComplementProjection_commutes_internal
    (T J : SpatialInterval) (hJ : J.oneDimClosedCell ⊆ T.oneDimClosedCell)
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp (Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) 2
      (volume.restrict (Ioc a b))) :
    let R := oneDimSubcellL2RestrictionInternal T J hJ
    heatEndpointComplementProjection (Lp ℝ 2 (volume.restrict J.oneDimClosedCell)) a b hab k
      (R.compLp g) =
      R.compLp (heatEndpointComplementProjection
        (Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) a b hab k g) := by
  intro R
  exact heatEndpointComplementProjection_compLp_internal R a b hab k g

end SpaceTimeOptimality.Optimality
