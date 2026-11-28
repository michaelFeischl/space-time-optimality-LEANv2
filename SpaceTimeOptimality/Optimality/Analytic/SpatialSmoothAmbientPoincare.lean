module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphPoincare
public import SpaceTimeOptimality.Optimality.Analytic.SpatialFiberDerivative
public import SpaceTimeOptimality.Optimality.Analytic.SpatialFiberFubini

public section

open TopologicalSpace MeasureTheory Topology

namespace SpaceTimeOptimality.Optimality

/-- A compactly supported test inside a radius-`R` ball has no value contribution
outside `[-R,R]` on any first-coordinate fiber. -/
theorem spatialTestFunction_fiber_integral_sq_eq_interval
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤) (y : Fin n.val → ℝ) :
    (∫ t : ℝ, (φ (WithLp.toLp 2
      (Function.update y ⟨0, n.property⟩ t))) ^ 2 ∂volume) =
      ∫ t in Set.Icc (-R) R, (φ (WithLp.toLp 2
        (Function.update y ⟨0, n.property⟩ t))) ^ 2 ∂volume := by
  let i : Fin n.val := ⟨0, n.property⟩
  let f : ℝ → ℝ := fun t =>
    (φ (WithLp.toLp 2 (Function.update y i t))) ^ 2
  have hzero : ∀ t, t ∉ Set.Icc (-R) R → f t = 0 := by
    intro t ht
    have hRabs : R ≤ |t| := by
      by_contra h
      have hsmall : |t| < R := lt_of_not_ge h
      have ht' := abs_lt.mp hsmall
      apply ht
      exact Set.mem_Icc.mpr ⟨ht'.1.le, ht'.2.le⟩
    let x : EuclideanSpace ℝ (Fin n.val) :=
      WithLp.toLp 2 (Function.update y i t)
    have hxi : x i = t := by simp [x]
    have hxnot : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n.val))) := by
      intro hx
      have hnorm : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have hball : ‖x‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hΩ hx
      rw [hxi, Real.norm_eq_abs] at hnorm
      linarith
    have hφzero : φ (WithLp.toLp 2 (Function.update y i t)) = 0 := by
      simpa [x] using φ.zero_on_compl hxnot
    simp [f, hφzero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

/-- Fubini under the canonical Euclidean-coordinate volume equivalence. -/
theorem integral_euclidean_first_coordinate_fubini
    (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hf : Integrable f) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), f x ∂volume) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ,
        f (WithLp.toLp 2 (Fin.cons t y)) ∂volume ∂volume := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have hto : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm _
  have hsplit : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hprod : Integrable (fun z : ℝ × (Fin m → ℝ) =>
      f (WithLp.toLp 2 (e.symm z))) := by
    exact hsplit.symm.integrable_comp_of_integrable
      (hto.integrable_comp_of_integrable hf)
  calc
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), f x ∂volume) =
        ∫ v : Fin (m + 1) → ℝ, f (WithLp.toLp 2 v) ∂volume := by
          exact (hto.integral_comp' _).symm
    _ = ∫ z : ℝ × (Fin m → ℝ),
          f (WithLp.toLp 2 (e.symm z)) ∂volume := by
          exact (hsplit.symm.integral_comp' _).symm
    _ = ∫ y : Fin m → ℝ, ∫ t : ℝ,
          f (WithLp.toLp 2 (Fin.cons t y)) ∂volume ∂volume := by
          rw [Measure.volume_eq_prod, integral_prod_symm _ hprod]
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_zero']

/-- Fubini's outer fiber integral is integrable whenever the ambient
Euclidean function is integrable. -/
theorem integrable_euclidean_first_coordinate_fiber_integral
    (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hf : Integrable f) :
    Integrable (fun y : Fin m → ℝ => ∫ t : ℝ,
      f (WithLp.toLp 2 (Fin.cons t y)) ∂volume) := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have hto : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm _
  have hsplit : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hprod : Integrable (fun z : ℝ × (Fin m → ℝ) =>
      f (WithLp.toLp 2 (e.symm z))) := by
    exact hsplit.symm.integrable_comp_of_integrable
      (hto.integrable_comp_of_integrable hf)
  rw [Measure.volume_eq_prod] at hprod
  simpa only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_zero'] using hprod.integral_prod_right

/-- The squared gradient of a smooth compactly supported test is integrable
along every first-coordinate line, including exceptional Fubini fibers. -/
theorem spatialTestFunction_gradient_fiber_sq_integrable
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (φ : TestFunction Ω ℝ ⊤) (y : Fin m → ℝ) :
    Integrable (fun t : ℝ =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2) := by
  let e : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let line : ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t => e (Fin.cons t y)
  have hgrad_cont : Continuous
      (fun x => gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport
      (fun x => gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hline : IsClosedEmbedding line := by
    let base : Fin (m + 1) → ℝ := Fin.cons 0 y
    have hupdate : IsClosedEmbedding
        (Function.update base (0 : Fin (m + 1))) :=
      isClosedEmbedding_update base 0
    convert e.toHomeomorph.isClosedEmbedding.comp hupdate using 1
    ext t j
    simp [line, e, base, Fin.update_cons_zero]
  have hcont : Continuous (fun t : ℝ =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (line t)‖ ^ 2) := by
    exact ((hgrad_cont.comp hline.continuous).norm).pow 2
  have hsupp : HasCompactSupport (fun t : ℝ =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (line t)‖ ^ 2) := by
    have hline_supp := hgrad_supp.comp_isClosedEmbedding hline
    have hnorm := hline_supp.norm
    convert (hnorm.mul_right (f' := fun t : ℝ =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (line t)‖)) using 1
    funext t
    simp [pow_two]
  simpa only [line, e, PiLp.coe_symm_continuousLinearEquiv] using
    hcont.integrable_of_hasCompactSupport hsupp

/-- The squared Euclidean gradient of a compactly supported smooth test is
integrable in ambient Euclidean volume. -/
theorem spatialTestFunction_gradient_sq_integrable
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (φ : TestFunction Ω ℝ ⊤) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2) := by
  have hgrad_cont : Continuous
      (fun x => gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport
      (fun x => gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2) :=
    hgrad_cont.norm.pow 2
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2) := by
    convert (hgrad_supp.norm.mul_right (f' := fun x =>
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖)) using 1
    funext x
    simp [pow_two]
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- The combined interval, derivative, and support estimate on one full
first-coordinate fiber. -/
theorem spatialTestFunction_fiber_integral_sq_le_gradient
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤) (y : Fin m → ℝ) :
    (∫ t : ℝ, (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume) ≤
      (2 * R) ^ 2 *
        (∫ t : ℝ, ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 ∂volume) := by
  let n : {d : ℕ // 0 < d} := ⟨m + 1, by omega⟩
  have hi : (⟨0, n.property⟩ : Fin n.val) = 0 := rfl
  let yfull : Fin n.val → ℝ := Fin.cons 0 y
  let fiber : ℝ → ℝ := fun t => φ (WithLp.toLp 2 (Fin.cons t y))
  have hfiber : ContDiff ℝ 1 fiber := by
    let e : (Fin n.val → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n.val) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n.val => ℝ)).symm
    have h : ContDiff ℝ 1 (fun t : ℝ => φ (e (Function.update yfull 0 t))) := by
      exact (φ.contDiff.of_le (by simp)).comp
        (e.contDiff.comp (contDiff_update 1 yfull 0))
    simpa only [fiber, yfull, e, PiLp.coe_symm_continuousLinearEquiv,
      Fin.update_cons_zero] using h
  have hderivint : IntegrableOn (fun t : ℝ => (deriv fiber t) ^ 2)
      (Set.Icc (-R) R) := (hfiber.continuous_deriv_one.pow 2).integrableOn_Icc
  have hgradint := spatialTestFunction_gradient_fiber_sq_integrable m Ω φ y
  have hp (t : ℝ) : (deriv fiber t) ^ 2 ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 := by
    simpa only [fiber, yfull, hi, Fin.update_cons_zero] using
      spatialTestFunction_fiber_deriv_sq_le_gradient_norm_sq n Ω φ yfull t
  have hmono : (∫ t in Set.Icc (-R) R, (deriv fiber t) ^ 2 ∂volume) ≤
      ∫ t in Set.Icc (-R) R,
        ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 ∂volume :=
    setIntegral_mono_on hderivint hgradint.integrableOn measurableSet_Icc
      (fun t _ => hp t)
  have hwhole : (∫ t in Set.Icc (-R) R,
      ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 ∂volume) ≤
      ∫ t : ℝ, ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 ∂volume :=
    setIntegral_le_integral hgradint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  calc
    (∫ t : ℝ, (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume) =
        ∫ t in Set.Icc (-R) R, (fiber t) ^ 2 ∂volume := by
          simpa only [fiber, yfull, hi, Fin.update_cons_zero] using
            spatialTestFunction_fiber_integral_sq_eq_interval n Ω hΩ φ yfull
    _ ≤ (2 * R) ^ 2 * (∫ t in Set.Icc (-R) R, (deriv fiber t) ^ 2 ∂volume) := by
          simpa only [fiber, yfull, hi, Fin.update_cons_zero] using
            spatialTestFunction_fiber_integral_sq_le n Ω hR hΩ φ yfull
    _ ≤ (2 * R) ^ 2 *
        (∫ t : ℝ, ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (WithLp.toLp 2 (Fin.cons t y))‖ ^ 2 ∂volume) :=
      mul_le_mul_of_nonneg_left (hmono.trans hwhole) (sq_nonneg _)

/-- The exact smooth-test ambient-square Poincaré estimate in every positive
spatial dimension, with the radius of an enclosing Euclidean ball. -/
theorem spatialTestFunction_ambient_integral_sq_le_gradient_sq
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) ≤
      (2 * R) ^ 2 *
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 ∂volume) := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x =>
    ‖gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2
  have hg : Integrable g := spatialTestFunction_gradient_sq_integrable m Ω φ
  have houter : Integrable (fun y : Fin m → ℝ => ∫ t : ℝ,
      g (WithLp.toLp 2 (Fin.cons t y)) ∂volume) :=
    integrable_euclidean_first_coordinate_fiber_integral m g hg
  have hweighted : Integrable (fun y : Fin m → ℝ =>
      (2 * R) ^ 2 * ∫ t : ℝ,
        g (WithLp.toLp 2 (Fin.cons t y)) ∂volume) :=
    houter.const_mul _
  have houterLe :
      (∫ y : Fin m → ℝ, ∫ t : ℝ,
        (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume ∂volume) ≤
      ∫ y : Fin m → ℝ, (2 * R) ^ 2 * ∫ t : ℝ,
        g (WithLp.toLp 2 (Fin.cons t y)) ∂volume ∂volume := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun y =>
        integral_nonneg (fun t => sq_nonneg (φ (WithLp.toLp 2 (Fin.cons t y))))
    · exact hweighted
    · exact Filter.Eventually.of_forall fun y =>
        spatialTestFunction_fiber_integral_sq_le_gradient m Ω hR hΩ φ y
  calc
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) =
        ∫ y : Fin m → ℝ, ∫ t : ℝ,
          (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume ∂volume :=
      spatialTestFunction_integral_sq_fiber m Ω φ
    _ ≤ ∫ y : Fin m → ℝ, (2 * R) ^ 2 * ∫ t : ℝ,
          g (WithLp.toLp 2 (Fin.cons t y)) ∂volume ∂volume := houterLe
    _ = (2 * R) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin (m + 1)), g x ∂volume) := by
      rw [integral_const_mul, integral_euclidean_first_coordinate_fubini m g hg]

/-- Positive-dimension spelling of the ambient smooth-test estimate, matching
the spatial dimension carrier. -/
theorem spatialTestFunction_ambient_integral_sq_le_gradient_sq_posDim
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin n.val), (φ x) ^ 2 ∂volume) ≤
      (2 * R) ^ 2 *
        (∫ x : EuclideanSpace ℝ (Fin n.val),
          ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume) := by
  rcases n with ⟨d, hd⟩
  cases d with
  | zero => omega
  | succ m =>
      simpa only [Nat.succ_eq_add_one] using
        spatialTestFunction_ambient_integral_sq_le_gradient_sq m Ω hR hΩ φ

end SpaceTimeOptimality.Optimality
