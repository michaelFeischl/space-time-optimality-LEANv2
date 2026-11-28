module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialVectorGramInternal
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Linear evaluation from a finite Hilbert coefficient product
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem heatTemporalPolynomial_ofCoeffs_sub_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (c d : Fin (j + 1) → E) :
    heatTemporalPolynomial_ofCoeffs j (c - d) =
      heatTemporalPolynomial_ofCoeffs j c - heatTemporalPolynomial_ofCoeffs j d := by
  apply PolynomialModule.ext
  ext k
  change (heatTemporalPolynomial_ofCoeffs j (c - d)).coeff k =
    (heatTemporalPolynomial_ofCoeffs j c).coeff k -
      (heatTemporalPolynomial_ofCoeffs j d).coeff k
  simp only [heatTemporalPolynomial_ofCoeffs_coeff]
  by_cases hk : k < j + 1
  · simp [hk, Pi.sub_apply]
  · simp [hk]

private theorem heatTemporalPolynomial_ofCoeffs_smul_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (r : ℝ) (c : Fin (j + 1) → E) :
    heatTemporalPolynomial_ofCoeffs j (r • c) =
      r • heatTemporalPolynomial_ofCoeffs j c := by
  apply PolynomialModule.ext
  ext k
  change (heatTemporalPolynomial_ofCoeffs j (r • c)).coeff k =
    r • (heatTemporalPolynomial_ofCoeffs j c).coeff k
  simp only [heatTemporalPolynomial_ofCoeffs_coeff]
  by_cases hk : k < j + 1
  · simp [hk, Pi.smul_apply]
  · simp [hk]

theorem heatTemporalPolynomial_evalLp_sub_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ)
    (c d : Fin (j + 1) → SpatialL2 n Ω) :
    (heatTemporalPolynomial_fromCoeffProduct_internal j (c - d)).evalLp a b =
      (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b -
        (heatTemporalPolynomial_fromCoeffProduct_internal j d).evalLp a b := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let f : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  let g : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j d)
  let h : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j (c - d))
  have hf : MemLp f 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hg : MemLp g 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hh : MemLp h 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hpoint : h = fun t => f t - g t := by
    funext t
    simp only [h, f, g, heatTemporalPolynomial_ofCoeffs_sub_internal,
      map_sub]
  have hclass : hh.toLp h = hf.toLp f - hg.toLp g := by
    calc
      hh.toLp h = ((hf.sub hg).toLp (fun t => f t - g t)) := by
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall (fun t => congrFun hpoint t)
      _ = _ := MemLp.toLp_sub hf hg
  exact hclass

theorem heatTemporalPolynomial_evalLp_add_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ)
    (c d : Fin (j + 1) → SpatialL2 n Ω) :
    (heatTemporalPolynomial_fromCoeffProduct_internal j (c + d)).evalLp a b =
      (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b +
        (heatTemporalPolynomial_fromCoeffProduct_internal j d).evalLp a b := by
  have h := heatTemporalPolynomial_evalLp_sub_internal n Ω j a b (c + d) c
  have hc : c + d - c = d := by abel
  rw [hc] at h
  calc
    (heatTemporalPolynomial_fromCoeffProduct_internal j (c + d)).evalLp a b =
        (heatTemporalPolynomial_fromCoeffProduct_internal j (c + d)).evalLp a b -
          (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b +
          (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b := by abel
    _ = (heatTemporalPolynomial_fromCoeffProduct_internal j d).evalLp a b +
          (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b := by rw [← h]
    _ = _ := by abel

theorem heatTemporalPolynomial_evalLp_smul_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (r : ℝ)
    (c : Fin (j + 1) → SpatialL2 n Ω) :
    (heatTemporalPolynomial_fromCoeffProduct_internal j (r • c)).evalLp a b =
      r • (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let f : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  let h : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j (r • c))
  have hf : MemLp f 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hh : MemLp h 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hpoint : h = r • f := by
    funext t
    simp only [h, f, heatTemporalPolynomial_ofCoeffs_smul_internal,
      map_smul, Pi.smul_apply]
  calc
    hh.toLp h = (hf.const_smul r).toLp (r • f) := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (fun t => congrFun hpoint t)
    _ = r • hf.toLp f := MemLp.toLp_const_smul r hf

/-- The coefficient-evaluation operation on a fixed slab is real linear.
Its continuity is established separately by the upper Gram bound. -/
noncomputable def heatTemporalPolynomial_coeffEvalLinear_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) :
    (Fin (j + 1) → SpatialL2 n Ω) →ₗ[ℝ]
      Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) where
  toFun c := (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b
  map_add' c d := heatTemporalPolynomial_evalLp_add_internal n Ω j a b c d
  map_smul' r c := heatTemporalPolynomial_evalLp_smul_internal n Ω j a b r c

theorem heatTemporalPolynomial_evalLp_upper_sq_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ)
    (c : Fin (j + 1) → SpatialL2 n Ω) :
    ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ^ 2 ≤
      (∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
        ∂(volume.restrict (Ioo a b))) * ‖c‖ ^ 2 := by
  let M : ℝ → ℝ := fun t => ∑ i : Fin (j + 1), |t| ^ i.val
  have hMnonneg (t : ℝ) : 0 ≤ M t := by
    dsimp [M]
    positivity
  have hpoint (t : ℝ) :
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ≤ M t * ‖c‖ := by
    calc
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ≤
          ∑ i : Fin (j + 1), ‖t ^ i.val • c i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (j + 1), |t| ^ i.val * ‖c i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ ∑ i : Fin (j + 1), |t| ^ i.val * ‖c‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (by positivity)
      _ = M t * ‖c‖ := by rw [Finset.sum_mul]
  have hpointSq (t : ℝ) :
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2 ≤
        M t ^ 2 * ‖c‖ ^ 2 := by
    nlinarith [hpoint t, hMnonneg t,
      norm_nonneg (∑ i : Fin (j + 1), t ^ i.val • c i), norm_nonneg c]
  have hvectorInt : Integrable
      (fun t : ℝ => ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2)
      (volume.restrict (Ioo a b)) := by
    have hcont : Continuous
        (fun t : ℝ => ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hmajorInt : Integrable
      (fun t : ℝ => M t ^ 2 * ‖c‖ ^ 2)
      (volume.restrict (Ioo a b)) := by
    have hcont : Continuous (fun t : ℝ => M t ^ 2 * ‖c‖ ^ 2) := by
      dsimp [M]
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  rw [heatTemporalPolynomial_fromCoeffProduct_evalLp_norm_sq_internal]
  calc
    (∫ t : ℝ, ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2
      ∂(volume.restrict (Ioo a b))) ≤
        ∫ t : ℝ, M t ^ 2 * ‖c‖ ^ 2
          ∂(volume.restrict (Ioo a b)) :=
      integral_mono hvectorInt hmajorInt hpointSq
    _ = (∫ t : ℝ, M t ^ 2 ∂(volume.restrict (Ioo a b))) * ‖c‖ ^ 2 := by
      rw [integral_mul_const]
    _ = _ := rfl

theorem heatTemporalPolynomial_evalLp_upper_norm_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ)
    (c : Fin (j + 1) → SpatialL2 n Ω) :
    ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ≤
      Real.sqrt (∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
        ∂(volume.restrict (Ioo a b))) * ‖c‖ := by
  let B : ℝ := ∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
    ∂(volume.restrict (Ioo a b))
  have hB : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hs := heatTemporalPolynomial_evalLp_upper_sq_internal n Ω j a b c
  change ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ^ 2 ≤
    B * ‖c‖ ^ 2 at hs
  have hq : (Real.sqrt B * ‖c‖) ^ 2 = B * ‖c‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB]
  change ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ≤
    Real.sqrt B * ‖c‖
  apply le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg c))
  exact hs.trans_eq hq.symm

theorem heatTemporalPolynomial_evalLp_lower_norm_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin (j + 1) → SpatialL2 n Ω,
        ‖c‖ ≤ (Real.sqrt δ)⁻¹ *
          ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ := by
  obtain ⟨δ, hδ, hbound⟩ := heatTemporalPolynomial_evalLp_lower_internal n Ω j a b hab
  refine ⟨δ, hδ, ?_⟩
  intro c
  have hq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsq : (Real.sqrt δ * ‖c‖) ^ 2 = δ * ‖c‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
  have hle : Real.sqrt δ * ‖c‖ ≤
      ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ := by
    apply le_of_sq_le_sq ?_ (norm_nonneg _)
    exact hsq.trans_le (hbound c)
  calc
    ‖c‖ ≤ ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ /
        Real.sqrt δ := (le_div_iff₀ hq).2 (by simpa only [mul_comm] using hle)
    _ = (Real.sqrt δ)⁻¹ *
        ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ := by ring

/-- The actual degree-bounded H-valued polynomial evaluation has closed
range in the true Bochner slab `L²` space. No finite-dimensionality of H is
assumed: the finite coefficient product is complete and evaluation is a
uniform embedding by the two Gram bounds. -/
theorem heatTemporalPolynomial_evalLp_closed_range_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    IsClosed (Set.range (fun c : Fin (j + 1) → SpatialL2 n Ω =>
      (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b)) := by
  letI : CompleteSpace (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  let f : (Fin (j + 1) → SpatialL2 n Ω) →
      Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b)) := fun c =>
    (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b
  let B : ℝ := ∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
    ∂(volume.restrict (Ioo a b))
  have hB : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hUpper : LipschitzWith
      (⟨Real.sqrt B, Real.sqrt_nonneg B⟩ : NNReal) f := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    change dist (f c) (f d) ≤ Real.sqrt B * dist c d
    rw [dist_eq_norm, dist_eq_norm]
    have hsub := heatTemporalPolynomial_evalLp_sub_internal n Ω j a b c d
    change f (c - d) = f c - f d at hsub
    rw [← hsub]
    exact heatTemporalPolynomial_evalLp_upper_norm_internal n Ω j a b (c - d)
  obtain ⟨δ, hδ, hLower⟩ :=
    heatTemporalPolynomial_evalLp_lower_norm_internal n Ω j a b hab
  have hAnti : AntilipschitzWith
      (⟨(Real.sqrt δ)⁻¹, by positivity⟩ : NNReal) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro c d
    change dist c d ≤ (Real.sqrt δ)⁻¹ * dist (f c) (f d)
    rw [dist_eq_norm, dist_eq_norm]
    have hsub := heatTemporalPolynomial_evalLp_sub_internal n Ω j a b c d
    change f (c - d) = f c - f d at hsub
    rw [← hsub]
    exact hLower (c - d)
  exact hAnti.isClosed_range hUpper.uniformContinuous

end SpaceTimeOptimality.Optimality
