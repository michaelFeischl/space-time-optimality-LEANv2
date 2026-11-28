module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual temporal polynomial projector commutes with physical bounded linear maps. -/
public section
open Set MeasureTheory
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality


private theorem evalLp_map
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : ℕ) (a b : ℝ) (c : Fin (j+1) → E) (L : E →L[ℝ] F) :
    L.compLp (heatHilbertSlabPolynomialEvalLp_internal j a b c) =
      heatHilbertSlabPolynomialEvalLp_internal j a b (fun i => L (c i)) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (heatHilbertSlabPolynomialEvalLp_internal j a b c),
    (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs j c) a b).coeFn_toLp,
    (heatTemporalPolynomial_eval_memLp_internal
      (heatTemporalPolynomial_ofCoeffs j (fun i => L (c i))) a b).coeFn_toLp]
    with t hl he hf
  change (heatHilbertSlabPolynomialEvalLp_internal j a b c) t =
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c) at he
  change (heatHilbertSlabPolynomialEvalLp_internal j a b (fun i => L (c i))) t =
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j (fun i => L (c i))) at hf
  rw [hl, he, hf]
  simp only [heatTemporalPolynomial_ofCoeffs_eval, map_sum, map_smul]

private theorem inner_compLp_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) (u : Lp E 2 (volume.restrict (Ioo a b)))
    (v : Lp F 2 (volume.restrict (Ioo a b))) (L : E →L[ℝ] F) :
    ⟪L.compLp u,v⟫_ℝ = ⟪u,L.adjoint.compLp v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp u, L.adjoint.coeFn_compLp v] with t hu hv
  rw [hu,hv]
  exact (L.adjoint_inner_right _ _).symm

theorem heatHilbertSlabPolynomialProjection_mapCLM_internal
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (u : Lp E 2 (volume.restrict (Ioo a b))) (L : E →L[ℝ] F) :
    L.compLp (heatHilbertSlabPolynomialProjection_internal j a b hab u) =
      heatHilbertSlabPolynomialProjection_internal j a b hab (L.compLp u) := by

  let z := heatHilbertSlabPolynomialProjection_internal j a b hab u
  have hz := (heatHilbertSlabPolynomialProjection_eq_iff j a b hab u z).mp rfl
  apply (heatHilbertSlabPolynomialProjection_eq_iff j a b hab (L.compLp u) (L.compLp z)).mpr
  constructor
  · obtain ⟨c,hc⟩ := hz.1
    refine ⟨fun i => L (c i), ?_⟩
    change heatHilbertSlabPolynomialEvalLp_internal j a b c = z at hc
    change heatHilbertSlabPolynomialEvalLp_internal j a b (fun i => L (c i)) = L.compLp z
    rw [← hc, ← evalLp_map]
  · intro d
    have hs : L.compLp u-L.compLp z = L.compLp (u-z) :=
      (map_sub (L.compLpₗ 2 (volume.restrict (Ioo a b))) u z).symm
    rw [hs,inner_compLp_adjoint,evalLp_map]
    exact hz.2 (fun i => L.adjoint (d i))

end SpaceTimeOptimality.Optimality
