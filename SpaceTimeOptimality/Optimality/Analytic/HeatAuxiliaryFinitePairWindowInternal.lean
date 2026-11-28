module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAuxiliaryBilinearInfSupInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatBilinearPhaseWindowInternal
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite block in the auxiliary quasi-orthogonality argument of the Radau companion paper. Both equations use one time-dependent load in Riesz coordinates. -/

public section

open Filter Topology

namespace SpaceTimeOptimality.Optimality

universe u v

/-- Uniform control of the physical increments by both endpoint differences.
The auxiliary discrete loads reproduce one common datum on their respective
finite subspaces. The coefficient precedes the mesh block, datum and spaces. -/
theorem heatAuxiliaryFinitePairWindow_internal (L α : ℝ) (hL : 0<L) (hα : 0<α) :
    ∃ c : ℕ → ℝ, (∀ N, 0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : U →L[ℝ] (H →L[ℝ] ℝ)) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      ∀ (X : ℕ → Submodule ℝ U) (D G : ℕ → Submodule ℝ H) (g : H) (x : ℕ → U) (q : ℕ → H),
        ‖B‖ ≤ L → (∀ i∈I, FiniteDimensional ℝ (X i)) →
        (∀ i∈I, FiniteDimensional ℝ (D i)) → (∀ i∈I, FiniteDimensional ℝ (G i)) →
        (∀ i∈I, Module.finrank ℝ (X i) = Module.finrank ℝ (D i)) →
        (∀ i∈I, ∀ z : X i, α*‖z‖ ≤ ‖(B z.val).comp (D i).subtypeL‖) →
        (∀ i∈I, ∀ j∈I, i≤j → X i ≤ X j) → (∀ i∈I, ∀ j∈I, i≤j → D i ≤ D j) →
        (∀ i∈I, ∀ j∈I, i≤j → G i ≤ G j) →
        (∀ i∈I, x i ∈ X i) → (∀ i∈I, q i ∈ G i) →
        (∀ i∈I, ∀ v : D i, B (x i) v.val = inner ℝ (q i) v.val) →
        (∀ i∈I, ∀ w : G i, inner ℝ (q i) w.val = inner ℝ g w.val) →
        (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖x (i+1)-x i‖^2) ≤
          c N*(‖x (ℓ+N+1)-x ℓ‖^2+‖q (ℓ+N+1)-q ℓ‖^2) := by
  obtain ⟨c,hpos,hlim,hwindow⟩ := heatBilinearPhaseWindow_quasiOrthogonality_internal.{max u v,v}
    (L+2) (min α 1/2) (by linarith) (div_pos (lt_min hα zero_lt_one) zero_lt_two)
  refine ⟨c,hpos,hlim,?_⟩
  intro U _ _ _ H _ _ _ B ℓ N I X D G g x q hB hXf hDf hGf hdim hinf hX hD hG hx hq heq hload
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ U H).toLinearEquiv
  let XG i := ((X i).prod (G i)).comap e.toLinearMap
  let DG i := (D i).prod (G i)
  let ex i : XG i ≃ₗ[ℝ] X i × G i := (e.ofSubmodule' _).trans ((X i).prodEquiv (G i))
  let ed i : DG i ≃ₗ[ℝ] D i × G i := (D i).prodEquiv (G i)
  let s i := WithLp.toLp 2 (x i,q i)
  let rhs := (innerSL ℝ g).comp (ContinuousLinearMap.snd ℝ H H)
  have hXGf (i) (hi : i∈I) : FiniteDimensional ℝ (XG i) := by
    let := hXf i hi
    let := hGf i hi
    exact Module.Finite.equiv (ex i).symm
  have hDGf (i) (hi : i∈I) : FiniteDimensional ℝ (DG i) := by
    let := hDf i hi
    let := hGf i hi
    exact Module.Finite.equiv (ed i).symm
  have hsquare (i) (hi : i∈I) : Module.finrank ℝ (XG i) = Module.finrank ℝ (DG i) := by
    let := hXf i hi
    let := hDf i hi
    let := hGf i hi
    rw [(ex i).finrank_eq,(ed i).finrank_eq,Module.finrank_prod,Module.finrank_prod,hdim i hi]
  have hpair := hwindow (WithLp 2 (U × H)) (H × H) (heatAuxiliaryBilinearFormInternal B)
    ℓ N XG DG rhs s (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z =>
      (heatAuxiliaryBilinearForm_norm_le_internal B z).trans
        (mul_le_mul_of_nonneg_right (add_le_add hB (le_refl 2)) (norm_nonneg z))))
    hXGf hDGf hsquare (fun i hi z => by
      let := hGf i hi
      exact heatAuxiliaryBilinearForm_infSup_internal B (X i) (D i) (G i) α hα
        (hinf i hi) z.val z.property.1 z.property.2)
    (fun i hi j hj hij => Submodule.comap_mono (Submodule.prod_mono (hX i hi j hj hij) (hG i hi j hj hij)))
    (fun i hi j hj hij => Submodule.prod_mono (hD i hi j hj hij) (hG i hi j hj hij))
    (fun i hi => ⟨hx i hi,hq i hi⟩) (fun i hi y => by
      change B (x i) y.val.1 + inner ℝ (q i) (y.val.2-y.val.1) = inner ℝ g y.val.2
      rw [heq i hi ⟨_,y.property.1⟩,inner_sub_right,hload i hi ⟨_,y.property.2⟩]
      ring)
  have hcomponents (a b : ℕ) : ‖s a-s b‖^2 = ‖x a-x b‖^2+‖q a-q b‖^2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hcomponents] at hpair
  exact (Finset.sum_le_sum (fun i _ => (le_add_of_nonneg_right (sq_nonneg ‖q (i+1)-q i‖)).trans_eq
    (hcomponents (i+1) i).symm)).trans hpair

end SpaceTimeOptimality.Optimality
