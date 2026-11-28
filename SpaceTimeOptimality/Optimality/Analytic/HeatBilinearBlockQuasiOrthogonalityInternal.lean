module

public import SpaceTimeOptimality.Optimality.Analytic.HeatBilinearGalerkinProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatNestedGalerkinQuasiOrthogonalityInternal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite-block linear Petrov–Galerkin quasi-orthogonality from uniform
continuity and discrete inf-sup. All constants are chosen before the Hilbert
space, the auxiliary form, the nested trial/test spaces, the load or the block. -/

public section

open Filter Topology

namespace SpaceTimeOptimality.Optimality

universe u v

/-- The abstract step invoked in the parabolic proof. The test norm may be
different from the solution norm and the form may vary from block to block. -/
theorem heatBilinearBlock_quasiOrthogonality_internal (L α : ℝ) (hL : 0<L) (hα : 0<α) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0<C ∧
    Tendsto (fun n : ℕ => C*Real.rpow (n:ℝ) (1-δ)/(n:ℝ)) atTop (𝓝 0) ∧
    ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (B : U →L[ℝ] (V →L[ℝ] ℝ)) (n : ℕ) (hn : 1≤n),
      let I := Finset.Icc 1 n
      ∀ (X : ℕ → Submodule ℝ U) (Y : ℕ → Submodule ℝ V) (ℓ : V →L[ℝ] ℝ) (x : ℕ → U),
        ‖B‖≤L →
        (∀ i∈I, FiniteDimensional ℝ (X i)) → (∀ i∈I, FiniteDimensional ℝ (Y i)) →
        (∀ i∈I, Module.finrank ℝ (X i)=Module.finrank ℝ (Y i)) →
        (∀ i∈I, ∀ z : X i, α*‖z‖ ≤ ‖(B z.val).comp (Y i).subtypeL‖) →
        (∀ i∈I, ∀ j∈I, i≤j → X i ≤ X j) → (∀ i∈I, ∀ j∈I, i≤j → Y i ≤ Y j) →
        (∀ i∈I, x i ∈ X i) → (∀ i∈I, ∀ y : Y i, B (x i) y.val=ℓ y.val) →
        (∑ i ∈ Finset.Ico 1 n, ‖x (i+1)-x i‖^2) ≤ C*Real.rpow (n:ℝ) (1-δ)*‖x n-x 1‖^2 := by
  let K := L/α
  let δ := 1-Real.logb 2 (max (3/2:ℝ) ((1/2:ℝ)+1/(16*(2*(1+K)^2)))⁻¹)
  obtain ⟨hδ,C,hC,hblock⟩ := nestedGalerkinProjection_quasiOrthogonality_internal.{u} K (div_pos hL hα)
  refine ⟨δ,hδ,C,hC,?_,?_⟩
  · have h0 : Tendsto (fun n : ℕ => C*(n:ℝ)^(-δ)) atTop (𝓝 0) := by
      have hδ' : 0 < δ := hδ
      have hh := ((tendsto_rpow_neg_atTop hδ').comp tendsto_natCast_atTop_atTop).const_mul C
      simpa only [Function.comp_def, mul_zero] using hh
    apply Tendsto.congr' _ h0
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hpos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    change C*(n:ℝ)^(-δ) = C*(n:ℝ)^(1-δ)/(n:ℝ)
    rw [mul_div_assoc,show (1:ℝ)-δ=(-δ)+1 by ring,Real.rpow_add hpos,Real.rpow_one,mul_div_cancel_right₀ _ hpos.ne']
  · intro U _ _ _ V _ _ B n hn I X Y ℓ x hB hXd hYd hd hinf hX hY hx hsol
    obtain ⟨P,hP,hact⟩ := heatNestedGalerkinProjections_of_bilinear_internal B I X Y α hα hXd hYd hd hinf hX hY ℓ x hx hsol
    exact hblock U x n hn P (fun i hi => (hP i hi).trans (div_le_div_of_nonneg_right hB hα.le)) hact

end SpaceTimeOptimality.Optimality
