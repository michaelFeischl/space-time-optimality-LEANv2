module

public import SpaceTimeOptimality.Optimality.Analytic.HeatBilinearBlockQuasiOrthogonalityInternal
public import SpaceTimeOptimality.Optimality.Analytic.FiniteWindowSumReindex
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Quasi-orthogonality in the manuscript's inclusive indices: N+1 transitions
starting at an arbitrary phase index, with a single sublinear coefficient. -/

public section

open Filter Topology

namespace SpaceTimeOptimality.Optimality

universe u v

private theorem shift_two_sublinear (f : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => f n / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => f (n+2) / (n:ℝ)) atTop (𝓝 0) := by
  have hshift := h.comp (tendsto_add_atTop_nat 2)
  have hratio : Tendsto (fun n : ℕ => 1 + 2/(n:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hprod := hshift.mul hratio
  apply Tendsto.congr' _ (by simpa only [zero_mul] using hprod)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change f (n+2) / ((n+2:ℕ):ℝ) * (1+2/(n:ℝ)) = f (n+2)/(n:ℝ)
  push_cast
  field_simp [hpos.ne',(show (n:ℝ)+2 ≠ 0 by linarith)]
  <;> ring

/-- Source indexing and a positive sublinear coefficient chosen before all
block starts, loads, forms, spaces and nested discretizations. -/
theorem heatBilinearPhaseWindow_quasiOrthogonality_internal (L α : ℝ) (hL : 0<L) (hα : 0<α) :
    ∃ c : ℕ → ℝ, (∀ N,0<c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (B : U →L[ℝ] (V →L[ℝ] ℝ)) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      ∀ (X : ℕ → Submodule ℝ U) (Y : ℕ → Submodule ℝ V) (b : V →L[ℝ] ℝ) (x : ℕ → U),
        ‖B‖≤L →
        (∀ i∈I, FiniteDimensional ℝ (X i)) → (∀ i∈I, FiniteDimensional ℝ (Y i)) →
        (∀ i∈I, Module.finrank ℝ (X i)=Module.finrank ℝ (Y i)) →
        (∀ i∈I, ∀ z : X i, α*‖z‖ ≤ ‖(B z.val).comp (Y i).subtypeL‖) →
        (∀ i∈I, ∀ j∈I, i≤j → X i ≤ X j) → (∀ i∈I, ∀ j∈I, i≤j → Y i ≤ Y j) →
        (∀ i∈I, x i ∈ X i) → (∀ i∈I, ∀ y : Y i, B (x i) y.val=b y.val) →
        (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖x (i+1)-x i‖^2) ≤ c N*‖x (ℓ+N+1)-x ℓ‖^2 := by
  obtain ⟨δ,hδ,C,hC,hlim,hblock⟩ := heatBilinearBlock_quasiOrthogonality_internal.{u,v} L α hL hα
  let f := fun n : ℕ => C*Real.rpow (n:ℝ) (1-δ)
  refine ⟨fun N => f (N+2),fun N => mul_pos hC (Real.rpow_pos_of_pos (by positivity) _),
    shift_two_sublinear f hlim,?_⟩
  intro U _ _ _ V _ _ B ℓ N I X Y b x hB hXd hYd hd hinf hX hY hx hsol
  let s (i : ℕ) := ℓ+(i-1)
  have hs (i) (hi : i∈Finset.Icc 1 (N+2)) : s i ∈ I := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr
    dsimp only [s]
    omega
  have hmono : Monotone s := fun i j hij => Nat.add_le_add_left (Nat.sub_le_sub_right hij 1) ℓ
  have hh := hblock U V B (N+2) (by omega) (X ∘ s) (Y ∘ s) b (x ∘ s) hB
    (fun i hi => hXd _ (hs _ hi)) (fun i hi => hYd _ (hs _ hi))
    (fun i hi => hd _ (hs _ hi)) (fun i hi => hinf _ (hs _ hi))
    (fun i hi j hj hij => hX _ (hs _ hi) _ (hs _ hj) (hmono hij))
    (fun i hi j hj hij => hY _ (hs _ hi) _ (hs _ hj) (hmono hij))
    (fun i hi => hx _ (hs _ hi)) (fun i hi => hsol _ (hs _ hi))
  rw [← finiteWindow_sum_reindex (fun j => ‖x (j+1)-x j‖^2) ℓ N]
  have hsum : (∑ i ∈ Finset.Ico 1 (N+2), ‖x (s (i+1))-x (s i)‖^2) =
      ∑ i ∈ Finset.Ico 1 (N+2), ‖x (s i+1)-x (s i)‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have h1 := (Finset.mem_Ico.mp hi).1
    rw [show s (i+1)=s i+1 by dsimp [s]; omega]
  have hlast : s (N+2)=ℓ+N+1 := by dsimp [s]; omega
  have hfirst : s 1=ℓ := by simp [s]
  simpa only [Function.comp_apply,hsum,hlast,hfirst] using hh

end SpaceTimeOptimality.Optimality
