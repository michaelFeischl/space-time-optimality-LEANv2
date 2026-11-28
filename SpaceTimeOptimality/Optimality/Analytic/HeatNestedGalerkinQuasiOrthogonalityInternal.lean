module

public import SpaceTimeOptimality.Optimality.Analytic.HeatProjectionVarianceInternal
public import SpaceTimeOptimality.HilbertSequence.Frozen.QuasiOrthogonality
public import Mathlib.Analysis.Normed.Operator.Basic

/-! Apply the finite Hilbert sequence theorem to uniformly bounded linear
Galerkin projections which agree on one nested block of solutions. The
operators need only be defined for that block. -/

public section

open Set
open SpaceTimeOptimality.PetrovGalerkin

namespace SpaceTimeOptimality.Optimality

universe u

/-- Uniform sublinear quasi-orthogonality on any finite block admitting stable
Galerkin restrictions. The estimate derives both four-index Céa and convex
variance separation from their action on the actual block members. -/
theorem nestedGalerkinProjection_quasiOrthogonality_internal (K : ℝ) (hK : 0<K) :
    let δ := 1-Real.logb 2 (max (3/2:ℝ) ((1/2:ℝ)+1/(16*(2*(1+K)^2)))⁻¹)
    0<δ ∧ ∃ C : ℝ, 0<C ∧ ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (x : ℕ → U) (n : ℕ) (hn : 1≤n) (P : ℕ → U →L[ℝ] U),
      (∀ i ∈ Finset.Icc 1 n, ‖P i‖≤K) →
      (∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P i (x j)=x (min i j)) →
      (∑ i ∈ Finset.Ico 1 n, ‖x (i+1)-x i‖^2) ≤ C*Real.rpow (n:ℝ) (1-δ)*‖x n-x 1‖^2 := by
  intro δ
  obtain ⟨hd,C,hC,hs⟩ := SpaceTimeOptimality.HilbertSequence.quasi_orthogonality.{u} (2*K) (2*(1+K)^2) (by positivity) (by positivity)
  refine ⟨hd,C,hC,?_⟩
  intro U _ _ _ x n hn P hop hact
  have hb (i) (hi : i∈Finset.Icc 1 n) (z : U) : ‖P i z‖≤K*‖z‖ :=
    ((P i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hop i hi) (norm_nonneg _))
  apply hs U x n hn
  · intro i j k l hi hij hjk hkl hl
    have hI : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi,le_trans hij (le_trans hjk (le_trans hkl hl))⟩
    have hJ : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi.trans hij,hjk.trans (hkl.trans hl)⟩
    have hK' : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi.trans (hij.trans hjk),hkl.trans hl⟩
    have hL : l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi.trans (hij.trans (hjk.trans hkl)),hl⟩
    let d := x l - x i
    have hk : P k d = x k-x i := by
      simp only [d,map_sub,hact k hK' l hL,hact k hK' i hI,min_eq_left hkl,min_eq_right (hij.trans hjk)]
    have hj : P j d = x j-x i := by
      simp only [d,map_sub,hact j hJ l hL,hact j hJ i hI,min_eq_left (hjk.trans hkl),min_eq_right hij]
    calc
      ‖x k-x j‖ = ‖P k d-P j d‖ := by rw [hk,hj,sub_sub_sub_cancel_right]
      _ ≤ ‖P k d‖+‖P j d‖ := norm_sub_le _ _
      _ ≤ K*‖d‖+K*‖d‖ := add_le_add (hb k hK' d) (hb j hJ d)
      _ = _ := by dsimp [d]; ring
  · intro I hI hIn w hw hsum hmax v hv
    classical
    let A := I.filter (fun i => 0<w i)
    have hA : A.Nonempty := by
      by_contra! he
      have hz (i) (hi : i∈I) : w i=0 := by
        by_contra h
        have hm : i∈A := Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne (hw i hi).1 (Ne.symm h)⟩
        simpa only [he,Finset.notMem_empty] using hm
      have := Finset.sum_eq_zero hz
      linarith only [this,hsum]
    let s := A.min' hA
    have hsA : s∈A := A.min'_mem hA
    obtain ⟨hsi,hsw⟩ := Finset.mem_filter.mp hsA
    have hsIn := hIn hsi
    let m := ∑ i ∈ I, w i • x i
    have hPx : P s m = x s := by
      change P s (∑ i ∈ I, w i • x i) = x s
      rw [map_sum]
      calc
        _ = ∑ i ∈ I, w i • x s := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hp : 0 < w i
          · have hle : s ≤ i := A.min'_le _ (Finset.mem_filter.mpr ⟨hi,hp⟩)
            rw [map_smul,hact s hsIn i (hIn hi),min_eq_left hle]
          · simp only [le_antisymm (le_of_not_gt hp) (hw i hi).1,zero_smul,map_zero]
        _ = x s := by rw [← Finset.sum_smul,hsum,one_smul]
    let B := LinearMap.ker ((P s).toLinearMap-LinearMap.id)
    have hvB : v∈B := by
      apply convexHull_min (t := (B : Set U)) ?_ B.convex hv
      rintro _ ⟨i,hi,rfl⟩
      change P s (x i)-x i=0
      rw [hact s hsIn i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.1⟩),min_eq_right (hi.2.2 s hsi),sub_self]
    have hvFixed : P s v = v := sub_eq_zero.mp (show P s v-v=0 from hvB)
    have hdist : ‖x s-m‖ ≤ (1+K)*‖m-v‖ := by
      calc
        _ ≤ ‖x s-v‖+‖v-m‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖P s (m-v)‖+‖m-v‖ := by rw [map_sub,hPx,hvFixed,norm_sub_rev v m]
        _ ≤ K*‖m-v‖+‖m-v‖ := add_le_add (hb s hsIn _) le_rfl
        _ = _ := by ring
    have hvar := maximalVariance_le_two_active_distance_internal x n hn I hI hIn w hw hsum hmax s hsi hsw
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    exact hvar.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤2)).trans_eq (by rw [mul_pow]; ring))

end SpaceTimeOptimality.Optimality
