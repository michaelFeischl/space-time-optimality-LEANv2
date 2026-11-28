module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeightedEndpointRefinementInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Summation of the two spatial weights over all temporal descendants.
The projection at the old outgoing endpoint occurs only on the last child. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private theorem ioc_energy_eq_integral {a b : ℝ} (hab : a ≤ b) (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ‖g‖^2 = ∫ t in a..b, ‖g t‖^2 := by
  rw [← real_inner_self_eq_norm_sq g, L2.inner_def, intervalIntegral.integral_of_le hab]
  simp only [real_inner_self_eq_norm_sq]

/-- L² energies of the exact restrictions to contiguous positive subintervals
sum to the original squared norm. -/
theorem heatIocL2Restriction_sum_sq_internal {n : ℕ}
    (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (g : Lp Z 2 (volume.restrict (Ioc (z 0) (z (Fin.last n))))) :
    let R := fun j : Fin n => heatIocL2RestrictionInternal (Z := Z)
      (hz.monotone (Fin.zero_le j.castSucc)) (hz.monotone (Fin.le_last j.succ))
    (∑ j : Fin n, ‖R j g‖^2) = ‖g‖^2 := by
  intro R
  let F := fun t : ℝ => ∫ x in z 0..t, ‖g x‖^2
  have hint : IntegrableOn (fun t : ℝ => ‖g t‖^2) (Ioc (z 0) (z (Fin.last n))) :=
    (Lp.memLp g).integrable_norm_pow (by decide)
  have hi {u v : Fin (n+1)} (huv : u ≤ v) :
      IntervalIntegrable (fun x => ‖g x‖^2) volume (z u) (z v) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hz.monotone huv)).mpr
      (hint.mono_set (Ioc_subset_Ioc (hz.monotone (Fin.zero_le _)) (hz.monotone (Fin.le_last _))))
  have hcell (j : Fin n) : ‖R j g‖^2 = F (z j.succ) - F (z j.castSucc) := by
    rw [ioc_energy_eq_integral (hz j.castSucc_lt_succ).le]
    have hreplace : (∫ x in z j.castSucc..z j.succ, ‖(R j g) x‖^2) =
        ∫ x in z j.castSucc..z j.succ, ‖g x‖^2 := by
      rw [intervalIntegral.integral_of_le (hz j.castSucc_lt_succ).le,
        intervalIntegral.integral_of_le (hz j.castSucc_lt_succ).le]
      exact integral_congr_ae ((heatIocL2RestrictionInternal_ae _ _ g).mono (fun t ht => by
        change ‖(R j g) t‖^2 = ‖g t‖^2
        rw [show (R j g) t = g t from ht]))
    rw [hreplace]
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals (hi (Fin.zero_le j.castSucc)) (hi j.castSucc_le_succ)
  simp_rw [hcell]
  rw [Finset.sum_sub_distrib,ioc_energy_eq_integral (hz.monotone (Fin.zero_le _))]
  have htel := (Fin.sum_univ_succ (fun j => F (z j))).symm.trans (Fin.sum_univ_castSucc (fun j => F (z j)))
  have hf : F (z 0) = 0 := intervalIntegral.integral_same
  change _ = F (z (Fin.last n))
  linarith

private theorem heatIocL2Restriction_norm_le_internal {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ‖heatIocL2RestrictionInternal hac hdb g‖ ≤ ‖g‖ := by
  have hle := Measure.restrict_mono_set volume (Ioc_subset_Ioc hac hdb)
  have he : heatIocL2RestrictionInternal hac hdb g = ((Lp.memLp g).mono_measure hle).toLp g :=
    Lp.ext ((heatIocL2RestrictionInternal_ae hac hdb g).trans (MemLp.coeFn_toLp _).symm)
  rw [he,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne (eLpNorm_mono_measure g (Measure.restrict_mono_set volume (Ioc_subset_Ioc hac hdb)))

/-- Summing on every child gives the parent weighted energy bound times ρ.
For a marked interval prism the choices ρ=1/4 and ρ=1/2 apply respectively
to the squared cell-size and linear face-size weights in dimension one. -/
theorem heatEndpoint_weighted_partition_le_internal {n : ℕ}
    (z : Fin (n+2) → ℝ) (hz : StrictMono z) (k : ℕ) (u U : Fin (n+1) → ℝ)
    (h H ρ : ℝ) (hρ : 0 ≤ ρ) (hh : h ≤ H)
    (hu : ∀ j, u j ≤ ρ*h) (hU : ∀ j, j ≠ Fin.last n → U j ≤ ρ*h) (hfinal : U (Fin.last n) ≤ ρ*H)
    (g : Lp Z 2 (volume.restrict (Ioc (z 0) (z (Fin.last (n+1)))))) :
    let a := z 0
    let b := z (Fin.last (n+1))
    let E := heatEndpointComplementProjection Z a b (hz (Fin.zero_lt_one.trans_le (Fin.le_last 1))) k
    let R := fun j : Fin (n+1) => heatIocL2RestrictionInternal (Z := Z)
      (hz.monotone (Fin.zero_le j.castSucc)) (hz.monotone (Fin.le_last j.succ))
    let Ec := fun j : Fin (n+1) => heatEndpointComplementProjection Z (z j.castSucc) (z j.succ) (hz j.castSucc_lt_succ) k
    (∑ j, (u j*‖R j g‖^2 + (U j-u j)*‖Ec j (R j g)‖^2)) ≤
      ρ*(h*‖g‖^2 + (H-h)*‖E g‖^2) := by
  intro a b E R Ec
  let last := Fin.last n
  let extra := (ρ*H - ρ*h)*‖E g‖^2
  have hdiff := mul_le_mul_of_nonneg_left hh hρ
  have ht (j : Fin (n+1)) : u j*‖R j g‖^2 + (U j-u j)*‖Ec j (R j g)‖^2 ≤
      ρ*h*‖R j g‖^2 + (if j = last then extra else 0) := by
    by_cases hj : j = last
    · subst j
      rw [ite_eq_left rfl]
      have hl := heatEndpoint_weighted_finalChild_le_internal (hz.monotone (Fin.zero_le last.castSucc))
        (hz last.castSucc_lt_succ) k (hu last) hfinal hdiff g
      apply hl.trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (heatIocL2Restriction_norm_le_internal (hz.monotone (Fin.zero_le last.castSucc)) (le_refl b) (E g)) 2)
        (sub_nonneg.mpr hdiff))
    · rw [ite_eq_right hj,add_zero]
      exact heatEndpoint_weighted_interior_le_internal (hz j.castSucc_lt_succ) k (hu j) (hU j hj) (R j g)
  apply (Finset.sum_le_sum (fun j _ => ht j)).trans_eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum,heatIocL2Restriction_sum_sq_internal z hz g]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  dsimp only [extra]
  ring

end SpaceTimeOptimality.Optimality
