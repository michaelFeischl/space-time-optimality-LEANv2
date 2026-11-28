module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunTwoEndpointInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading

/-! The short-run construction on actual physical cut coordinates, with the
run-length condition supplied by one-sided grading and a following long slab. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The last slab before a long slab, and hence every run containing it,
has the lower length needed by the endpoint taper construction. -/
theorem TimePartition.spectral_run_length_lower_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    {eig : ℝ} (heig : 0 < eig) (i j : Fin I.slabCount)
    (hnext : I.successor i = some j) (hlong : 1 ≤ eig*I.slabLength j)
    (l : Fin (I.slabCount+1)) (hl : l ≤ i.castSucc) :
    (Cg.val*eig)⁻¹ ≤ I.cut i.succ-I.cut l := by
  have hg := hgrad i j hnext
  have hc : 0 < Cg.val := lt_of_lt_of_le zero_lt_one Cg.property
  have hcut := I.cut_strictMono.monotone hl
  have hr : I.slabLength i ≤ I.cut i.succ-I.cut l := by
    exact sub_le_sub_left hcut _
  apply (inv_le_iff_one_le_mul₀ (mul_pos hc heig)).mpr
  calc
    1 ≤ eig*I.slabLength j := hlong
    _ ≤ eig*(Cg.val*I.slabLength i) := mul_le_mul_of_nonneg_left hg heig.le
    _ ≤ eig*(Cg.val*(I.cut i.succ-I.cut l)) := by gcongr
    _ = _ := by ring

/-- Translate the actual two-endpoint construction to any strictly ordered
physical cut sequence. No origin-zero or artificial partition presentation
is a premise of this form. -/
theorem heatSpectralShortRun_physicalEndpoints_internal
    {n : ℕ} (hn : 0 < n) (cut : Fin (n+1) → ℝ) (hcut : StrictMono cut)
    {eig Cg : ℝ} (heig : 0 < eig) (hCg : 1 ≤ Cg)
    (hlength : (Cg*eig)⁻¹ ≤ cut (Fin.last n)-cut 0)
    (hshort : ∀ i : Fin n, cut i.succ-cut i.castSucc ≤ eig⁻¹)
    (a b : ℝ) :
    ∃ (v : Fin (n+1) → ℝ) (P : Fin n → ℝ[X]),
      v 0 = a ∧ v (Fin.last n) = b ∧
      (∀ i, (P i).natDegree ≤ 1 ∧
        (P i).eval (cut i.castSucc) = v i.castSucc ∧
        (P i).eval (cut i.succ) = v i.succ) ∧
      (∑ i, (eig*(∫ t in cut i.castSucc..cut i.succ, ((P i).eval t)^2) +
        eig⁻¹*(∫ t in cut i.castSucc..cut i.succ,
          ((P i).derivative.eval t)^2))) ≤ 4*(1+Cg^2)*(a^2+b^2) := by
  have htotal : 0 < cut (Fin.last n)-cut 0 :=
    sub_pos.mpr (hcut (show (0 : Fin (n+1)) < Fin.last n from hn))
  let S : {t : ℝ // 0 < t} := ⟨cut (Fin.last n)-cut 0, htotal⟩
  let J : TimePartition S := {
    slabCount := n
    slabCount_pos := hn
    cut := fun i => cut i-cut 0
    cut_strictMono := fun _ _ hij => sub_lt_sub_right (hcut hij) _
    cut_zero := sub_self _
    cut_last := rfl }
  have hJs (i : Fin n) : J.cut i.succ-J.cut i.castSucc ≤ eig⁻¹ := by
    change (cut i.succ-cut 0)-(cut i.castSucc-cut 0) ≤ _
    simpa only [sub_sub_sub_cancel_right] using hshort i
  obtain ⟨v, P, hv0, hv1, hend, hE⟩ :=
    heatSpectralShortRun_twoEndpoint_internal J heig hCg hlength hJs a b
  let Q := fun i : Fin n => (P i).comp (X-C (cut 0))
  refine ⟨v, Q, hv0, hv1, ?_, ?_⟩
  · intro i
    have hd := hend i
    refine ⟨?_, ?_, ?_⟩
    · rw [show (Q i).natDegree=(P i).natDegree*(X-C (cut 0)).natDegree from natDegree_comp ..]
      exact (Nat.mul_le_mul hd.1 (by compute_degree : (X-C (cut 0)).natDegree ≤ 1)).trans
        (by decide : 1*1 ≤ (1 : ℕ))
    · simpa only [Q, eval_comp, eval_sub, eval_X, eval_C] using hd.2.1
    · simpa only [Q, eval_comp, eval_sub, eval_X, eval_C] using hd.2.2
  · have he (i : Fin n) (t : ℝ) : (Q i).eval t = (P i).eval (t-cut 0) := by simp [Q]
    have hd (i : Fin n) (t : ℝ) : (Q i).derivative.eval t = (P i).derivative.eval (t-cut 0) := by
      simp [Q, derivative_comp]
    have henergy (i : Fin n) :
        eig*(∫ t in cut i.castSucc..cut i.succ, ((Q i).eval t)^2) +
          eig⁻¹*(∫ t in cut i.castSucc..cut i.succ, ((Q i).derivative.eval t)^2) =
        eig*(∫ t in J.cut i.castSucc..J.cut i.succ, ((P i).eval t)^2) +
          eig⁻¹*(∫ t in J.cut i.castSucc..J.cut i.succ, ((P i).derivative.eval t)^2) := by
      simp only [he, hd]
      rw [intervalIntegral.integral_comp_sub_right (fun t => ((P i).eval t)^2),
        intervalIntegral.integral_comp_sub_right (fun t => ((P i).derivative.eval t)^2)]
    exact (Finset.sum_congr rfl (fun i _ => henergy i)).trans_le hE

end SpaceTimeOptimality.Optimality
