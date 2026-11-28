module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauQuotientRootInternal

/-!
# Count all interior roots of the weighted orthogonal polynomial

The multiset proof uses every interior root with multiplicity. If fewer than
`j+1` are present, their product is a valid degree-`≤j` orthogonality test;
the quotient-root theorem produces an additional interior root, contradicting
the exhaustive filtered root multiset.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrthogonalPolynomial_interior_root_count_internal
    (j : ℕ) :
    j + 1 ≤
      ((heatRightRadauOrthogonalPolynomial_internal j).roots.filter
        (fun r : ℝ => r ∈ Ioo (0 : ℝ) 1)).card := by
  classical
  let p := heatRightRadauOrthogonalPolynomial_internal j
  let P : ℝ → Prop := fun r => r ∈ Ioo (0 : ℝ) 1
  let M : Multiset ℝ := p.roots.filter P
  let Q : ℝ[X] := (M.map fun r => X - C r).prod
  have hpNe : p ≠ 0 := (heatRightRadauOrthogonalPolynomial_monic_internal j).ne_zero
  have hQNe : Q ≠ 0 := (monic_multisetProd_X_sub_C M).ne_zero
  have hQDegree : Q.natDegree = M.card :=
    natDegree_multiset_prod_X_sub_C_eq_card M
  by_contra hsmall
  have hMCard : M.card ≤ j := by
    dsimp [M, P, p] at hsmall ⊢
    omega
  have hQDegreeLe : Q.natDegree ≤ j := by omega
  have hQDiv : Q ∣ p :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hpNe M).mpr
      (Multiset.filter_le P p.roots)
  obtain ⟨R, hR⟩ := hQDiv
  have hRNe : R ≠ 0 := by
    intro hzero
    apply hpNe
    simpa [hzero] using hR
  obtain ⟨r, hrIoo, hrRoot⟩ :=
    heatRightRadauOrthogonalPolynomial_quotient_root_internal
      j Q R hR hQNe hQDegreeLe
  have hMulNe : Q * R ≠ 0 := mul_ne_zero hQNe hRNe
  have hRoots : p.roots = M + R.roots := by
    calc
      p.roots = (Q * R).roots := by rw [← hR]
      _ = Q.roots + R.roots := roots_mul hMulNe
      _ = M + R.roots := by rw [roots_multiset_prod_X_sub_C]
  have hMFilter : M.filter P = M := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  have hCardEq : M.card = M.card + (R.roots.filter P).card := by
    calc
      M.card = (p.roots.filter P).card := rfl
      _ = ((M + R.roots).filter P).card := by rw [hRoots]
      _ = M.card + (R.roots.filter P).card := by
        rw [Multiset.filter_add, hMFilter, Multiset.card_add]
  have hrMem : r ∈ R.roots.filter P :=
    Multiset.mem_filter.mpr
      ⟨(R.mem_roots hRNe).mpr hrRoot, hrIoo⟩
  have hPos : 0 < (R.roots.filter P).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨r, hrMem⟩
  omega

end SpaceTimeOptimality.Optimality
