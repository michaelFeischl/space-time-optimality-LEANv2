module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauNodalMomentEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPrismEndpointEnergyInternal

/-! Physical active and outgoing Radau weights in the spatial reliability
bound of the Radau companion paper. -/

public section
open Set MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The interior and outgoing residual samples on a cell or face are bounded
by its actual two-term estimator with factor (k+1)². All nonpolynomial data
in the physical volume residual are allowed. -/
theorem TimePartition.radauNodalMoment_weighted_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (low high : ℝ) (pos : 0≤low) (ord : low≤high)
    (g : Lp E 2 (volume.restrict (I.slab i))) (P : PolynomialModule ℝ E)
    (hm : IsHeatTimeMomentOnInternal _ _ (I.cut_strictMono i.castSucc_lt_succ) (j+2) g P) :
    let R := I.rightRadauSelectedPhysicalRuleAllInternal i j
    (∑ l,R.weight l*((if l=Fin.last (j+1) then high else low)*
      ‖PolynomialModule.eval (I.rightRadauNode i j l) P‖^2)) ≤
      ((j:ℝ)+3)^2*I.weightedEndpointEnergyInternal i (j+2) low high g := by
  intro R
  let last := Fin.last (j+1)
  let term l := R.weight l * ‖PolynomialModule.eval (I.rightRadauNode i j l) P‖^2
  have point (l) : R.weight l*((if l=last then high else low)*‖PolynomialModule.eval (I.rightRadauNode i j l) P‖^2) =
      low*term l + if l=last then (high-low)*term last else 0 := by
    by_cases eq : l=last
    · subst l; simp only [ite_true,term]; ring
    · simp only [ite_eq_right eq,add_zero,term]; ring
  have nodal := I.radauNodalMoment_energy_internal i j g P hm
  dsimp only at nodal
  rw [I.rightRadauSelectedPhysicalRuleAllInternal_node] at nodal
  have full : ∑ l,term l ≤ 9*‖g‖^2 := nodal.1
  have finalBound : term last ≤ ((j:ℝ)+3)^2*‖I.endpointComplementProjection i (j+2) E g‖^2 := by
    dsimp only [term,last]
    rw [I.rightRadauNode_last]
    convert nodal.2 using 2 <;> push_cast <;> ring
  have rate : (9:ℝ) ≤ ((j:ℝ)+3)^2 := by nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  refine (Finset.sum_congr rfl (fun l _ => point l)).le.trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _ ≤ _*(low*‖g‖^2+(high-low)*_)
  exact (add_le_add (mul_le_mul_of_nonneg_left (full.trans (mul_le_mul_of_nonneg_right rate (sq_nonneg _))) pos)
    (mul_le_mul_of_nonneg_left finalBound (sub_nonneg.mpr ord))).trans_eq (by ring)

end SpaceTimeOptimality.Optimality
