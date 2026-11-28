module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationGradientRangeInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalPrimitiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleMassInternal

/-! Zero extension of physical polynomial derivatives and their exact
realization as genuine spatial H¹₀ tests, including boundary cells. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- The integral from the left of the zero-extended cell derivative. -/
noncomputable def SpatialInterval.cellClampedPrimitiveInternal (c : SpatialInterval) (q : ℝ[X]) (x : ℝ) : ℝ :=
  q.eval (max c.left (min x c.right))-q.eval c.left

/-- The actual half-open-cell zero extension of the polynomial derivative. -/
noncomputable def SpatialInterval.cellZeroDerivativeInternal (c : SpatialInterval) (q : ℝ[X]) : ℝ → ℝ :=
  (Ioc c.left c.right).indicator q.derivative.eval

theorem SpatialInterval.cellZeroDerivative_memLp_internal (c : SpatialInterval) (q : ℝ[X]) :
    MemLp (c.cellZeroDerivativeInternal q) 2 volume := by
  apply (memLp_indicator_iff_restrict (s:=Ioc c.left c.right) (f:=q.derivative.eval) (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mpr
  apply (memLp_two_iff_integrable_sq q.derivative.differentiable.continuous.aestronglyMeasurable).mpr
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le c.left_lt_right.le).mp ((q.derivative.differentiable.continuous.pow 2).intervalIntegrable _ _)

theorem SpatialInterval.cellZeroDerivative_primitive_internal (c : SpatialInterval) (q : ℝ[X]) (s x : ℝ)
    (hs : s≤c.left) (hx : s≤x) :
    (∫ t in s..x,c.cellZeroDerivativeInternal q t)=c.cellClampedPrimitiveInternal q x := by
  rw [intervalIntegral.integral_of_le hx,cellZeroDerivativeInternal,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,max_eq_right hs]
  unfold cellClampedPrimitiveInternal
  by_cases h : c.left≤min x c.right
  · rw [max_eq_right h,← intervalIntegral.integral_of_le h]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => q.hasDerivAt t) (q.derivative.continuous.intervalIntegrable _ _)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),setIntegral_empty,max_eq_left (le_of_not_ge h),sub_self]

/-- Any finite family of zero-extended cell derivatives whose total
increments cancel is the actual weak derivative of a global H¹₀ test.
Its value is exactly the sum of the clamped physical primitives,
including at every shared endpoint via its continuous representative. -/
theorem SpatialInterval.exists_cellPolynomialTest_internal (D : SpatialInterval)
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    {ι : Type*} [Fintype ι] (c : ι → SpatialInterval) (q : ι → ℝ[X])
    (hD : ∀ i,D.left≤(c i).left ∧ (c i).right≤D.right)
    (hsum : (∑ i,((q i).eval (c i).right-(q i).eval (c i).left))=0) :
    ∃ v : SpatialH10 n₁ D.openDomain,
      (⇑(D.h10CoordinateDerivativeInternal v)=ᵐ[volume.restrict (Ioo D.left D.right)] fun t => ∑ i,(c i).cellZeroDerivativeInternal (q i) t) ∧
      (⇑(D.h10CoordinateValueInternal v)=ᵐ[volume.restrict (Ioo D.left D.right)] fun t => ∑ i,(c i).cellClampedPrimitiveInternal (q i) t) := by
  classical
  let Z := fun t : ℝ => ∑ i,(c i).cellZeroDerivativeInternal (q i) t
  let F := fun t : ℝ => ∑ i,(c i).cellClampedPrimitiveInternal (q i) t
  let μ := volume.restrict (Ioo D.left D.right)
  have hZ : MemLp Z 2 μ := (memLp_finsetSum Finset.univ (fun i _ => (c i).cellZeroDerivative_memLp_internal (q i))).mono_measure Measure.restrict_le_self
  let L := hZ.toLp Z
  have hL : ⇑L=ᵐ[μ] Z := hZ.coeFn_toLp
  have primitive (x : ℝ) (hx : x∈Icc D.left D.right) : (∫ t in D.left..x,L t)=F x := by
    have ht : (∫ t in D.left..x,L t)=∫ t in D.left..x,Z t := by
      rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hL.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo le_rfl hx.2))))
    rw [ht]
    dsimp only [Z,F]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => (c i).cellZeroDerivative_primitive_internal (q i) D.left x (hD i).1 hx.1
    · intro i _
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      exact ((c i).cellZeroDerivative_memLp_internal (q i) |>.mono_measure (Measure.restrict_le_self (s:=Ioc D.left x))).integrable (by norm_num)
  have hF : F D.right=0 := by
    apply Eq.trans _ hsum
    apply Finset.sum_congr rfl
    intro i _
    simp only [SpatialInterval.cellClampedPrimitiveInternal,min_eq_right (hD i).2,max_eq_right (c i).left_lt_right.le]
  have hm : (∫ t in Ioo D.left D.right,L t)=0 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le D.left_lt_right.le,primitive D.right ⟨D.left_lt_right.le,le_rfl⟩,hF]
  obtain ⟨v,hv⟩ := D.dirichletCoordinateGradient_exists_internal L hm
  have hd : D.h10CoordinateDerivativeInternal v=L := hv
  obtain ⟨f,_,hf0,_,hae,hinc⟩ := D.h10_exists_coordinatePrimitive_internal v
  refine ⟨v,hd ▸ hL,hae.trans ?_⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=D.left) (b:=D.right))] with t ht
  have eqn := hinc D.left t le_rfl ht.1.le ht.2.le
  rw [hf0,sub_zero,hd] at eqn
  exact eqn.trans (primitive t ⟨ht.1.le,ht.2.le⟩)

end SpaceTimeOptimality.Optimality
