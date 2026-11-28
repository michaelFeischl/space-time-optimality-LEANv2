module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestEndpointIntegralInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationFEInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationGradientRangeInternal

/-! The continuous nodal interpolant is a member of the actual conforming
space on any physical interval forest, with uniform cellwise L² error. -/

public section

open Set MeasureTheory Polynomial Classical

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} {roots : {q : ℕ // 0<q}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μD" => volume.restrict (Ioo D.left D.right)

/-- The actual Sobolev field has a conforming FE interpolant matching both
endpoint traces on every underlying leaf, for every polynomial degree
p≥1. Its unweighted derivative estimate and h⁻¹-weighted value estimate use
the actual weak derivative and have absolute, mesh-independent constants. -/
theorem OneDimForestMesh.exists_nodalFE_cellEstimates_internal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1≤q}) (u : V) :
    ∃ (v : V) (w z : ℝ → ℝ), v∈oneDimConformingFESpace D roots p M ∧
      Continuous w ∧ ContinuousOn z (Icc D.left D.right) ∧
      D.h10CoordinateValueInternal u =ᵐ[μD] w ∧ D.h10CoordinateValueInternal v =ᵐ[μD] z ∧
      ∀ c : M.cells.toFinset,
        (∀ t∈Icc c.val.left c.val.right, z t=oneDimEndpointInterpolant c.val.left c.val.right w t) ∧
        (∫ t in c.val.left..c.val.right,(w t-z t)^2)≤
          4*(c.val.right-c.val.left)^2*(∫ t in c.val.left..c.val.right,(D.h10CoordinateDerivativeInternal u t : ℝ)^2) := by
  obtain ⟨w,hw,hwL,hwR,hwu,hcell⟩ := D.h10_exists_nodalEstimates_internal u
  let du := D.h10CoordinateDerivativeInternal u
  let m := fun c : M.cells.toFinset => (w c.val.right-w c.val.left)/(c.val.right-c.val.left)
  obtain ⟨g,hg⟩ := M.exists_piecewisePolynomialLp_internal (fun c => C (m c))
  have hconst (c : M.cells.toFinset) : ⇑g =ᵐ[volume.restrict (Ioo c.val.left c.val.right)] (fun _ => m c) := by simpa using hg c
  have bounds (c : M.cells.toFinset) := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  have cellInt (c : M.cells.toFinset) :
      (∫ t in Ioo c.val.left c.val.right,g t)=(∫ t in Ioo c.val.left c.val.right,du t) := by
    rw [integral_congr_ae (hconst c),← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le c.val.left_lt_right.le,
      intervalIntegral.integral_const,smul_eq_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le c.val.left_lt_right.le,
      ← (hcell _ _ (bounds c).1 c.val.left_lt_right (bounds c).2).1]
    dsimp [m]
    field_simp [(sub_pos.mpr c.val.left_lt_right).ne']
  have higm : IntegrableOn (g : ℝ → ℝ) (Ioo D.left D.right) := (Lp.memLp g).integrable (by norm_num)
  have hidu : IntegrableOn (du : ℝ → ℝ) (Ioo D.left D.right) := (Lp.memLp du).integrable (by norm_num)
  have hmean : (∫ t in Ioo D.left D.right,g t)=0 := by
    rw [← M.sum_realCellIntegral_internal _ higm]
    simp_rw [cellInt]
    rw [M.sum_realCellIntegral_internal _ hidu,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le D.left_lt_right.le,
      ← (hcell _ _ le_rfl D.left_lt_right le_rfl).1,hwL,hwR,sub_zero]
  obtain ⟨v,hv⟩ := D.dirichletCoordinateGradient_exists_internal g hmean
  have hd : D.h10CoordinateDerivativeInternal v=g := hv
  let q : M.cells.toFinset → degreeLT ℝ (p.val+1) := fun c => ⟨C (m c)*X,mem_degreeLT.mpr
    (lt_of_le_of_lt (degree_mul_le ..) (by have := p.property; calc
      (C (m c)).degree+X.degree ≤ (0:WithBot ℕ)+1 := add_le_add degree_C_le (by simp)
      _ < _ := by exact_mod_cast Nat.lt_succ_of_le this))⟩
  have hfe := M.mem_fe_of_coordinateGradientPolynomial_internal p v q (fun c => by simpa [q,hd] using hconst c)
  obtain ⟨z,hz,hzL,_,hzv,hzFTC⟩ := D.h10_exists_coordinatePrimitive_internal v
  have hdif := higm.sub hidu
  have zeroCell (c : M.cells.toFinset) : (∫ t in Ioo c.val.left c.val.right, (g t-du t:ℝ))=0 := by
    rw [integral_sub (higm.mono_set (Ioo_subset_Ioo (bounds c).1 (bounds c).2))
      (hidu.mono_set (Ioo_subset_Ioo (bounds c).1 (bounds c).2)),cellInt,sub_self]
  have iz (c : M.cells.toFinset) : z c.val.left=w c.val.left := by
    have hh := M.integral_to_leaf_left_eq_zero_internal (fun t => (g t-du t:ℝ)) hdif zeroCell c
    have hsub := Ioo_subset_Ioo (a₁:=D.left) le_rfl (c.val.left_lt_right.le.trans (bounds c).2)
    have ig : IntervalIntegrable (g : ℝ → ℝ) volume D.left c.val.left :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (bounds c).1).mpr (higm.mono_set hsub)
    have iu : IntervalIntegrable (du : ℝ → ℝ) volume D.left c.val.left :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (bounds c).1).mpr (hidu.mono_set hsub)
    rw [intervalIntegral.integral_sub ig iu] at hh
    have hA := hzFTC _ _ le_rfl (bounds c).1 (c.val.left_lt_right.le.trans (bounds c).2)
    rw [hd,hzL,sub_zero] at hA
    by_cases he : D.left=c.val.left
    · rw [← he,hzL,hwL]
    · have hB := (hcell _ _ le_rfl (lt_of_le_of_ne (bounds c).1 he) (c.val.left_lt_right.le.trans (bounds c).2)).1
      rw [hwL,sub_zero] at hB
      linarith only [hh,hA,hB]
  refine ⟨v,w,z,hfe,hw,hz,hwu,hzv,?_⟩
  intro c
  have hmatch (t : ℝ) (ht : t∈Icc c.val.left c.val.right) :
      z t=oneDimEndpointInterpolant c.val.left c.val.right w t := by
    have h := hzFTC c.val.left t (bounds c).1 ht.1 (ht.2.trans (bounds c).2)
    rw [hd,intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo] at h
    have hconst' := (hconst c).filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))
    rw [integral_congr_ae hconst',← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_const,smul_eq_mul,iz c] at h
    unfold oneDimEndpointInterpolant
    exact (eq_add_of_sub_eq h).trans (by dsimp [m]; ring)
  refine ⟨hmatch,?_⟩
  apply le_trans _ (hcell _ _ (bounds c).1 c.val.left_lt_right (bounds c).2).2.2
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t ht
  change (w t-z t)^2=_
  rw [hmatch t (by simpa only [uIcc_of_le c.val.left_lt_right.le] using ht)]

end SpaceTimeOptimality.Optimality
