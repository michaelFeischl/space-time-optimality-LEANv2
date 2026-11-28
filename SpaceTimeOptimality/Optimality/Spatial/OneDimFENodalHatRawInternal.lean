module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The scalar tent centered at an actual interior one-dimensional mesh
vertex, before placing it in the zero-boundary Sobolev graph closure. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A continuous scalar tent with zero support outside [a,c] and unit value
at b when a<b<c. -/
noncomputable def oneDimFENodalHatScalarInternal (a b c x : ℝ) : ℝ :=
  max 0 (min ((x-a)/(b-a)) ((c-x)/(c-b)))

theorem oneDimFENodalHatScalarInternal_continuous
    (a b c : ℝ) : Continuous (oneDimFENodalHatScalarInternal a b c) := by
  unfold oneDimFENodalHatScalarInternal
  fun_prop

theorem oneDimFENodalHatScalarInternal_at_center
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    oneDimFENodalHatScalarInternal a b c b = 1 := by
  have hba : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hcb : c-b ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
  simp [oneDimFENodalHatScalarInternal, hba, hcb]

theorem oneDimFENodalHatScalarInternal_zero_left
    {a b c x : ℝ} (hab : a < b) (hx : x ≤ a) :
    oneDimFENodalHatScalarInternal a b c x = 0 := by
  have hfirst : (x-a)/(b-a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  have hmin : min ((x-a)/(b-a)) ((c-x)/(c-b)) ≤ 0 :=
    (min_le_left _ _).trans hfirst
  exact max_eq_left hmin

theorem oneDimFENodalHatScalarInternal_zero_right
    {a b c x : ℝ} (hbc : b < c) (hx : c ≤ x) :
    oneDimFENodalHatScalarInternal a b c x = 0 := by
  have hsecond : (c-x)/(c-b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hbc).le
  have hmin : min ((x-a)/(b-a)) ((c-x)/(c-b)) ≤ 0 :=
    (min_le_right _ _).trans hsecond
  exact max_eq_left hmin

/-- On the left neighboring cell the tent is its increasing affine branch. -/
theorem oneDimFENodalHatScalarInternal_left
    {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hax : a ≤ x) (hxb : x ≤ b) :
    oneDimFENodalHatScalarInternal a b c x = (x-a)/(b-a) := by
  have hba : 0 < b-a := sub_pos.mpr hab
  have hcb : 0 < c-b := sub_pos.mpr hbc
  have hfirst : 0 ≤ (x-a)/(b-a) :=
    div_nonneg (sub_nonneg.mpr hax) hba.le
  have horder : (x-a)/(b-a) ≤ (c-x)/(c-b) := by
    rw [div_le_div_iff₀ hba hcb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr (lt_trans hab hbc)).le]
  simp [oneDimFENodalHatScalarInternal, min_eq_left horder,
    max_eq_right hfirst]

/-- On the right neighboring cell the tent is its decreasing affine branch. -/
theorem oneDimFENodalHatScalarInternal_right
    {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hbx : b ≤ x) (hxc : x ≤ c) :
    oneDimFENodalHatScalarInternal a b c x = (c-x)/(c-b) := by
  have hba : 0 < b-a := sub_pos.mpr hab
  have hcb : 0 < c-b := sub_pos.mpr hbc
  have hsecond : 0 ≤ (c-x)/(c-b) :=
    div_nonneg (sub_nonneg.mpr hxc) hcb.le
  have horder : (c-x)/(c-b) ≤ (x-a)/(b-a) := by
    rw [div_le_div_iff₀ hcb hba]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbx) (sub_pos.mpr (lt_trans hab hbc)).le]
  simp [oneDimFENodalHatScalarInternal, min_eq_right horder,
    max_eq_right hsecond]

/-- The tent has compact support even when its two neighboring mesh cells
touch the boundary of the ambient spatial interval. -/
theorem oneDimFENodalHatScalarInternal_hasCompactSupport
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    HasCompactSupport (oneDimFENodalHatScalarInternal a b c) := by
  have hs : Function.support (oneDimFENodalHatScalarInternal a b c) ⊆ Set.Icc a c := by
    intro x hx
    constructor
    · by_contra h
      exact hx (oneDimFENodalHatScalarInternal_zero_left hab (le_of_not_ge h))
    · by_contra h
      exact hx (oneDimFENodalHatScalarInternal_zero_right hbc (le_of_not_ge h))
  have ht : tsupport (oneDimFENodalHatScalarInternal a b c) ⊆ Set.Icc a c :=
    closure_minimal hs isClosed_Icc
  exact isCompact_Icc.of_isClosed_subset isClosed_closure ht

end SpaceTimeOptimality.Optimality
