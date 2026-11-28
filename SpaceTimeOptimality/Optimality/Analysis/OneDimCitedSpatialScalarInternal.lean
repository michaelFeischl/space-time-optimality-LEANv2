module

public import Mathlib

/-! Elementary squared two-patch Young bound used to combine the source
one-sided spatial stability and strict-descendant reduction estimates. -/

public section

namespace SpaceTimeOptimality.Optimality

theorem oneDimCitedSpatial_patch_sq_young_internal {x y z δ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hδ : 0 < δ)
    (h : x ≤ y + z) :
    x ^ 2 ≤ (1 + δ) * y ^ 2 + (1 + 1 / δ) * z ^ 2 := by
  have hs : x ^ 2 ≤ (y + z) ^ 2 :=
    (sq_le_sq₀ hx (add_nonneg hy hz)).mpr h
  have hmul := mul_le_mul_of_nonneg_left hs hδ.le
  have hid : δ * ((1 + δ) * y ^ 2 + (1 + 1 / δ) * z ^ 2) -
      δ * (y + z) ^ 2 = (δ * y - z) ^ 2 := by
    field_simp
    <;> ring
  have hpos := sq_nonneg (δ * y - z)
  nlinarith only [hmul, hid, hpos, hδ]

/-- The two source patch estimates yield the squared contraction with the
same Young parameter. This arithmetic lemma assumes only their scalar
conclusions; it makes no claim that A1x or A2x has been proved. -/
theorem oneDimCitedSpatial_twoPatch_young_internal
    {unmarked marked oldUnmarked oldMarked errUnmarked errMarked δ : ℝ}
    (hu : 0 ≤ unmarked) (hm : 0 ≤ marked)
    (hou : 0 ≤ oldUnmarked) (hom : 0 ≤ oldMarked)
    (heu : 0 ≤ errUnmarked) (hem : 0 ≤ errMarked)
    (hδ : 0 < δ)
    (hA1 : unmarked ≤ oldUnmarked + errUnmarked)
    (hA2 : marked ≤ Real.sqrt (1 / 2 : ℝ) * oldMarked + errMarked) :
    unmarked ^ 2 + marked ^ 2 ≤
      (1 + δ) * (oldUnmarked ^ 2 + (1 / 2 : ℝ) * oldMarked ^ 2) +
      (1 + 1 / δ) * (errUnmarked ^ 2 + errMarked ^ 2) := by
  have hhalf : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
  have h1 := oneDimCitedSpatial_patch_sq_young_internal hu hou heu hδ hA1
  have h2 := oneDimCitedSpatial_patch_sq_young_internal hm (mul_nonneg hhalf hom) hem hδ hA2
  have hs : (Real.sqrt (1 / 2 : ℝ) * oldMarked) ^ 2 =
      (1 / 2 : ℝ) * oldMarked ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hs] at h2
  nlinarith only [h1, h2]

end SpaceTimeOptimality.Optimality
