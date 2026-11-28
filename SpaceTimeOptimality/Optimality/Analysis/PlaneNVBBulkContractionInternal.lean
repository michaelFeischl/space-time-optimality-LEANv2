module

public import SpaceTimeOptimality.Optimality.Analysis.BulkMarkingInternal
public import SpaceTimeOptimality.Optimality.Semantics.TemporalSubdivisionCount
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar bulk contraction for the planar spatial and temporal reduction factors. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- For any planar bulk fraction and temporal degree, choose one Young parameter
and one strict contraction factor before the four old indicator masses are known.
The two marked coefficients are precisely the squared planar spatial and
equal-section temporal factors from the companion estimates. -/
theorem planeNVB_bulkContraction_constants_internal
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) (j : ℕ) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ tu xu tm xm : ℝ,
        0 ≤ tu → 0 ≤ xu → 0 ≤ tm → 0 ≤ xm →
        θ * (tu + xu + tm + xm) ≤ tm + xm →
        (1 + δ) *
          (tu + xu +
            (1 / (temporalSubdivisionCount ⟨j + 2, by omega⟩ : ℝ) ^ 2) * tm +
            Real.sqrt (1 / 2 : ℝ) * xm) ≤
          a * (tu + xu + tm + xm) := by
  let m : ℕ := temporalSubdivisionCount ⟨j + 2, by omega⟩
  let ct : ℝ := 1 / (m : ℝ) ^ 2
  let cx : ℝ := Real.sqrt (1 / 2 : ℝ)
  let q : ℝ := max ct cx
  let c : ℝ := 1 - θ * (1 - q)
  let δ : ℝ := (1 - c) / 2
  let a : ℝ := (1 + c) / 2
  have hmNat : 2 ≤ m := by
    dsimp [m, temporalSubdivisionCount]
    omega
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hmNat
  have hmSq : (1 : ℝ) < (m : ℝ) ^ 2 := by nlinarith
  have hct0 : 0 ≤ ct := by dsimp [ct]; positivity
  have hct1 : ct < 1 := by
    dsimp [ct]
    apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).2
    nlinarith
  have hcx0 : 0 ≤ cx := by exact Real.sqrt_nonneg _
  have hcx1 : cx < 1 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    dsimp [cx]
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hq0 : 0 ≤ q := le_trans hct0 (le_max_left _ _)
  have hq1 : q < 1 := max_lt hct1 hcx1
  have hc := bulkMarking_contractionFactor_mem_Ico θ q hθ hθle hq0 hq1
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hfactor : (1 + δ) * c ≤ a := by
    dsimp [δ, a]
    nlinarith [sq_nonneg (1 - c)]
  refine ⟨δ, a, hδ, ha0, ha1, ?_⟩
  intro tu xu tm xm htu hxu htm hxm hbulk
  have htotal : 0 ≤ tu + xu + tm + xm := by linarith
  have hmarked : 0 ≤ tm + xm := by linarith
  have hctq : ct ≤ q := le_max_left _ _
  have hcxq : cx ≤ q := le_max_right _ _
  have hmarkedContract : ct * tm + cx * xm ≤ q * (tm + xm) := by
    have ht := mul_le_mul_of_nonneg_right hctq htm
    have hx := mul_le_mul_of_nonneg_right hcxq hxm
    nlinarith
  have hbulkScaled : (1 - q) * (θ * (tu + xu + tm + xm)) ≤
      (1 - q) * (tm + xm) :=
    mul_le_mul_of_nonneg_left hbulk (by linarith)
  have hweighted : tu + xu + ct * tm + cx * xm ≤
      c * (tu + xu + tm + xm) := by
    dsimp [c]
    nlinarith [hmarkedContract, hbulkScaled]
  change (1 + δ) * (tu + xu + ct * tm + cx * xm) ≤
    a * (tu + xu + tm + xm)
  calc
    (1 + δ) * (tu + xu + ct * tm + cx * xm) ≤
        (1 + δ) * (c * (tu + xu + tm + xm)) :=
      mul_le_mul_of_nonneg_left hweighted (by linarith)
    _ = ((1 + δ) * c) * (tu + xu + tm + xm) := by ring
    _ ≤ a * (tu + xu + tm + xm) :=
      mul_le_mul_of_nonneg_right hfactor htotal

end SpaceTimeOptimality.Optimality
