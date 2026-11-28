module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bounded spatial maps commute with the full Hilbert-valued temporal L²
polynomial projection on a physical interval. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Applying a bounded spatial map to the Bochner polynomial class maps its finite
coefficient vector entry by entry. -/
theorem heatHilbertSlabPolynomialEvalLp_compLp_internal (A : E →L[ℝ] F)
    (k : ℕ) (a b : ℝ) (c : Fin (k+1) → E) :
    A.compLp (heatHilbertSlabPolynomialEvalLp_internal k a b c) =
      heatHilbertSlabPolynomialEvalLp_internal k a b (fun i => A (c i)) := by
  let g := heatHilbertSlabPolynomialEvalLp_internal k a b c
  let d := fun i => A (c i)
  have hg : ⇑g =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k c) := MemLp.coeFn_toLp _
  have hd : ⇑(heatHilbertSlabPolynomialEvalLp_internal k a b d) =ᵐ[volume.restrict (Ioo a b)]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k d) := MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [A.coeFn_compLp g,hg,hd] with t h h₁ h₂
  apply h.trans
  rw [h₁,h₂,heatTemporalPolynomial_ofCoeffs_eval,heatTemporalPolynomial_ofCoeffs_eval,map_sum]
  exact Finset.sum_congr rfl fun i _ => A.map_smul _ _

private theorem mem_of_comp (A : E →L[ℝ] F) (k : ℕ) (a b : ℝ) (hab : a<b)
    {v : Lp E 2 (volume.restrict (Ioo a b))}
    (hv : v ∈ heatHilbertSlabPolynomialClosedSubmodule_internal k a b hab) :
    A.compLp v ∈ heatHilbertSlabPolynomialClosedSubmodule_internal k a b hab := by
  obtain ⟨c,hc⟩ := hv
  change heatHilbertSlabPolynomialEvalLp_internal k a b c = v at hc
  refine ⟨fun i => A (c i),?_⟩
  rw [← hc]
  exact (heatHilbertSlabPolynomialEvalLp_compLp_internal A k a b c).symm

/-- Full degree-k time projection commutes with every bounded linear map on the
Hilbert fiber; the map can have arbitrary kernel and range. -/
theorem heatHilbertSlabPolynomialProjection_compLp_internal (A : E →L[ℝ] F)
    (k : ℕ) (a b : ℝ) (hab : a<b) (g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatHilbertSlabPolynomialProjection_internal k a b hab (A.compLp g) =
      A.compLp (heatHilbertSlabPolynomialProjection_internal k a b hab g) := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k a b hab
  let W := heatHilbertSlabPolynomialClosedSubmodule_internal (E := F) k a b hab
  let v := S.starProjection g
  change W.starProjection (A.compLp g) = A.compLp v
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (mem_of_comp A k a b hab (S.starProjection_apply_mem g))
  intro z hz
  have hp : A.adjoint.compLp z ∈ S := mem_of_comp A.adjoint k a b hab hz
  let L := A.compLpL 2 (volume.restrict (Ioo a b))
  change inner ℝ (L g - L v) z = 0
  rw [← L.map_sub]
  apply Eq.trans _ (S.starProjection_inner_eq_zero g _ hp)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLp (g-v),A.adjoint.coeFn_compLp z] with t h h'
  change inner ℝ (A.compLp (g-v) t) (z t) = inner ℝ ((g-v) t) (A.adjoint.compLp z t)
  rw [h,h']
  exact (A.adjoint_inner_right ((g-v) t) (z t)).symm

end SpaceTimeOptimality.Optimality
