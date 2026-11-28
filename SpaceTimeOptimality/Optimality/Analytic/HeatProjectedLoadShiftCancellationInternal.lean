module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAffineTrialFunctionalInternal

/-! Restriction and cancellation for one common polynomial-reproduced load
correction on two nested physical time intervals. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

theorem heatSubintervalL2Restrict_sub_internal
    {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ}
    (ha : a ≤ c) (hb : d ≤ b) (f g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatSubintervalL2RestrictInternal ha hb (f - g) =
      heatSubintervalL2RestrictInternal ha hb f - heatSubintervalL2RestrictInternal ha hb g := by
  apply Lp.ext
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))
  filter_upwards [heatSubintervalL2RestrictInternal_ae ha hb (f - g),
    (Lp.coeFn_sub f g).filter_mono hμ,
    heatSubintervalL2RestrictInternal_ae ha hb f,
    heatSubintervalL2RestrictInternal_ae ha hb g,
    Lp.coeFn_sub (heatSubintervalL2RestrictInternal ha hb f)
      (heatSubintervalL2RestrictInternal ha hb g)] with t hr hsub hf hg hR
  exact hr.trans (hsub.trans ((congrArg₂ (· - ·) hf.symm hg.symm).trans hR.symm))

theorem heatSubintervalL2Restrict_trans_internal
    {E : Type*} [NormedAddCommGroup E] {α β a b c d : ℝ}
    (hα : α ≤ a) (hβ : b ≤ β) (ha : a ≤ c) (hb : d ≤ b)
    (g : Lp E 2 (volume.restrict (Ioo α β))) :
    heatSubintervalL2RestrictInternal ha hb (heatSubintervalL2RestrictInternal hα hβ g) =
      heatSubintervalL2RestrictInternal (hα.trans ha) (hb.trans hβ) g := by
  apply Lp.ext
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))
  filter_upwards [heatSubintervalL2RestrictInternal_ae ha hb
      (heatSubintervalL2RestrictInternal hα hβ g),
    (heatSubintervalL2RestrictInternal_ae hα hβ g).filter_mono hμ,
    heatSubintervalL2RestrictInternal_ae (hα.trans ha) (hb.trans hβ) g] with t hf hc hg
  exact hf.trans (hc.trans hg.symm)

/-- A common global correction fixed by both physical projectors disappears
from their projected-load increment. The two reproduction premises are the
precise local inputs; the planar lifting application proves both. -/
theorem heatProjectedLoad_shift_cancel_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (k : ℕ) {α β a b c d : ℝ} (hα : α ≤ a) (hβ : b ≤ β)
    (ha : a ≤ c) (hb : d ≤ b) (hcd : c < d)
    (G : Lp E 2 (volume.restrict (Ioo α β))) :
    let R := heatSubintervalL2RestrictInternal (E := E) ha hb
    let Pc := heatHilbertSlabPolynomialProjection_internal k a b (ha.trans_lt (hcd.trans_le hb))
    let Pf := heatHilbertSlabPolynomialProjection_internal k c d hcd
    let Wc := heatSubintervalL2RestrictInternal hα hβ G
    let Wf := heatSubintervalL2RestrictInternal (hα.trans ha) (hb.trans hβ) G
    Pc Wc = Wc → Pf Wf = Wf →
      ∀ g, Pf (R g - Wf) - R (Pc (g - Wc)) = Pf (R g) - R (Pc g) := by
  intro R Pc Pf Wc Wf hc hf g
  have hR : R Wc = Wf := heatSubintervalL2Restrict_trans_internal hα hβ ha hb G
  have hsub : R (Pc g - Wc) = R (Pc g) - R Wc :=
    heatSubintervalL2Restrict_sub_internal ha hb _ _
  rw [map_sub, map_sub, hc, hf, hsub, hR]
  abel

end SpaceTimeOptimality.Optimality
