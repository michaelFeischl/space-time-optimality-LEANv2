module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabFunctionLpInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewisePolynomial

/-! Unique global L² class of the actual-slab right-Radau interpolation family. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- Equality of a global class's actual-slab restriction with a local class
gives equality of their representatives almost everywhere on that slab. -/
private theorem restriction_eq_implies_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (i : Fin P.slabCount)
    (u : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)))
    (z : Lp E 2 (volume.restrict (P.slab i)))
    (h : let hle : volume.restrict (P.slab i) ≤
          volume.restrict (Ioo 0 tEnd.val) := by
            rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
            exact heatTimeSlabMeasure_le_global_internal tEnd P i
         ((Lp.memLp u).mono_measure hle).toLp u = z) :
    (u : ℝ → E) =ᵐ[volume.restrict (P.slab i)] (z : ℝ → E) := by
  let hle : volume.restrict (P.slab i) ≤
      volume.restrict (Ioo 0 tEnd.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
    exact heatTimeSlabMeasure_le_global_internal tEnd P i
  have heq : ((Lp.memLp u).mono_measure hle).toLp u = z := h
  have hco : (Lp.memLp z).toLp (z : ℝ → E) = z :=
    Lp.toLp_coeFn z (Lp.memLp z)
  exact (MemLp.toLp_eq_toLp_iff
    ((Lp.memLp u).mono_measure hle) (Lp.memLp z)).mp (heq.trans hco.symm)


/-- For every family of continuous actual-slab inputs, the selected right-Radau interpolants determine exactly one global L² piecewise-polynomial class. -/
theorem rightRadauPiecewiseInterpolation_existsUnique
    {tEnd : {t : ℝ // 0 < t}} {P : TimePartition tEnd}
    {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ∀ i : Fin P.slabCount, ContinuousMap (P.slab i) E} :
    ∃! w : P.rightRadauPiecewisePolynomial j E,
      ∀ i : Fin P.slabCount,
        ∀ᵐ t ∂(volume.restrict (P.slab i)),
          ∀ ht : t ∈ P.slab i,
            (w.val : ℝ → E) t =
              (P.rightRadauInterpolation i j E (v i)).val ⟨t, ht⟩ := by
  classical
  let F (i : Fin P.slabCount) := P.rightRadauInterpolation i j E (v i)
  let hloc (i : Fin P.slabCount) :=
    P.rightRadauSlabPolynomial_existsUnique_lp_internal i j E (F i)
  let z (i : Fin P.slabCount) := (hloc i).choose
  have hz (i : Fin P.slabCount) :
      ∀ᵐ t ∂(volume.restrict (P.slab i)),
        ∀ ht : t ∈ P.slab i, (z i : ℝ → E) t = (F i).val ⟨t, ht⟩ :=
    (hloc i).choose_spec.left
  let hglob := heatTimeLp_actualSlab_restrictions_existsUnique_internal tEnd P z
  let w := hglob.choose
  have hwrest := hglob.choose_spec.left
  have hwcarrier : ∀ i : Fin P.slabCount,
      ∃ q : {q : PolynomialModule ℝ E //
          ∀ m : ℕ, j + 1 < m → q.coeff m = 0},
        MemLp.toLp w
          ((Lp.memLp w).mono_measure (by
            change volume.restrict (P.slab i) ≤ volume.restrict (Ioo 0 tEnd.val)
            have h := heatTimeSlabMeasure_le_global_internal tEnd P i
            rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i] at h
            exact h)) =
          heatPolynomialModule_evalLp_Ioc_internal
            (P.cut i.castSucc) (P.cut i.succ)
            (P.cut_strictMono i.castSucc_lt_succ) q.val := by
    intro i
    obtain ⟨q, hq⟩ := (F i).property
    refine ⟨q, ?_⟩
    have hpoly :
        (heatPolynomialModule_evalLp_Ioc_internal
          (P.cut i.castSucc) (P.cut i.succ)
          (P.cut_strictMono i.castSucc_lt_succ) q.val : ℝ → E) =ᵐ[
          volume.restrict (P.slab i)]
        (fun t : ℝ => PolynomialModule.eval t q.val) := by
      change ((heatPolynomialModule_eval_memLp_Ioc_internal q.val
        (P.cut i.castSucc) (P.cut i.succ)
        (P.cut_strictMono i.castSucc_lt_succ)).toLp
        (fun t : ℝ => PolynomialModule.eval t q.val) : ℝ → E) =ᵐ[_] _
      exact MemLp.coeFn_toLp _
    have hqae : ∀ᵐ t ∂(volume.restrict (P.slab i)),
        ∀ ht : t ∈ P.slab i,
          (heatPolynomialModule_evalLp_Ioc_internal
            (P.cut i.castSucc) (P.cut i.succ)
            (P.cut_strictMono i.castSucc_lt_succ) q.val : ℝ → E) t =
            (F i).val ⟨t, ht⟩ := by
      filter_upwards [hpoly] with t htpoly
      intro ht
      exact htpoly.trans (hq ⟨t, ht⟩).symm
    have hzeval := (hloc i).unique (hz i) hqae
    exact (hwrest i).trans hzeval
  let W : P.rightRadauPiecewisePolynomial j E := ⟨w, hwcarrier⟩
  have hW : ∀ i : Fin P.slabCount,
      ∀ᵐ t ∂(volume.restrict (P.slab i)),
        ∀ ht : t ∈ P.slab i,
          (W.val : ℝ → E) t = (F i).val ⟨t, ht⟩ := by
    intro i
    have hae := restriction_eq_implies_ae tEnd P i w (z i) (hwrest i)
    filter_upwards [hae, hz i] with t htw hzf
    intro ht
    exact (htw.trans (hzf ht))
  refine ⟨W, ?_, ?_⟩
  · simpa only [F] using hW
  · intro Y hY
    apply Subtype.ext
    have hYrest : ∀ i : Fin P.slabCount,
        let hle : volume.restrict (P.slab i) ≤
            volume.restrict (Ioo 0 tEnd.val) := by
              rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
              exact heatTimeSlabMeasure_le_global_internal tEnd P i
        ((Lp.memLp Y.val).mono_measure hle).toLp Y.val = z i := by
      intro i
      let hle : volume.restrict (P.slab i) ≤
          volume.restrict (Ioo 0 tEnd.val) := by
        rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
        exact heatTimeSlabMeasure_le_global_internal tEnd P i
      let yi : Lp E 2 (volume.restrict (P.slab i)) :=
        ((Lp.memLp Y.val).mono_measure hle).toLp Y.val
      have hyiae : (yi : ℝ → E) =ᵐ[volume.restrict (P.slab i)]
          (Y.val : ℝ → E) := MemLp.coeFn_toLp _
      have hyiface : ∀ᵐ t ∂(volume.restrict (P.slab i)),
          ∀ ht : t ∈ P.slab i, (yi : ℝ → E) t = (F i).val ⟨t, ht⟩ := by
        filter_upwards [hyiae, hY i] with t hty htyF
        intro ht
        exact hty.trans (htyF ht)
      exact (hloc i).unique hyiface (hz i)
    exact hglob.unique hYrest hwrest

end SpaceTimeOptimality.Optimality.Provider

