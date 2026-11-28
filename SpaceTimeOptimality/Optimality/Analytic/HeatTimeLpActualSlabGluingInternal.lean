module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabRestrictionInjectiveInternal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Finite gluing of actual-slab Bochner `L²` classes into one global class. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Every family of actual half-open-slab `L²` classes is the restriction
of a global `L²(0,T)` class, with no endpoint compatibility premise. -/
theorem heatTimeLp_actualSlab_restrictions_surjective_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (w : (i : Fin P.slabCount) → Lp E 2 (volume.restrict (P.slab i))) :
    ∃ v : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)),
      ∀ i : Fin P.slabCount,
        let hle : volume.restrict (P.slab i) ≤
            volume.restrict (Ioo 0 tEnd.val) := by
          rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
          exact heatTimeSlabMeasure_le_global_internal tEnd P i
        ((Lp.memLp v).mono_measure hle).toLp v = w i := by
  classical
  let F : ℝ → E := fun t =>
    ∑ i : Fin P.slabCount, (P.slab i).indicator (w i : ℝ → E) t
  have hterm (i : Fin P.slabCount) :
      MemLp ((P.slab i).indicator (w i : ℝ → E)) 2
        (volume.restrict (Ioo 0 tEnd.val)) := by
    have hi : MemLp ((P.slab i).indicator (w i : ℝ → E)) 2 volume :=
      (memLp_indicator_iff_restrict
        (by simp [TimePartition.slab])).mpr
        (Lp.memLp (w i))
    exact hi.mono_measure Measure.restrict_le_self
  have hF : MemLp F 2 (volume.restrict (Ioo 0 tEnd.val)) := by
    exact memLp_finsetSum Finset.univ (fun i _ => hterm i)
  let v : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)) := hF.toLp F
  refine ⟨v, ?_⟩
  intro i
  let hle : volume.restrict (P.slab i) ≤
      volume.restrict (Ioo 0 tEnd.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
    exact heatTimeSlabMeasure_le_global_internal tEnd P i
  have hpoint : ∀ t ∈ P.slab i, F t = (w i : ℝ → E) t := by
    intro t ht
    have hsum : F t = (P.slab i).indicator (w i : ℝ → E) t := by
      dsimp [F]
      apply Finset.sum_eq_single i
      · intro j hj hji
        have hnot : t ∉ P.slab j := by
          intro htj
          exact Set.disjoint_left.mp (P.slabs_disjoint i j hji.symm) ht htj
        exact Set.indicator_of_notMem hnot _
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum, Set.indicator_of_mem ht]
  have hFwi : F =ᵐ[volume.restrict (P.slab i)] (w i : ℝ → E) := by
    filter_upwards [ae_restrict_mem (by simp [TimePartition.slab])] with t ht
    exact hpoint t ht
  have hvF : (v : ℝ → E) =ᵐ[volume.restrict (Ioo 0 tEnd.val)] F :=
    MemLp.coeFn_toLp hF
  have hvwi : (v : ℝ → E) =ᵐ[volume.restrict (P.slab i)] (w i : ℝ → E) :=
    Filter.EventuallyEq.trans (ae_mono hle hvF) hFwi
  exact (MemLp.toLp_eq_toLp_iff
    ((Lp.memLp v).mono_measure hle) (Lp.memLp (w i))).mpr hvwi |>.trans
      (Lp.toLp_coeFn (w i) (Lp.memLp (w i)))

/-- The global `L²(0,T)` class with prescribed actual-slab restrictions
exists uniquely, even when the supplied slab classes have unrelated endpoint
representatives. -/
theorem heatTimeLp_actualSlab_restrictions_existsUnique_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (w : (i : Fin P.slabCount) → Lp E 2 (volume.restrict (P.slab i))) :
    ∃! v : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)),
      ∀ i : Fin P.slabCount,
        let hle : volume.restrict (P.slab i) ≤
            volume.restrict (Ioo 0 tEnd.val) := by
          rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
          exact heatTimeSlabMeasure_le_global_internal tEnd P i
        ((Lp.memLp v).mono_measure hle).toLp v = w i := by
  obtain ⟨v, hv⟩ := heatTimeLp_actualSlab_restrictions_surjective_internal tEnd P w
  refine ⟨v, hv, ?_⟩
  intro u hu
  apply heatTimeLp_actualSlab_restrictions_injective_internal tEnd P u v
  intro i
  exact (hu i).trans (hv i).symm

end SpaceTimeOptimality.Optimality
