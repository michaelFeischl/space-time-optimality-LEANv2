module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Regroup physical integrals over a finite subordinate time partition. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A forest-dependent density on each coarse time interval may be
integrated on the corresponding comparison slabs without changing its total. -/
theorem TimePartition.sum_integral_subordinate_internal {T : {t : ℝ // 0<t}}
    (C D : TimePartition T) (parent : Fin D.slabCount → Fin C.slabCount)
    (hparent : ∀ j,D.slab j⊆C.slab (parent j))
    (g : Fin C.slabCount → ℝ → ℝ)
    (hg : ∀ i,Integrable (g i) (volume.restrict (Ioo 0 T.val))) :
    (∑ i,∫ t in C.slab i,g i t) = ∑ j,∫ t in D.slab j,g (parent j) t := by
  classical
  let J (i) := Finset.univ.filter (fun j => parent j=i)
  have slabs (i : Fin C.slabCount) : (⋃ j : J i,D.slab j.val)=C.slab i := by
    ext t
    constructor
    · rintro ⟨_,⟨j,rfl⟩,ht⟩
      have he := (Finset.mem_filter.mp j.property).2
      exact he ▸ hparent j.val ht
    · intro ht
      have hu : t∈⋃ j,D.slab j := by
        rw [D.iUnion_slab_eq_Ioc,← C.iUnion_slab_eq_Ioc]
        exact mem_iUnion.mpr ⟨i,ht⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      have he : parent j=i := by
        by_contra hn
        exact (C.slabs_disjoint (parent j) i hn).le_bot ⟨hparent j hj,ht⟩
      exact mem_iUnion.mpr ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩,hj⟩
  have hμ (j) : volume.restrict (D.slab j)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T D j]
    exact heatTimeSlabMeasure_le_global_internal T D j
  let E (j) := ∫ t in D.slab j,g (parent j) t
  have hi (i) : (∫ t in C.slab i,g i t)=∑ j∈J i,E j := by
    rw [← slabs i,integral_iUnion_fintype (s:=fun j : J i => D.slab j.val)
      (fun _ => measurableSet_Ioc) (fun j l hne => D.slabs_disjoint _ _ (fun h => hne (Subtype.ext h)))
      (fun j => (hg i).mono_measure (hμ j.val)),← Finset.sum_coe_sort (J i) E]
    apply Finset.sum_congr rfl
    intro j _
    have he := (Finset.mem_filter.mp j.property).2
    unfold E
    rw [he]
  simp_rw [hi]
  exact Finset.sum_fiberwise Finset.univ parent E

end SpaceTimeOptimality.Optimality
