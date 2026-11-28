module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Fundamental theorem of calculus after gluing the genuine derivatives of
continuous piecewise Hilbert-valued trial polynomials across time cuts. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

private theorem cut_mem (Q : TimePartition T) (j : Fin (Q.slabCount+1)) : Q.cut j ∈ Icc 0 T.val := by
  constructor
  · rw [← Q.cut_zero]
    exact Q.cut_strictMono.monotone (Fin.zero_le _)
  · rw [← Q.cut_last]
    exact Q.cut_strictMono.monotone (Fin.le_last _)

private theorem slab_to_global (Q : TimePartition T) (i : Fin Q.slabCount) :
    volume.restrict (Q.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q i]
  exact heatTimeSlabMeasure_le_global_internal T Q i

private theorem global_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : TimePartition T) (g : ℝ → E) (d : Lp E 2 (volume.restrict (Ioo 0 T.val)))
    (h : ∀ i : Fin Q.slabCount, ∀ y ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ),
      g y-g (Q.cut i.castSucc)=∫ x in Q.cut i.castSucc..y, d x) :
    ∀ s ∈ Icc 0 T.val, ∀ t ∈ Icc 0 T.val, g t-g s=∫ x in s..t,d x := by
  have hD : IntegrableOn (fun x => d x) (Ioo 0 T.val) := (Lp.memLp d).integrable (by norm_num)
  have hI (s t : ℝ) (hs : s∈Icc 0 T.val) (ht : t∈Icc 0 T.val) : IntervalIntegrable (fun x => d x) volume s t := by
    have pos (s t : ℝ) (hs : s∈Icc 0 T.val) (ht : t∈Icc 0 T.val) (hst : s ≤ t) :
        IntervalIntegrable (fun x => d x) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr (hD.mono_set (Ioo_subset_Ioo hs.1 ht.2))
    rcases le_total s t with hst | hts
    · exact pos s t hs ht hst
    · exact (pos t s ht hs hts).symm
  have hzero : (0:ℝ)∈Icc 0 T.val := ⟨le_rfl,T.property.le⟩
  have hcut (j : Fin (Q.slabCount+1)) : g (Q.cut j)-g 0=∫ x in 0..Q.cut j,d x := by
    induction j using Fin.induction with
    | zero => rw [show Q.cut 0=0 from Q.cut_zero,sub_self,intervalIntegral.integral_same]
    | succ i hi =>
      have hs := h i (Q.cut i.succ) ⟨(Q.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ _ hzero (cut_mem Q i.castSucc))
        (hI _ _ (cut_mem Q i.castSucc) (cut_mem Q i.succ)),← hi,← hs]
      abel
  have fromZero (y : ℝ) (hy : y∈Icc 0 T.val) : g y-g 0=∫ x in 0..y,d x := by
    rcases eq_or_lt_of_le hy.1 with he | hp
    · rw [← he,sub_self,intervalIntegral.integral_same]
    obtain ⟨i,hi⟩ : ∃ i, y∈Q.slab i := mem_iUnion.mp (Q.iUnion_slab_eq_Ioc.symm ▸ (show y∈Ioc 0 T.val from ⟨hp,hy.2⟩))
    have hpart := h i y ⟨hi.1.le,hi.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ _ hzero (cut_mem Q i.castSucc))
      (hI _ _ (cut_mem Q i.castSucc) hy),← hcut,← hpart]
    abel
  intro s hs t ht
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hI _ _ hzero hs) (hI _ _ hs ht)
  rw [← fromZero s hs,← fromZero t ht] at hsum
  rw [eq_sub_of_add_eq' hsum]
  abel

/-- The derivative of a continuous piecewise polynomial, after applying any
bounded linear map, is a single global L² class. It realizes the local slab
derivatives a.e. and the exact Bochner FTC on every pair of endpoints. -/
theorem TimePartition.mapped_piecewisePolynomial_FTC_internal
    {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : TimePartition T) (A : Z →L[ℝ] E) (P : Fin Q.slabCount → PolynomialModule ℝ Z)
    (v : ℝ → Z) (hv : ∀ i, ∀ x ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ), v x=PolynomialModule.eval x (P i)) :
    ∃ d : Lp E 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, ∀ᵐ x ∂volume.restrict (Q.slab i), d x=A (PolynomialModule.eval x (heatPolynomialModuleDerivativeInternal (P i)))) ∧
      (∀ s ∈ Icc 0 T.val, ∀ t ∈ Icc 0 T.val, A (v t)-A (v s)=∫ x in s..t,d x) := by
  let F := fun i => heatPolynomialModuleDerivativeInternal (P i)
  let L := fun i => heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.cut_strictMono i.castSucc_lt_succ) (F i)
  let w (i : Fin Q.slabCount) : Lp E 2 (volume.restrict (Q.slab i)) := A.compLp (L i)
  obtain ⟨d,hd⟩ := heatTimeLp_actualSlab_restrictions_surjective_internal T Q w
  have hrep (i : Fin Q.slabCount) : ∀ᵐ x ∂volume.restrict (Q.slab i), d x=A (PolynomialModule.eval x (F i)) := by
    have hg := ((Lp.memLp d).mono_measure (slab_to_global Q i)).coeFn_toLp
    change (fun t => ((Lp.memLp d).mono_measure (slab_to_global Q i)).toLp d t) =ᵐ[volume.restrict (Q.slab i)] d at hg
    rw [hd i] at hg
    have he : ⇑(w i) =ᵐ[volume.restrict (Q.slab i)] fun t => A ((L i) t) := A.coeFn_compLp _
    have hp : ⇑(L i) =ᵐ[volume.restrict (Q.slab i)] fun t => PolynomialModule.eval t (F i) := MemLp.coeFn_toLp _
    filter_upwards [hg,he,hp] with x hx ht hu
    rw [← hx,ht,hu]
  refine ⟨d,hrep,global_ftc Q (fun t => A (v t)) d ?_⟩
  intro i y hy
  let a := Q.cut i.castSucc
  have ha : a ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ) := ⟨le_rfl,(Q.cut_strictMono i.castSucc_lt_succ).le⟩
  rw [hv i y hy,hv i a ha]
  have hf (x : ℝ) : HasDerivAt (fun t => A (PolynomialModule.eval t (P i))) (A (PolynomialModule.eval x (F i))) x :=
    A.hasFDerivAt.comp_hasDerivAt x (heatPolynomialModule_hasDerivAt_eval_internal _ x)
  have hcont : Continuous (fun x => A (PolynomialModule.eval x (F i))) :=
    A.continuous.comp (heatTemporalPolynomial_eval_continuous_internal _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := y) (fun x _ => hf x) (hcont.intervalIntegrable ..)
  change A (PolynomialModule.eval y (P i)) - A (PolynomialModule.eval a (P i)) = ∫ x in a..y,d x
  rw [← h,intervalIntegral.integral_of_le hy.1,intervalIntegral.integral_of_le hy.1]
  have he : ⇑d =ᵐ[volume.restrict (Ioc a y)] (fun x => A (PolynomialModule.eval x (F i))) :=
    (hrep i).filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl hy.2)))
  exact integral_congr_ae he.symm

/-- The global squared Bochner norm equals the sum of physical squared
energies on the actual partition, for any a.e.-equal local representatives. -/
theorem TimePartition.sum_slab_energy_of_ae_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : TimePartition T) (f : Lp E 2 (volume.restrict (Ioo 0 T.val))) (g : Fin Q.slabCount → ℝ → E)
    (hrep : ∀ i, ⇑f =ᵐ[volume.restrict (Q.slab i)] g i) :
    (∑ i, ∫ x in Q.cut i.castSucc..Q.cut i.succ, ‖g i x‖^2) = ‖f‖^2 := by
  have he (i : Fin Q.slabCount) : (∫ x in Q.cut i.castSucc..Q.cut i.succ, ‖g i x‖^2) = ∫ x in Q.slab i, ‖f x‖^2 := by
    rw [intervalIntegral.integral_of_le (Q.cut_strictMono i.castSucc_lt_succ).le]
    exact integral_congr_ae ((hrep i).symm.mono (fun x hx => congrArg (fun z : E => ‖z‖^2) hx))
  have hi (i : Fin Q.slabCount) : IntegrableOn (fun x => ‖f x‖^2) (Q.slab i) :=
    ((Lp.memLp f).mono_measure (slab_to_global Q i)).integrable_norm_pow (by decide)
  simp_rw [he]
  rw [← integral_iUnion_fintype (s := Q.slab) (fun _ => measurableSet_Ioc) Q.slabs_disjoint hi,
    Q.iUnion_slab_eq_Ioc,integral_Ioc_eq_integral_Ioo,← real_inner_self_eq_norm_sq f,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end SpaceTimeOptimality.Optimality
