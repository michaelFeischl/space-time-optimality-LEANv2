module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialToTestRHSForwardInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauGlobalStageUniquenessInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabRestrictionInjectiveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocInternal

/-! A discontinuous test has a uniquely determined polynomial on each slab.
Its Radau stage values characterize when it is the interpolant of a trial. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "V" => SpatialH10 (Subtype.mk 1 Nat.zero_lt_one) domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

noncomputable def oneDimTrialRadauImageInternal (u : Trial) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Lp V 2 (volume.restrict (Ioo 0 T.val)) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  exact (Q.time.rightRadauPiecewiseInterpolation (k.val-2) V (fun i => Q.time.continuousSlabRestrict i V f)).val

/-- The image computed with the unique continuous representative satisfies
the active and outgoing constraints defining the genuine discontinuous test. -/
theorem oneDimTrialRadauImage_mem_test_internal (u : Trial) :
    ∃ d : TestR, d.val=oneDimTrialRadauImageInternal Q p k u := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let H := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal domain roots T Q p k u
  obtain ⟨d,hd⟩ := oneDimRadauTrial_piecewiseInterpolation_mem_testRHS_internal domain roots T Q p k u
  refine ⟨d,hd.trans ?_⟩
  have eq := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u H.choose).mpr H.choose_spec.1.1
  change (Q.time.rightRadauPiecewiseInterpolation _ V (fun i => Q.time.continuousSlabRestrict i V H.choose)).val = _
  rw [eq]
  rfl

/-- The stage vector associated to a discontinuous test uses its canonical
polynomial trace, including at the right endpoint of each half-open slab. -/
noncomputable def oneDimRadauTestStagesInternal (d : TestR)
    (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
    oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  refine ⟨PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (d.property i).choose,?_⟩
  by_cases h : l=Fin.last (k.val-2+1)
  · subst l
    simp only [oneDimRadauLocalStageSpaceInternal, ↓reduceIte,Q.time.rightRadauNode_last]
    exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr (d.property i).choose_spec.2.2.2
  · simp only [oneDimRadauLocalStageSpaceInternal,h, ↓reduceIte]
    exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr
      ((d.property i).choose_spec.2.1 _ (Q.time.rightRadauNode_mem_slab i _ l))

/-- Equality in global Bochner L² is equivalent to the full set of stage
equalities between the trial's continuous representative and the test. -/
theorem oneDimTrialRadauImage_eq_iff_stages_internal (u : Trial) (d : TestR) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimTrialRadauImageInternal Q p k u=d.val ↔
      ∀ i l, let t := Q.time.rightRadauNode i (k.val-2) l
        ∀ ht : t∈Icc 0 T.val, oneDimRadauTrialContinuousRepresentative domain roots T Q p k u ⟨t,ht⟩ =
          (oneDimRadauTestStagesInternal Q p k d i l).val := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let j := k.val-2
  let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  let fam := fun i => Q.time.continuousSlabRestrict i V f
  let g := Q.time.rightRadauPiecewiseInterpolation j V fam
  let R := fun i => Q.time.rightRadauInterpolation i j V (fam i)
  let P := fun i => (R i).property.choose
  let D (i : Fin Q.time.slabCount) := (d.property i).choose
  let restrict (i : Fin Q.time.slabCount) (z : Lp V 2 (volume.restrict (Ioo 0 T.val))) :=
    ((Lp.memLp z).mono_measure (show volume.restrict (Q.time.slab i) ≤ volume.restrict (Ioo 0 T.val) by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
      exact heatTimeSlabMeasure_le_global_internal T Q.time i)).toLp z
  have hR (i l) (ht : Q.time.rightRadauNode i j l ∈ Icc 0 T.val) :
      PolynomialModule.eval (Q.time.rightRadauNode i j l) (P i).val = f ⟨_,ht⟩ :=
    ((R i).property.choose_spec ⟨_,Q.time.rightRadauNode_mem_slab i j l⟩).symm.trans
      ((Q.time.rightRadauInterpolation_iff i j V (fam i) (R i)).mp rfl l)
  have hrestr (i) : restrict i g.val=heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (P i).val := by
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    filter_upwards [(Q.time.rightRadauPiecewiseInterpolation_iff j V fam g).mp rfl i,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Q.time.slab i))] with s hs hI
    exact (hs hI).trans ((R i).property.choose_spec ⟨s,hI⟩)
  have htest (i) : restrict i d.val=heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (D i) :=
    (d.property i).choose_spec.2.2.1
  constructor
  · intro he i l
    dsimp only
    intro ht
    have eq := heatPolynomialModule_evalLp_Ioc_injective_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
      ((hrestr i).symm.trans ((congrArg (restrict i) he).trans (htest i)))
    exact (hR i l ht).symm.trans (congrArg (PolynomialModule.eval _) eq)
  · intro hs
    apply heatTimeLp_actualSlab_restrictions_injective_internal T Q.time
    intro i
    have eq : (P i).val=D i := by
      apply heatPolynomialModule_eq_of_fin_nodes_internal (Q.time.rightRadauNode i j) (Q.time.rightRadauNode_injective i j)
      · intro m hm; exact (P i).property m (by omega)
      · intro m hm; exact (d.property i).choose_spec.1 m (by dsimp [j] at hm; omega)
      · intro l
        have ht := oneDimSlab_mem_global_internal Q i ⟨_,Q.time.rightRadauNode_mem_slab i j l⟩
        exact (hR i l ht).trans (hs i l ht)
    exact (hrestr i).trans ((congrArg (heatPolynomialModule_evalLp_Ioc_internal _ _ _) eq).trans (htest i).symm)

end SpaceTimeOptimality.Optimality
