module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauGlobalStageInterpolationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialZeroOfSlabInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal

/-! Global unisolvence of the right-Radau stage values on the continuous
homogeneous trial, with reduced test slots at every outgoing time cut. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

/-- Equality of all Radau stages and the initial H trace uniquely determines
the trial even as time slabs and endpoint spatial spaces change. -/
theorem oneDimRadauTrial_eq_of_global_stages_internal
    (u v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (hzero : oneDimRadauTrialInitialHTrace domain roots T Q p k u = oneDimRadauTrialInitialHTrace domain roots T Q p k v)
    (hnodes : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k
      ∀ i l, let t := Q.time.rightRadauNode i (k.val-2) l
        ∀ ht : t∈Icc 0 T.val, f u ⟨t,ht⟩=f v ⟨t,ht⟩) : u=v := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  apply oneDimRadauTrial_eq_of_slab_eq_internal domain roots T Q p k u v hzero
  intro f g i hin t ht hg
  let r := Q.time.rightRadauNode i (k.val-2)
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  let P (w) := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k w i).choose
  have hP (w) := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k w i).choose_spec.1
  have hab : a≤b := (Q.time.cut_strictMono i.castSucc_lt_succ).le
  have ha : 0≤a := by change 0≤Q.time.cut i.castSucc; rw [← Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
  have hb : b≤T.val := by change Q.time.cut i.succ≤T.val; rw [← Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  have hall {t : ℝ} (ht : t∈Icc a b) : t∈Icc 0 T.val := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hnot : a∉range r := by rintro ⟨l,he⟩; exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i _ l).1) he
  have hpoly : P u=P v := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal (Fin.cons a r)
      (Fin.cons_injective_of_injective hnot (Q.time.rightRadauNode_injective i _))
    · intro m hm; exact (hP u).1 m (by omega)
    · intro m hm; exact (hP v).1 m (by omega)
    · intro l
      cases l using Fin.cases with
      | zero =>
        have h0 : a∈Icc a b := ⟨le_rfl,hab⟩
        exact ((hP u).2.2 a h0 (hall h0)).symm.trans ((hin (hall h0)).trans ((hP v).2.2 a h0 (hall h0)))
      | succ l =>
        have hI := Q.time.rightRadauNode_mem_slab i (k.val-2) l
        have h0 : r l∈Icc a b := ⟨hI.1.le,hI.2⟩
        exact ((hP u).2.2 _ h0 (hall h0)).symm.trans ((hnodes i l (hall h0)).trans ((hP v).2.2 _ h0 (hall h0)))
  exact ((hP u).2.2 t ht hg).trans ((congrArg (PolynomialModule.eval t) hpoly).trans ((hP v).2.2 t ht hg).symm)

/-- Every complete genuine stage vector occurs exactly once with zero
initial H trace. This gives the actual finite-dimensional coordinates of
the source homogeneous trial. -/
theorem oneDimRadauTrial_existsUnique_of_global_stages_internal
    (s : ∀ i l, oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃! v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k,
      oneDimRadauTrialInitialHTrace domain roots T Q p k v=0 ∧
      ∀ i l, let t := Q.time.rightRadauNode i (k.val-2) l
        ∀ ht : t∈Icc 0 T.val, oneDimRadauTrialContinuousRepresentative domain roots T Q p k v ⟨t,ht⟩ = (s i l).val := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨v,hz,hv⟩ := oneDimRadauTrial_exists_of_global_stages_internal Q p k s
  refine ⟨v,⟨hz,hv⟩,?_⟩
  rintro w ⟨hwz,hw⟩
  exact oneDimRadauTrial_eq_of_global_stages_internal Q p k w v (hwz.trans hz.symm)
    (fun i l ht => (hw i l ht).trans (hv i l ht).symm)

end SpaceTimeOptimality.Optimality
