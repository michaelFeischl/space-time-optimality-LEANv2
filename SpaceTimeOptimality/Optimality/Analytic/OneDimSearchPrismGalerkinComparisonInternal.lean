module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchCellGalerkinComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal

/-! Best approximation by the actual Galerkin time slice and its
elementwise heat operator in the spatial price comparison. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) (i : Fin Q.time.slabCount)
  (c : {S : SpatialInterval // S∈(Q.spatial i).cells})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Z" => Lp ℝ 2 (volume.restrict c.val.oneDimClosedCell)

/-- The actual local trial polynomial has an FE-valued time derivative
at every real argument, including on its physical slab. -/
theorem oneDimRadauTrial_slabDerivative_mem_FE_internal (t : ℝ) :
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)∈oneDimConformingFESpace domain roots p (Q.spatial i) := by
  intro P
  let S := oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)
  have hP := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1
  have hc : ∀ m, P.coeff m∈S := by
    apply heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
    intro s hs
    change PolynomialModule.eval s P∈(oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i) : Set _)
    rw [oneDimConformingFESpaceSubmodule_coe]
    exact hP.2.1 s ⟨hs.1,hs.2.le⟩
  rw [← oneDimConformingFESpaceSubmodule_coe]
  change PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)∈S
  have hsum : HasDerivAt (fun s : ℝ => PolynomialModule.eval s P)
      (∑ m ∈ P.coeff.support, ((m : ℝ)*t^(m-1)) • P.coeff m) t := by
    have h : HasDerivAt (∑ m ∈ P.coeff.support, fun s : ℝ => s^m • P.coeff m)
        (∑ m ∈ P.coeff.support, ((m : ℝ)*t^(m-1)) • P.coeff m) t := by
      apply HasDerivAt.sum
      intro m _
      exact (hasDerivAt_pow m t).smul_const (P.coeff m)
    convert h using 1
    funext s
    change (∑ m ∈ P.coeff.support, s^m • P.coeff m)=_
    simp only [Finset.sum_apply]
  rw [(heatPolynomialModule_hasDerivAt_eval_internal P t).unique hsum]
  exact S.sum_mem fun m _ => S.smul_mem _ (hc m)

/-- At almost every time on an actual comparison prism, the forcing
projection defect is bounded by the genuine cell residual of the
trial, and the gradient projection defect can be tested against the
physical weak gradient of that same trial. -/
theorem oneDimSearchPrism_galerkinCompetitors_ae_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    let R := oneDimCellL2RestrictionInternal (Q.spatial i) c
    let r := oneDimRadauPrismResidualInternal domain roots T Q p k u i c f
    ∀ᵐ t ∂(volume.restrict (Q.time.slab i)),
      (∀ g : Z, ‖g-c.val.searchCellProjectorInternal p.val true g‖ ≤
        ‖g-oneDimFECellGradientCoordinateInternal domain roots (Q.spatial i) (u.val.val t) c‖) ∧
      ‖R (f t)-c.val.searchCellProjectorInternal p.val false (R (f t))‖ ≤ ‖r t‖ := by
  intro R r
  let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
  let b (t : ℝ) := PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)
  let v := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  have hv := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u v).mp rfl
  have hμ : volume.restrict (Q.time.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
    exact heatTimeSlabMeasure_le_global_internal T Q.time i
  filter_upwards [oneDimRadauPrismResidualInternal_ae domain roots T Q p k u i c f,
    hv.filter_mono (ae_mono hμ),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=Q.time.cut i.castSucc) (b:=Q.time.cut i.succ))] with t hr hv ht
  obtain ⟨w,hw,hres⟩ := hr ht
  have hwmem := oneDimFE_submodule_mem_internal domain roots p (Q.spatial i) w
  have hb : b t∈oneDimConformingFESpace domain roots p (Q.spatial i) :=
    oneDimRadauTrial_slabDerivative_mem_FE_internal Q p k u i t
  have ht' := oneDimSlab_mem_global_internal Q i ⟨t,ht⟩
  have hwv : w.val=u.val.val t := hw.trans (hv ht')
  have hcomp (g : Z) := oneDimSearchCell_galerkinCompetitors_internal p (Q.spatial i) c w.val (b t) hwmem hb g (R (f t))
  constructor
  · intro g
    exact (hcomp g).1.trans_eq (congrArg (fun y => ‖g-oneDimFECellGradientCoordinateInternal domain roots (Q.spatial i) y c‖) hwv)
  · exact (hcomp 0).2.trans_eq (congrArg norm hres.symm)

end SpaceTimeOptimality.Optimality
