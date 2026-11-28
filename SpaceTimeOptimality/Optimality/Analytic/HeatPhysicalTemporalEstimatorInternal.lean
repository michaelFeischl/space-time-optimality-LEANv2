module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearApply
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingRefinementInternal

/-! The temporal indicator of the actual selected heat polynomial in any
spatial dimension, using the dual derivative of the given physical load. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0<t}} (I₀ I : TimePartition T) (j : ℕ)
local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω
local notation "Z" => SpatialVectorL2 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The slab defect is evaluated on the physical spatial gradient of the
selected time polynomial, in the half-open slab's true Bochner L² space. -/
noncomputable def heatPhysicalGradientDefectInternal (s : Fin I.slabCount) (P : PolynomialModule ℝ V) :
    Lp Z 2 (volume.restrict (I.slab s)) :=
  I.radauPolynomialDefectLpInternal s j (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) P)

theorem heatPhysicalGradientDefect_ae_internal (s : Fin I.slabCount) (P : PolynomialModule ℝ V)
    (hp : ∀ m, j+2<m → P.coeff m=0) :
    let G := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) P
    ∀ᵐ t ∂volume.restrict (I.slab s), ∀ ht : t∈I.slab s,
      heatPhysicalGradientDefectInternal n Ω I j s P t =
        SpatialH10.gradient n Ω (PolynomialModule.eval t P) -
          (I.rightRadauInterpolation s j Z (I.radauDefectInputInternal s G)).val ⟨t,ht⟩ := by
  intro G
  have hG m (hm : j+2<m) : G.coeff m=0 := by
    change (spatialH10GradientLinear n Ω) (P.coeff m)=0
    rw [hp m hm,map_zero]
  filter_upwards [I.radauPolynomialDefectLpInternal_ae s j G hG] with t he
  intro ht
  have hgrad : PolynomialModule.eval t G=SpatialH10.gradient n Ω (PolynomialModule.eval t P) :=
    (PolynomialModule.eval_map ℝ (spatialH10GradientLinear n Ω) P t).trans (spatialH10GradientLinear_apply n Ω _)
  exact (he ht).trans (congrArg (fun y : Z => y-_) hgrad)

/-- Source characterization of one squared temporal indicator. The
degree parameter is j=k−2 in both the physical Radau nodes and the data
projection. The load may have different derivatives on different initial slabs. -/
def IsHeatPhysicalTemporalIndicatorSqInternal (s : Fin I.slabCount) (P : PolynomialModule ℝ V)
    (f : Lp H 2 μT) (η : NNReal) : Prop :=
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  ∃ g, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal n Ω (f t))
    (I.cut s.castSucc) (I.cut s.succ) g ∧ η.val =
    ‖heatPhysicalGradientDefectInternal n Ω I j s P‖^2+
      heatSlabDataOscillationInternal j _ _ (I.cut_strictMono s.castSucc_lt_succ) g

/-- Any physical solution and initial-slab H¹ load determine exactly one
family of temporal indicators on a generated, possibly nonuniform partition. -/
theorem heatPhysicalProjectedTime_temporalIndicators_existsUnique_internal
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,by omega⟩ I)
    (A B : Fin I.slabCount → Submodule ℝ V) (x : V) (f : Lp H 2 μT) (hf : HeatModelLoadHasInitialH1 n Ω T I₀ f)
    (P : Fin I.slabCount → PolynomialModule ℝ V) (hP : HeatPhysicalProjectedTimeEquationInternal n Ω I j A B x f P) :
    ∃! η : Fin I.slabCount → NNReal,
      (∀ i, IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j i (P i) f (η i)) ∧
      ∀ i, let G := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (P i)
        ∀ᵐ t ∂volume.restrict (I.slab i), ∀ ht : t∈I.slab i,
          heatPhysicalGradientDefectInternal n Ω I j i (P i) t =
            SpatialH10.gradient n Ω (PolynomialModule.eval t (P i)) -
              (I.rightRadauInterpolation i j Z (I.radauDefectInputInternal i G)).val ⟨t,ht⟩ := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  obtain ⟨w,_,hw⟩ := hP
  obtain ⟨C,hC⟩ := TimePartition.exists_timeForestCatalog_of_refinement hI
  have localUnique (i : Fin I.slabCount) : ∃! η : NNReal, IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j i (P i) f η := by
    obtain ⟨t,ht,_⟩ := hC.tiling_slab_unique_initial_parent I
      (fun l => hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)) i
    have hlt := I.cut_strictMono i.castSucc_lt_succ
    obtain ⟨hb,ha⟩ := (Ioc_subset_Ioc_iff hlt).mp ht
    obtain ⟨g,hg,hu⟩ := hf.existsUnique_derivative_on_subinterval n Ω T I₀ f t ha hlt hb
    let a := ‖heatPhysicalGradientDefectInternal n Ω I j i (P i)‖^2
    let d := heatSlabDataOscillationInternal j _ _ hlt g
    refine ⟨⟨a+d,add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)⟩,⟨g,hg,rfl⟩,?_⟩
    rintro η ⟨g',hg',he⟩
    obtain rfl : g'=g := hu g' hg'
    exact Subtype.ext he
  refine ⟨fun i => (localUnique i).choose,⟨fun i => (localUnique i).choose_spec.1,
    fun i => heatPhysicalGradientDefect_ae_internal n Ω I j i (P i) (hw i).1.1⟩,?_⟩
  exact fun y hy => funext fun i => (localUnique i).choose_spec.2 _ (hy.1 i)

end SpaceTimeOptimality.Optimality
