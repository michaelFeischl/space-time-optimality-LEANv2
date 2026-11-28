module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolutionCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal

/-! The two summands of the model's squared temporal indicator, on the
selected discrete solution and an actual slab of a comparison mesh. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A Bochner gradient-defect class agrees almost everywhere with the
gradient trace minus its selected physical Radau interpolant. -/
@[expose] def OneDimTrialSlabGradientDefectInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount)
    (d : Lp (SpatialVectorL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Q.time.slab i))) : Prop := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let G := oneDimGradientCLM_internal domain
  let g : ContinuousMap (Q.time.slab i) (SpatialVectorL2 ⟨1, by decide⟩ domain.openDomain) :=
    ⟨fun t => G (f ⟨t.val,oneDimSlab_mem_global_internal Q i t⟩),
      G.continuous.comp (f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩
  exact ∀ᵐ t ∂(volume.restrict (Q.time.slab i)), ∀ ht : t ∈ Q.time.slab i,
    d t = g ⟨t, ht⟩ - (Q.time.rightRadauInterpolation i (k.val - 2) _ g).val ⟨t,ht⟩

theorem oneDimTrialSlabGradientDefect_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    ∃! d, OneDimTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u i d := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let v : ContinuousMap (Q.time.slab i) (SpatialH10 ⟨1, by decide⟩ domain.openDomain) :=
    ⟨fun t => f ⟨t.val,oneDimSlab_mem_global_internal Q i t⟩,
      f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  obtain ⟨v',hv,d,⟨hd,_⟩,_⟩ := oneDimRadauSlab_gradientDefect_existsUnique_internal domain rootCount tEnd Q p k u i
  have heq : v' = v := by ext t; exact hv t
  subst v'
  refine ⟨d,hd,?_⟩
  intro y hy
  unfold OneDimTrialSlabGradientDefectInternal at hy
  apply Lp.ext
  filter_upwards [hy,hd, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := Q.time.cut i.castSucc)
    (b := Q.time.cut i.succ))] with t h₁ h₂ ht
  exact (h₁ ht).trans (h₂ ht).symm

/-- On every generated admissible comparison mesh, the literal temporal
indicator of the selected solution is a unique nonnegative squared value. -/
theorem oneDimRadauTemporalIndicatorSq_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) :=
      spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
      unfold SpatialH10Dual
      infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1, by decide⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀
    (∀ j : Fin Q₀.time.slabCount, ∃ g,
      HasSlabLoadDerivativeInternal v (Q₀.time.cut j.castSucc) (Q₀.time.cut j.succ) g) →
    ∀ i : Fin Q.val.time.slabCount, ∃! x : NNReal, ∃ d g,
      OneDimTrialSlabGradientDefectInternal domain rootCount tEnd Q.val p k u i d ∧
      HasSlabLoadDerivativeInternal v (Q.val.time.cut i.castSucc) (Q.val.time.cut i.succ) g ∧
      x.val = ‖d‖^2 + heatSlabDataOscillationInternal (k.val - 2) _ _
        (Q.val.time.cut_strictMono i.castSucc_lt_succ) g := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) :=
    spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
    unfold SpatialH10Dual
    infer_instance
  intro v u hreg i
  obtain ⟨d,hd,hdu⟩ := oneDimTrialSlabGradientDefect_existsUnique_internal domain rootCount tEnd Q.val p k u i
  obtain ⟨g,hg,hgu⟩ := oneDimLoadDerivative_existsUnique_on_reachable_slab
    domain rootCount tEnd k Q₀ Q.val Q.property.1 load hreg i
  let a := Q.val.time.cut i.castSucc
  let b := Q.val.time.cut i.succ
  have hab : a < b := Q.val.time.cut_strictMono i.castSucc_lt_succ
  let z : NNReal := ⟨‖d‖^2 + heatSlabDataOscillationInternal (k.val-2) a b hab g,
    add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg _ _ _ _ _)⟩
  refine ⟨z,⟨d,g,hd,hg,rfl⟩,?_⟩
  rintro y ⟨e,h,he,hh,hy⟩
  apply Subtype.ext
  rw [hy, hdu e he, hgu h hh]

end SpaceTimeOptimality.Optimality
