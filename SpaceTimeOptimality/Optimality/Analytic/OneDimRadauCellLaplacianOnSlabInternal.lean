module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal

/-! One-dimensional elementwise Laplacian of an actual Radau trial on a space-time prism. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- On the closed slab the degree-at-most-k time polynomial of cell Laplacians
is determined by the actual continuous trial and its physical FE slices. -/
theorem oneDimRadauCellLaplacian_slabPolynomial_existsUnique_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃! L : PolynomialModule ℝ (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)),
      (∀ m : ℕ, k.val < m → L.coeff m = 0) ∧
      ∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
        ∃ w : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i),
          w.val = oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u ⟨t, ht⟩ ∧
          PolynomialModule.eval t L = oneDimFECellLaplacianLpInternal domain rootCount p
            (Q.spatial i) w.val (oneDimFE_submodule_mem_internal domain rootCount p _ w) T := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
  let S := oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)
  obtain ⟨P, ⟨hdeg, hFE, hrep⟩, _⟩ :=
    oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i
  have hcoeff : ∀ m, P.coeff m ∈ S := by
    apply heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
    intro t ht
    change PolynomialModule.eval t P ∈ (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) : Set _)
    rw [oneDimConformingFESpaceSubmodule_coe]
    exact hFE t ⟨ht.1, ht.2.le⟩
  let W : PolynomialModule ℝ S := .ofCoeff ℝ {
    support := P.coeff.support
    toFun := fun m => ⟨P.coeff m, hcoeff m⟩
    mem_support_toFun := by
      intro m
      rw [Finsupp.mem_support_iff]
      constructor
      · intro hn he
        exact hn (congrArg (fun w : S => w.val) he)
      · intro hn he
        exact hn (Subtype.ext he)
  }
  have hW : PolynomialModule.map ℝ S.subtype W = P := by
    apply PolynomialModule.coeff_injective
    ext m
    rfl
  have hWval (t : ℝ) : (PolynomialModule.eval t W).val = PolynomialModule.eval t P := by
    rw [← hW]
    exact (PolynomialModule.eval_map ℝ S.subtype W t).symm
  let D := oneDimFECellLaplacianContinuousLinearInternal domain rootCount p (Q.spatial i) T
  let L := PolynomialModule.map ℝ D.toLinearMap W
  have hval (t : ℝ) : PolynomialModule.eval t L = D (PolynomialModule.eval t W) :=
    PolynomialModule.eval_map ℝ D.toLinearMap W t
  have hpoint (t : ℝ) (hc : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ))
      (ht : t ∈ Icc (0 : ℝ) tEnd.val) :
      (PolynomialModule.eval t W).val =
        oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u ⟨t, ht⟩ :=
    (hWval t).trans (hrep t hc ht).symm
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    have hz : W.coeff m = 0 := Subtype.ext (hdeg m hm)
    change D (W.coeff m) = 0
    rw [hz, map_zero]
  · intro t hc ht
    exact ⟨PolynomialModule.eval t W, hpoint t hc ht, (hval t).trans
      (oneDimFECellLaplacianContinuousLinearInternal_apply domain rootCount p _ T _)⟩
  · intro L' hL'
    apply heatPolynomialModule_eq_of_eqOn_Ioo_internal L' L (Q.time.cut i.castSucc)
      (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
    intro t ht
    have hg := oneDimSlab_mem_global_internal Q i ⟨t,ht.1,ht.2.le⟩
    have hc : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨w, hw, he⟩ := hL'.2 t hc hg
    have hw' : w = PolynomialModule.eval t W := Subtype.ext (hw.trans (hpoint t hc hg).symm)
    subst w
    exact he.trans ((oneDimFECellLaplacianContinuousLinearInternal_apply
      domain rootCount p _ T _).symm.trans (hval t).symm)

/-- The actual prism Laplacian in L² of its half-open time slab with values
in L² of its physical spatial leaf. -/
noncomputable def oneDimRadauCellLaplacianOnSlabInternal :
    Lp (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2
      (volume.restrict (Q.time.slab i)) :=
  heatPolynomialModule_evalLp_Ioc_internal (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ)
    (oneDimRadauCellLaplacian_slabPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i T).choose

theorem oneDimRadauCellLaplacianOnSlabInternal_ae :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∀ᵐ t ∂(volume.restrict (Q.time.slab i)), ∀ ht : t ∈ Q.time.slab i,
      ∃ w : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i),
        w.val = oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
          ⟨t, oneDimSlab_mem_global_internal Q i ⟨t, ht⟩⟩ ∧
        oneDimRadauCellLaplacianOnSlabInternal domain rootCount tEnd Q p k u i T t =
          oneDimFECellLaplacianLpInternal domain rootCount p (Q.spatial i) w.val
            (oneDimFE_submodule_mem_internal domain rootCount p _ w) T := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
  let h := oneDimRadauCellLaplacian_slabPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i T
  have hLp := (heatPolynomialModule_eval_memLp_Ioc_internal h.choose
    (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  filter_upwards [hLp] with t hval
  intro ht
  obtain ⟨w, hw, hL⟩ := h.choose_spec.1.2 t ⟨ht.1.le, ht.2⟩
    (oneDimSlab_mem_global_internal Q i ⟨t, ht⟩)
  exact ⟨w, hw, hval.trans hL⟩

theorem oneDimRadauCellLaplacianOnSlabInternal_eq_zero_of_degree_one (hp : p.val = 1) :
    oneDimRadauCellLaplacianOnSlabInternal domain rootCount tEnd Q p k u i T = 0 := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
  apply Lp.ext
  filter_upwards [oneDimRadauCellLaplacianOnSlabInternal_ae domain rootCount tEnd Q p k u i T,
    ae_restrict_mem (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ)),
    Lp.coeFn_zero (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2
      (volume.restrict (Q.time.slab i))] with t hw ht hzero
  obtain ⟨w, _, he⟩ := hw ht
  exact he.trans ((oneDimFECellLaplacianLpInternal_eq_zero_of_degree_one
    domain rootCount p _ w.val _ T hp).trans hzero.symm)

end SpaceTimeOptimality.Optimality
