module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCorePolynomialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimTemporalIndicatorPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal

/-! Exact selected Radau defect of a physical trial gradient and its
response to a polynomial change on one temporal slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "H" => SpatialVectorL2 n₁ D.openDomain

private theorem defect_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (q : PolynomialModule ℝ E) (hq : ∀ n,j+2<n → q.coeff n=0) :
    ∀ᵐ t ∂volume.restrict (I.slab i),I.radauPolynomialDefectLpInternal i j q t=
      (heatRadauNodalPolynomialInternal (I.rightRadauNode i j)).eval t • q.coeff (j+2) := by
  filter_upwards [I.radauPolynomialDefectLpInternal_ae i j q hq,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=I.cut i.castSucc) (b:=I.cut i.succ))] with t ht hm
  exact (ht hm).trans (I.radauDefect_pointwise_internal i j q hq ⟨t,hm⟩)

/-- Two physical degree-k polynomials with the same top coefficient
have equal right-Radau defect classes. -/
theorem TimePartition.radauDefect_eq_of_topCoeff_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ) (u v : PolynomialModule ℝ E)
    (hu : ∀ n,j+2<n → u.coeff n=0) (hv : ∀ n,j+2<n → v.coeff n=0)
    (h : u.coeff (j+2)=v.coeff (j+2)) :
    I.radauPolynomialDefectLpInternal i j u=I.radauPolynomialDefectLpInternal i j v := by
  apply Lp.ext
  filter_upwards [defect_ae I i j u hu,defect_ae I i j v hv] with t h₁ h₂
  exact h₁.trans ((congrArg (_ • ·) h).trans h₂.symm)

/-- A degree-k polynomial defect depends linearly on the coefficient
of order k even on a translated, nonunit slab. -/
theorem TimePartition.radauDefect_sub_of_topCoeff_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ) (u v e : PolynomialModule ℝ E)
    (hu : ∀ n,j+2<n → u.coeff n=0) (hv : ∀ n,j+2<n → v.coeff n=0) (he : ∀ n,j+2<n → e.coeff n=0)
    (htop : u.coeff (j+2)-v.coeff (j+2)=e.coeff (j+2)) :
    I.radauPolynomialDefectLpInternal i j u-I.radauPolynomialDefectLpInternal i j v=I.radauPolynomialDefectLpInternal i j e := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (I.radauPolynomialDefectLpInternal i j u) (I.radauPolynomialDefectLpInternal i j v),
    defect_ae I i j u hu,defect_ae I i j v hv,defect_ae I i j e he] with t ht h₁ h₂ h₃
  exact ht.trans (((congrArg₂ (·-·) h₁ h₂).trans ((smul_sub _ _ _).symm.trans (congrArg (_ • ·) htop))).trans h₃.symm)

/-- A concrete gradient polynomial gives the original selected
trial-gradient defect class whenever its values are the representative
of that trial on the physical slab. -/
theorem OneDimSpaceTimeMesh.dirichletTrialGradientDefect_polynomial_internal
    (M : OneDimSpaceTimeMesh D roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection D roots T M p k) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k.val<n → W.coeff n=0)
    (hu : ∀ t,t∈M.time.slab i → ∀ ht : t∈Icc 0 T.val,
      oneDimRadauTrialContinuousRepresentative D roots T M p k u ⟨t,ht⟩=PolynomialModule.eval t W) :
    let G := oneDimGradientCLM_internal D
    OneDimTrialSlabGradientDefectInternal D roots T M p k u i
      (M.time.radauPolynomialDefectLpInternal i (k.val-2) (PolynomialModule.map ℝ G.toLinearMap W)) := by
  intro G
  let P := PolynomialModule.map ℝ G.toLinearMap W
  let f := oneDimRadauTrialContinuousRepresentative D roots T M p k u
  let g : C(M.time.slab i,H) := ⟨fun t => G (f ⟨t.val,oneDimSlab_mem_global_internal M i t⟩),
    G.continuous.comp (f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩
  have he : M.time.radauDefectInputInternal i P=g := by
    ext t : 1
    exact (PolynomialModule.eval_map ℝ G.toLinearMap W t.val).trans (congrArg G (hu t.val t.property _).symm)
  have hdeg (n) (hn : k.val-2+2<n) : P.coeff n=0 := by
    change G (W.coeff n)=0
    rw [hW n (Nat.sub_add_cancel k.property ▸ hn),map_zero]
  filter_upwards [M.time.radauPolynomialDefectLpInternal_ae i (k.val-2) P hdeg] with t ht
  intro hm
  change _=g ⟨t,hm⟩-(M.time.rightRadauInterpolation i (k.val-2) _ g).val ⟨t,hm⟩
  rw [← he]
  exact ht hm

/-- Exact preservation of the physical polynomial L² norm by the
gradient map when the spatial energy fiber is H¹₀ in its gradient norm. -/
theorem oneDimDirichletGradient_polynomialLp_norm_internal (a b : ℝ) (hab : a<b) (W : PolynomialModule ℝ V) :
    let G := oneDimGradientCLM_internal D
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab (PolynomialModule.map ℝ G.toLinearMap W)‖ =
      ‖heatPolynomialModule_evalLp_Ioc_internal a b hab W‖ := by
  intro G
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [oneDimDirichletPolynomial_evalLp_sq_internal,oneDimDirichletPolynomial_evalLp_sq_internal]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show PolynomialModule.eval t (PolynomialModule.map ℝ G.toLinearMap W)=G (PolynomialModule.eval t W) from PolynomialModule.eval_map ℝ G.toLinearMap W t]
  exact congrArg (·^2) (by rw [show G _=_ from oneDimGradientCLM_internal_apply D (PolynomialModule.eval t W),spatialH10_norm_eq_gradientNorm,SpatialH10.gradientNorm])

end SpaceTimeOptimality.Optimality
