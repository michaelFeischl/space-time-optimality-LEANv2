module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentative
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauInterpolationMapInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabFunctionLpInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
import Mathlib.Topology.Order.ProjIcc

/-! The physical slab gradient interpolation defect exists in a genuine
time-`L²` fiber and commutes pointwise with the bounded spatial gradient. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def oneDimGradientCLM_internal
    (domain : SpatialInterval)
    [Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))] :
    SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain →L[ℝ]
      SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
  (spatialH10GradientLinear ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain).mkContinuousOfExistsBound (by
    refine ⟨1, ?_⟩
    intro u
    rw [one_mul, spatialH10GradientLinear_apply,
      spatialH10_norm_eq_gradientNorm, SpatialH10.gradientNorm]
    )

theorem oneDimGradientCLM_internal_apply
    (domain : SpatialInterval)
    [Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
    oneDimGradientCLM_internal domain u =
      SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u :=
  spatialH10GradientLinear_apply _ _ _

theorem oneDimSlab_mem_global_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount) (t : Q.time.slab i) :
    t.val ∈ Icc (0 : ℝ) tEnd.val := by
  have ha : 0 ≤ Q.time.cut i.castSucc := by
    rw [← Q.time.cut_zero]
    exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
  have hb : Q.time.cut i.succ ≤ tEnd.val := by
    rw [← Q.time.cut_last]
    exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  exact ⟨ha.trans t.property.1.le, t.property.2.trans hb⟩

/-- For an actual trial and slab, the spatial gradient minus its selected
right-Radau time interpolant defines one `L²` class. Its pointwise value is
also the gradient of the `V`-valued interpolation defect. -/
theorem oneDimRadauSlab_gradientDefect_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
    let G := oneDimGradientCLM_internal domain
    ∃ v : ContinuousMap (Q.time.slab i)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ t : Q.time.slab i,
        v t = f ⟨t.val, oneDimSlab_mem_global_internal Q i t⟩) ∧
      let g : ContinuousMap (Q.time.slab i)
          (SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
        ⟨fun t => G (v t), G.continuous.comp v.continuous⟩
      ∃! d : Lp (SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
          2 (volume.restrict (Q.time.slab i)),
        (∀ᵐ t ∂(volume.restrict (Q.time.slab i)),
          ∀ ht : t ∈ Q.time.slab i,
            (d : ℝ → SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t =
              G (v ⟨t, ht⟩) -
                (Q.time.rightRadauInterpolation i (k.val - 2) _ g).val ⟨t, ht⟩) ∧
        (∀ t : Q.time.slab i,
          G (v t) - (Q.time.rightRadauInterpolation i (k.val - 2) _ g).val t =
            G (v t - (Q.time.rightRadauInterpolation i (k.val - 2) _ v).val t))) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let G := oneDimGradientCLM_internal domain
  let v : ContinuousMap (Q.time.slab i)
      (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
    ⟨fun t => f ⟨t.val, oneDimSlab_mem_global_internal Q i t⟩,
      f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  refine ⟨v, fun t => rfl, ?_⟩
  let g : ContinuousMap (Q.time.slab i)
      (SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
    ⟨fun t => G (v t), G.continuous.comp v.continuous⟩
  let μ : Measure ℝ := volume.restrict (Q.time.slab i)
  let F : ℝ → SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
    fun t => G (f (projIcc 0 tEnd.val tEnd.property.le t))
  have hFcont : Continuous F := G.continuous.comp (f.continuous.comp continuous_projIcc)
  have hFmem : MemLp F 2 μ := by
    letI : IsFiniteMeasure μ := by
      change IsFiniteMeasure (volume.restrict
        (Ioc (Q.time.cut i.castSucc) (Q.time.cut i.succ)))
      infer_instance
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hFcont :
      IsCompact (F '' Icc (0 : ℝ) tEnd.val)).isBounded.exists_norm_le
    apply MemLp.of_bound hFcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := Q.time.cut i.castSucc)
      (b := Q.time.cut i.succ))] with t ht
    have hglobal : t ∈ Icc (0 : ℝ) tEnd.val :=
      oneDimSlab_mem_global_internal Q i ⟨t, ht⟩
    exact hC _ ⟨t, hglobal, rfl⟩
  let rW := Q.time.rightRadauInterpolation i (k.val - 2) _ g
  obtain ⟨w, hw, _⟩ := Q.time.rightRadauSlabPolynomial_existsUnique_lp_internal
    i (k.val - 2) _ rW
  let z : Lp (SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 μ :=
    hFmem.toLp F
  let d := z - w
  have hd : ∀ᵐ t ∂μ, ∀ ht : t ∈ Q.time.slab i,
      (d : ℝ → SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t =
        G (v ⟨t, ht⟩) - rW.val ⟨t, ht⟩ := by
    filter_upwards [Lp.coeFn_sub z w, hFmem.coeFn_toLp, hw] with t hsub hz hwt
    intro ht
    have hglobal := oneDimSlab_mem_global_internal Q i ⟨t, ht⟩
    have hFpoint : F t = G (v ⟨t, ht⟩) := by
      simp only [F, v, projIcc_of_mem tEnd.property.le hglobal]
      congr 1
    calc
      (d : ℝ → SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t =
          (z : ℝ → _) t - (w : ℝ → _) t := hsub
      _ = F t - rW.val ⟨t, ht⟩ := by rw [hz, hwt ht]
      _ = G (v ⟨t, ht⟩) - rW.val ⟨t, ht⟩ := by rw [hFpoint]
  have hpoint (t : Q.time.slab i) :
      G (v t) - rW.val t =
        G (v t - (Q.time.rightRadauInterpolation i (k.val - 2) _ v).val t) := by
    rw [← Q.time.rightRadauInterpolation_map_apply_internal i (k.val - 2) _ _ G v t]
    exact (map_sub G (v t) ((Q.time.rightRadauInterpolation i (k.val - 2) _ v).val t)).symm
  refine ⟨d, ⟨hd, hpoint⟩, ?_⟩
  intro d' hd'
  apply Lp.ext
  filter_upwards [hd'.1, hd,
    ae_restrict_mem (measurableSet_Ioc (a := Q.time.cut i.castSucc)
      (b := Q.time.cut i.succ))] with t hdt hdd ht
  exact (hdt ht).trans (hdd ht).symm

/-- The interpolated gradient is the bounded gradient of the interpolation
of the actual slab polynomial, whose evaluation is the trial's unique
continuous trace on that slab. -/
theorem oneDimRadauSlab_gradientInterpolation_polynomial_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
    let G := oneDimGradientCLM_internal domain
    ∃ P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ m, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Q.time.slab i, PolynomialModule.eval t P ∈
        oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      (∀ t : Q.time.slab i,
        f ⟨t.val, oneDimSlab_mem_global_internal Q i t⟩ =
          PolynomialModule.eval t.val P) ∧
      let vP : ContinuousMap (Q.time.slab i)
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
        ⟨fun t => PolynomialModule.eval t.val P,
          (heatTemporalPolynomial_eval_continuous_internal P).comp continuous_subtype_val⟩
      let gP : ContinuousMap (Q.time.slab i)
          (SpatialVectorL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
        ⟨fun t => G (vP t), G.continuous.comp vP.continuous⟩
      ∀ t : Q.time.slab i,
        (Q.time.rightRadauInterpolation i (k.val - 2) _ gP).val t =
          G ((Q.time.rightRadauInterpolation i (k.val - 2) _ vP).val t)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨P, hP, _⟩ := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal
    domain rootCount tEnd Q p k u i
  refine ⟨P, hP.1, hP.2.1, ?_, ?_⟩
  · intro t
    exact hP.2.2 t.val ⟨t.property.1.le, t.property.2⟩
      (oneDimSlab_mem_global_internal Q i t)
  · intro vP gP t
    exact (Q.time.rightRadauInterpolation_map_apply_internal i (k.val - 2)
      _ _ (oneDimGradientCLM_internal domain) vP t).symm

end SpaceTimeOptimality.Optimality
