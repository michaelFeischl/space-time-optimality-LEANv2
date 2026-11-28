module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationEquation
public import SpaceTimeOptimality.Optimality.Spatial.OneDimInitialProjectionRefinementInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialSlabTraceInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInner

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The polynomial quantified by the literal node equations is present on
every actual slab for every installed trial. -/
theorem oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃! P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Q.time.slab i,
        PolynomialModule.eval t P ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          oneDimRadauTrialContinuousRepresentative
            domain rootCount tEnd Q p k u ⟨t, ht⟩ =
            PolynomialModule.eval t P)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  have hf :
      ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          oneDimRadauTrialContinuousRepresentative
            domain rootCount tEnd Q p k u ⟨t, ht⟩ =
            (u.val.val : ℝ →
              SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t :=
    (oneDimRadauTrialContinuousRepresentative_iff
      domain rootCount tEnd Q p k u
      (oneDimRadauTrialContinuousRepresentative
        domain rootCount tEnd Q p k u)).mp rfl
  obtain ⟨P, hdegree, hFE, hEq, _⟩ :=
    oneDimRadauTrial_slabTrace_internal domain rootCount tEnd Q p k u i
      (oneDimRadauTrialContinuousRepresentative
        domain rootCount tEnd Q p k u) hf
  refine ⟨P, ⟨hdegree, hFE, hEq⟩, ?_⟩
  intro P' hP'
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal P' P
    (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
  intro t ht
  have ha : 0 ≤ Q.time.cut i.castSucc := by
    rw [← Q.time.cut_zero]
    exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
  have hb : Q.time.cut i.succ ≤ tEnd.val := by
    rw [← Q.time.cut_last]
    exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  have hclosed : t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := ⟨ht.1.le, ht.2.le⟩
  have htGlobal : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  exact (hP'.2.2 t hclosed htGlobal).symm.trans (hEq t hclosed htGlobal)

/-- The fderiv expression in the collocation definition is evaluation of the
coefficientwise polynomial time derivative, even at a Radau endpoint. -/
theorem oneDimRadauCollocationEquation_fderiv_apply_one_internal
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : PolynomialModule ℝ Z) (t : ℝ) :
    fderiv ℝ (fun s : ℝ => PolynomialModule.eval s P) t (1 : ℝ) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) := by
  rw [fderiv_apply_one_eq_deriv]
  exact (heatPolynomialModule_hasDerivAt_eval_internal P t).deriv

/-- The explicit vector-L² stiffness pairing is the installed gradient pairing;
this does not invoke the norm or inner product on the nominal H₀¹ carrier. -/
theorem oneDimRadauCollocationEquation_gradient_pairing_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u v : SpatialH10 n Ω) :
    inner ℝ (SpatialH10.gradient n Ω u) (SpatialH10.gradient n Ω v) =
      u.gradientInner n Ω v := rfl

/-- A solution on any reachable mesh reproduces data resolved on the initial
first slab. -/
theorem oneDimRadauCollocationEquation_initialTrace_of_reachable
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (P Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hQ : P.Reachable k Q)
    (hu₀ : u₀ ∈ oneDimConformingFESpaceL2 domain rootCount p
      (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u) :
    oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u = u₀ :=
  hu.1.trans (OneDimSpaceTimeMesh.initial_projection_eq_of_reachable p hQ u₀ hu₀)

end SpaceTimeOptimality.Optimality
