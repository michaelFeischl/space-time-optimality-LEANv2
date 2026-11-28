module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphPoincareClosure
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Completeness of the canonical restricted scalar `L²` alias. -/
noncomputable instance instCompleteSpaceSpatialL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    CompleteSpace (SpatialL2 n Ω) := by
  unfold SpatialL2
  infer_instance

/-- Completeness of the canonical restricted vector `L²` alias. -/
noncomputable instance instCompleteSpaceSpatialVectorL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    CompleteSpace (SpatialVectorL2 n Ω) := by
  unfold SpatialVectorL2
  infer_instance

/-- Recover a nominal spatial `H₀¹` value from one point of the actual
closed smooth value-gradient graph. -/
noncomputable def spatialH10OfGraph
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : spatialGraphClosedSubmodule n Ω) : SpatialH10 n Ω :=
  ⟨⟨p.val.1, ⟨p.val.2, by
    rw [← spatialGraphClosedSubmodule_coe n Ω]
    exact p.property⟩⟩⟩

/-- The nominal value with its selected gradient is linearly equivalent to
the actual closed smooth value-gradient graph. -/
noncomputable def spatialH10GraphLinearEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω ≃ₗ[ℝ] spatialGraphClosedSubmodule n Ω where
  toFun u := ⟨((spatialH10ValueLinear n Ω) u,
      (spatialH10GradientLinear n Ω) u), by
    change ((spatialH10ValueLinear n Ω) u,
      (spatialH10GradientLinear n Ω) u) ∈
      (spatialGraphClosedSubmodule n Ω :
        Set (SpatialL2 n Ω × SpatialVectorL2 n Ω))
    rw [spatialGraphClosedSubmodule_coe n Ω]
    simpa only [spatialH10ValueLinear_apply, spatialH10GradientLinear_apply] using
      (SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl⟩
  invFun := spatialH10OfGraph n Ω
  left_inv := by
    intro u
    have hv : (spatialH10OfGraph n Ω
        ⟨((spatialH10ValueLinear n Ω) u,
          (spatialH10GradientLinear n Ω) u), by
          change ((spatialH10ValueLinear n Ω) u,
            (spatialH10GradientLinear n Ω) u) ∈
              (spatialGraphClosedSubmodule n Ω :
                Set (SpatialL2 n Ω × SpatialVectorL2 n Ω))
          rw [spatialGraphClosedSubmodule_coe n Ω]
          simpa only [spatialH10ValueLinear_apply, spatialH10GradientLinear_apply] using
            (SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl⟩).value = u.value := by
      apply Subtype.ext
      change (spatialH10ValueLinear n Ω) u = u.value.val
      exact spatialH10ValueLinear_apply n Ω u
    cases u with
    | mk value =>
      exact congrArg SpatialH10.mk hv
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change (spatialH10ValueLinear n Ω) (spatialH10OfGraph n Ω p) = p.val.1
      rw [spatialH10ValueLinear_apply]
      rfl
    · have hp : ((spatialH10OfGraph n Ω p).value.val, p.val.2) ∈
          spatialSmoothGraphClosure n Ω := by
        change (p.val.1, p.val.2) ∈ spatialSmoothGraphClosure n Ω
        rw [← spatialGraphClosedSubmodule_coe n Ω]
        exact p.property
      change (spatialH10GradientLinear n Ω) (spatialH10OfGraph n Ω p) = p.val.2
      rw [spatialH10GradientLinear_apply]
      exact ((SpatialH10.mem_graph_iff_eq_gradient n Ω
        (spatialH10OfGraph n Ω p) p.val.2).mp hp).symm
  map_add' := by
    intro u v
    apply Subtype.ext
    change ((spatialH10ValueLinear n Ω) (u + v),
      (spatialH10GradientLinear n Ω) (u + v)) =
      ((spatialH10ValueLinear n Ω) u,
        (spatialH10GradientLinear n Ω) u) +
      ((spatialH10ValueLinear n Ω) v,
        (spatialH10GradientLinear n Ω) v)
    simp only [map_add, Prod.mk_add_mk]
  map_smul' := by
    intro c u
    apply Subtype.ext
    change ((spatialH10ValueLinear n Ω) (c • u),
      (spatialH10GradientLinear n Ω) (c • u)) =
      c • ((spatialH10ValueLinear n Ω) u,
        (spatialH10GradientLinear n Ω) u)
    simp only [map_smul, Prod.smul_mk]

/-- The equivalence returns the scalar value and selected gradient,
with no change of representation. -/
theorem spatialH10GraphLinearEquiv_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) :
    (spatialH10GraphLinearEquiv n Ω u).val = (u.value.val, u.gradient n Ω) := by
  change ((spatialH10ValueLinear n Ω) u,
    (spatialH10GradientLinear n Ω) u) = _
  rw [spatialH10ValueLinear_apply, spatialH10GradientLinear_apply]

/-- The inverse graph map is bounded by the gradient coordinate of its
ambient pair. -/
theorem spatialH10GraphLinearEquiv_symm_norm_le
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (p : spatialGraphClosedSubmodule n Ω) :
    ‖(spatialH10GraphLinearEquiv n Ω).symm p‖ ≤ ‖p‖ := by
  let u := (spatialH10GraphLinearEquiv n Ω).symm p
  have hp : (spatialH10GraphLinearEquiv n Ω u).val = p.val := by
    exact congrArg Subtype.val ((spatialH10GraphLinearEquiv n Ω).apply_symm_apply p)
  rw [spatialH10_norm_eq_gradientNorm n Ω u, SpatialH10.gradientNorm]
  have hg : u.gradient n Ω = p.val.2 := by
    have happ := spatialH10GraphLinearEquiv_apply n Ω u
    have := congrArg Prod.snd (happ.symm.trans hp)
    exact this
  rw [hg]
  exact norm_snd_le p.val

/-- The actual closed smooth value-gradient graph and the nominal spatial
`H₀¹` carrier have equivalent normed topologies on a bounded domain. -/
noncomputable def spatialH10GraphContinuousLinearEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [hΩ : Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    SpatialH10 n Ω ≃L[ℝ] spatialGraphClosedSubmodule n Ω := by
  let R := Classical.choose (hΩ.out.subset_ball_lt 0 0)
  have hR : 0 < R := (Classical.choose_spec
    (hΩ.out.subset_ball_lt 0 0)).1
  have hball : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆
      Metric.ball 0 R := (Classical.choose_spec
    (hΩ.out.subset_ball_lt 0 0)).2
  let C : ℝ := 1 + 2 * R
  apply (spatialH10GraphLinearEquiv n Ω).toContinuousLinearEquivOfBounds C 1
  · intro u
    have hmem : (u.value.val, u.gradient n Ω) ∈
        spatialSmoothGraphClosure n Ω :=
      (SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl
    have hval := spatialSmoothGraphClosure_value_norm_le_gradient_norm
      n Ω hR hball u.value.val (u.gradient n Ω) hmem
    rw [spatialH10_norm_eq_gradientNorm n Ω u, SpatialH10.gradientNorm]
    have hgraph := spatialH10GraphLinearEquiv_apply n Ω u
    change ‖(spatialH10GraphLinearEquiv n Ω u).val‖ ≤
      C * ‖u.gradient n Ω‖
    rw [hgraph, Prod.norm_mk]
    apply max_le
    · dsimp [C]; nlinarith [norm_nonneg (u.gradient n Ω)]
    · dsimp [C]
      nlinarith [norm_nonneg (u.gradient n Ω),
        mul_nonneg (le_of_lt hR) (norm_nonneg (u.gradient n Ω))]
  · intro p
    simpa only [one_mul] using
      spatialH10GraphLinearEquiv_symm_norm_le n Ω p

/-- The source gradient-normed nominal spatial `H₀¹` is complete whenever
the spatial domain is bounded. -/
noncomputable instance instCompleteSpaceSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    CompleteSpace (SpatialH10 n Ω) := by
  let e := spatialH10GraphContinuousLinearEquiv n Ω
  exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mpr inferInstance

end SpaceTimeOptimality.Optimality
