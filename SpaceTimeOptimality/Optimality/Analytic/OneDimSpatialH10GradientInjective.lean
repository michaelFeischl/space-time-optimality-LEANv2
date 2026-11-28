module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphPoincareClosure
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A positive ball around the origin contains the one-dimensional source domain. -/
theorem SpatialInterval.openDomain_subset_ball (I : SpatialInterval) :
    ∃ R : ℝ, 0 < R ∧
      (I.openDomain : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 R := by
  exact I.openDomain_isBounded.subset_ball_lt 0 0

private theorem spatialH10_value_injective
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Function.Injective (SpatialH10.value : SpatialH10 n Ω → SpatialH10ValueDomain n Ω) := by
  intro u v huv
  cases u with | mk a =>
  cases v with | mk b =>
  cases huv
  rfl

/-- On the one-dimensional source domain, the nominal `H₀¹` gradient map is injective. -/
theorem SpatialInterval.spatialH10GradientLinear_injective (I : SpatialInterval) :
    Function.Injective
      (spatialH10GradientLinear (⟨1, by decide⟩ : {d : ℕ // 0 < d}) I.openDomain) := by
  let n : {d : ℕ // 0 < d} := ⟨1, by decide⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin n.val)) := I.openDomain
  change Function.Injective (spatialH10GradientLinear n Ω)
  obtain ⟨R, hR, hΩ⟩ := I.openDomain_subset_ball
  intro u v hgrad
  have hzeroGrad : (spatialH10GradientLinear n Ω) (u - v) = 0 := by
    rw [map_sub, hgrad, sub_self]
  have hgradient0 : (u - v).gradient n Ω = 0 := by
    calc
      (u - v).gradient n Ω = (spatialH10GradientLinear n Ω) (u - v) :=
        (spatialH10GradientLinear_apply n Ω (u - v)).symm
      _ = 0 := hzeroGrad
  have hmem : ((u - v).value.val, (0 : SpatialVectorL2 n Ω)) ∈
      spatialSmoothGraphClosure n Ω :=
    (SpatialH10.mem_graph_iff_eq_gradient n Ω (u - v) 0).2 hgradient0.symm
  have hbound := spatialSmoothGraphClosure_value_norm_le_gradient_norm
    n Ω hR hΩ (u - v).value.val 0 hmem
  have hv : (u - v).value.val = 0 := by
    have hn : ‖(u - v).value.val‖ = 0 :=
      le_antisymm (by simpa using hbound) (norm_nonneg _)
    exact norm_eq_zero.mp hn
  have hzeroValue : (0 : SpatialH10 n Ω).value.val = 0 := by
    calc
      (0 : SpatialH10 n Ω).value.val = (spatialH10ValueLinear n Ω) 0 :=
        (spatialH10ValueLinear_apply n Ω 0).symm
      _ = 0 := (spatialH10ValueLinear n Ω).map_zero
  have hdiff : u - v = 0 := by
    apply spatialH10_value_injective n Ω
    apply Subtype.ext
    rw [hzeroValue]
    exact hv
  exact sub_eq_zero.mp hdiff

end SpaceTimeOptimality.Optimality
