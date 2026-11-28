module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphPoincareClosure
public import Mathlib.Topology.MetricSpace.Bounded

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem spatialH10_value_injective_aux
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Function.Injective (SpatialH10.value : SpatialH10 n Ω → SpatialH10ValueDomain n Ω) := by
  intro u v huv
  cases u with | mk a =>
  cases v with | mk b =>
  cases huv
  rfl

/-- On a bounded spatial domain, the nominal `H₀¹` gradient map is injective. -/
theorem spatialH10GradientLinear_injective_of_bounded
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val)))) :
    Function.Injective (spatialH10GradientLinear n Ω) := by
  obtain ⟨R, hR, hΩR⟩ := hΩ.subset_ball_lt 0 0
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
    n Ω hR hΩR (u - v).value.val 0 hmem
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
    apply spatialH10_value_injective_aux n Ω
    apply Subtype.ext
    rw [hzeroValue]
    exact hv
  exact sub_eq_zero.mp hdiff

end SpaceTimeOptimality.Optimality
