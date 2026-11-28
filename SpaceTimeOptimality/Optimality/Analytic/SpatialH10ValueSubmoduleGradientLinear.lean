module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientIff

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique graph-gradient is linear on the exact value submodule. -/
noncomputable def spatialH10ValueSubmodule.gradientLinear
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    spatialH10ValueSubmodule n Ω →ₗ[ℝ] SpatialVectorL2 n Ω where
  toFun := spatialH10ValueSubmodule.gradient n Ω
  map_add' := by
    intro u v
    have hu : (u.val, spatialH10ValueSubmodule.gradient n Ω u) ∈
        spatialSmoothGraphClosure n Ω :=
      (spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω u _).2 rfl
    have hv : (v.val, spatialH10ValueSubmodule.gradient n Ω v) ∈
        spatialSmoothGraphClosure n Ω :=
      (spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω v _).2 rfl
    rw [← spatialGraphClosedSubmodule_coe n Ω] at hu hv
    have hsum := (spatialGraphClosedSubmodule n Ω).add_mem hu hv
    change (u.val + v.val,
      spatialH10ValueSubmodule.gradient n Ω u +
        spatialH10ValueSubmodule.gradient n Ω v) ∈
      spatialGraphClosedSubmodule n Ω at hsum
    have hsum' : ((u + v).val,
        spatialH10ValueSubmodule.gradient n Ω u +
          spatialH10ValueSubmodule.gradient n Ω v) ∈
        spatialSmoothGraphClosure n Ω := by
      rw [← spatialGraphClosedSubmodule_coe n Ω]
      change ((u + v).val,
        spatialH10ValueSubmodule.gradient n Ω u +
          spatialH10ValueSubmodule.gradient n Ω v) ∈
        spatialGraphClosedSubmodule n Ω
      simpa only [Submodule.coe_add] using hsum
    exact ((spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω (u + v) _).mp hsum').symm
  map_smul' := by
    intro c u
    have hu : (u.val, spatialH10ValueSubmodule.gradient n Ω u) ∈
        spatialSmoothGraphClosure n Ω :=
      (spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω u _).2 rfl
    rw [← spatialGraphClosedSubmodule_coe n Ω] at hu
    have hsmul := (spatialGraphClosedSubmodule n Ω).smul_mem c hu
    change (c • u.val, c • spatialH10ValueSubmodule.gradient n Ω u) ∈
      spatialGraphClosedSubmodule n Ω at hsmul
    have hsmul' : ((c • u).val,
        c • spatialH10ValueSubmodule.gradient n Ω u) ∈
        spatialSmoothGraphClosure n Ω := by
      rw [← spatialGraphClosedSubmodule_coe n Ω]
      change ((c • u).val, c • spatialH10ValueSubmodule.gradient n Ω u) ∈
        spatialGraphClosedSubmodule n Ω
      simpa only [Submodule.coe_smul] using hsmul
    exact ((spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω (c • u) _).mp hsmul').symm

end SpaceTimeOptimality.Optimality
