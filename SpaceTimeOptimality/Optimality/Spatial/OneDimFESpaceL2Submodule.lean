module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The literal conforming finite element predicate is closed under real linear operations. -/
noncomputable def oneDimConformingFESpaceSubmodule
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    Submodule ℝ (SpatialH10 ⟨1, by decide⟩ domain.openDomain) where
  carrier := oneDimConformingFESpace domain rootCount p M
  zero_mem' := by
    intro T hT
    refine ⟨0, ?_⟩
    have hzero : (0 : SpatialH10 ⟨1, by decide⟩ domain.openDomain).value.val = 0 := by
      simpa only [spatialH10ValueLinear_apply] using
        (spatialH10ValueLinear ⟨1, by decide⟩ domain.openDomain).map_zero
    have hae := (Lp.coeFn_zero ℝ 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))).filter_mono
      (ae_restrict_le (μ := volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))
        (s := T.oneDimClosedCell))
    filter_upwards [hae] with x hx
    change (let f : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := (0 : SpatialH10 ⟨1, by decide⟩ domain.openDomain).value.val; f x) = _
    rw [hzero]
    change ((0 : Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))) :
      EuclideanSpace ℝ (Fin 1) → ℝ) x = _
    simpa using hx
  add_mem' := by
    intro u v hu hv T hT
    obtain ⟨qu, hqu⟩ := hu T hT
    obtain ⟨qv, hqv⟩ := hv T hT
    refine ⟨qu + qv, ?_⟩
    have hadd := (Lp.coeFn_add u.value.val v.value.val).filter_mono
      (ae_restrict_le (μ := volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))
        (s := T.oneDimClosedCell))
    filter_upwards [hadd, hqu, hqv] with x haddx hqux hqvx
    dsimp only at hqux hqvx
    change (let f : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := (u + v).value.val; f x) = _
    rw [spatialH10_value_add, Submodule.coe_add, Polynomial.eval_add]
    exact (haddx.trans (by rw [Pi.add_apply, hqux, hqvx]))
  smul_mem' := by
    intro c u hu T hT
    obtain ⟨q, hq⟩ := hu T hT
    refine ⟨c • q, ?_⟩
    have hsmul := (Lp.coeFn_smul c u.value.val).filter_mono
      (ae_restrict_le (μ := volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))
        (s := T.oneDimClosedCell))
    filter_upwards [hsmul, hq] with x hsmulx hqx
    dsimp only at hqx
    change (let f : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := (c • u).value.val; f x) = _
    rw [spatialH10_value_smul, Submodule.coe_smul, Polynomial.eval_smul]
    exact hsmulx.trans (by rw [Pi.smul_apply, hqx])

/-- The H₀¹ finite element submodule has precisely the source FE predicate as
its carrier. -/
theorem oneDimConformingFESpaceSubmodule_coe
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    (oneDimConformingFESpaceSubmodule domain rootCount p M :
      Set (SpatialH10 ⟨1, by decide⟩ domain.openDomain)) =
      oneDimConformingFESpace domain rootCount p M := by
  rfl

/-- The actual `L²` image of the conforming finite element space, as a submodule. -/
noncomputable def oneDimConformingFESpaceL2Submodule
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    Submodule ℝ (SpatialL2 ⟨1, by decide⟩ domain.openDomain) :=
  (oneDimConformingFESpaceSubmodule domain rootCount p M).map
    (spatialH10ValueLinear ⟨1, by decide⟩ domain.openDomain)

/-- The submodule carrier is exactly the FE `L²` image. -/
theorem oneDimConformingFESpaceL2Submodule_coe
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    (oneDimConformingFESpaceL2Submodule domain rootCount p M :
      Set (SpatialL2 ⟨1, by decide⟩ domain.openDomain)) =
      oneDimConformingFESpaceL2 domain rootCount p M := by
  ext f
  simp only [oneDimConformingFESpaceL2Submodule, oneDimConformingFESpaceL2,
    Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (spatialH10ValueLinear_apply _ _ _).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, spatialH10ValueLinear_apply _ _ _⟩

end SpaceTimeOptimality.Optimality
