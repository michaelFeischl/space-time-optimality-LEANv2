module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The fixed-leaf spatial Laplacian as a bounded linear map on the actual
finite-dimensional conforming FE space. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells})

/-- Membership in the FE submodule supplies the actual cellwise polynomial
witness predicate. -/
theorem oneDimFE_submodule_mem_internal
    (u : oneDimConformingFESpaceSubmodule domain rootCount p M) :
    u.val ∈ oneDimConformingFESpace domain rootCount p M := by
  rw [← oneDimConformingFESpaceSubmodule_coe]
  exact u.property

/-- Restriction to the unique degree-bounded polynomial on the physical leaf
is linear in the Sobolev finite element. -/
noncomputable def oneDimFECellPolynomialLinearInternal :
    oneDimConformingFESpaceSubmodule domain rootCount p M →ₗ[ℝ] degreeLT ℝ (p.val + 1) := by
  let S := oneDimConformingFESpaceSubmodule domain rootCount p M
  let h (u : S) := oneDimFE_submodule_mem_internal domain rootCount p M u
  let q (u : S) := oneDimFECellPolynomial domain rootCount p M u.val (h u) T
  have hq (u : S) := (oneDimFECellPolynomial_iff domain rootCount p M u.val (h u) T (q u)).mp rfl
  refine { toFun := q, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    symm
    apply (oneDimFECellPolynomial_iff domain rootCount p M (u + v).val (h (u + v)) T _).mpr
    have hadd := (Lp.coeFn_add u.val.value.val v.val.value.val).filter_mono
      (ae_restrict_le (μ := volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))
        (s := T.val.oneDimClosedCell))
    filter_upwards [hadd, hq u, hq v] with x hx hu hv
    dsimp only at hu hv
    change (let f : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      (u.val + v.val).value.val; f x) = _
    rw [spatialH10_value_add, Submodule.coe_add, eval_add]
    exact hx.trans (by rw [Pi.add_apply, hu, hv])
  · intro c u
    symm
    apply (oneDimFECellPolynomial_iff domain rootCount p M (c • u).val (h (c • u)) T _).mpr
    have hsmul := (Lp.coeFn_smul c u.val.value.val).filter_mono
      (ae_restrict_le (μ := volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))
        (s := T.val.oneDimClosedCell))
    filter_upwards [hsmul, hq u] with x hx hu
    dsimp only at hu
    change (let f : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      (c • u.val).value.val; f x) = _
    rw [spatialH10_value_smul, Submodule.coe_smul, eval_smul]
    exact hx.trans (by rw [Pi.smul_apply, hu]; rfl)

/-- The elementwise Laplacian of the FE function at a fixed physical leaf is
a linear map into the actual cell L² space. -/
noncomputable def oneDimFECellLaplacianLinearInternal :
    oneDimConformingFESpaceSubmodule domain rootCount p M →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) := by
  let S := oneDimConformingFESpaceSubmodule domain rootCount p M
  let q := oneDimFECellPolynomialLinearInternal domain rootCount p M T
  let F (u : S) := oneDimFECellLaplacianLpInternal domain rootCount p M u.val
    (oneDimFE_submodule_mem_internal domain rootCount p M u) T
  have hF (u : S) : ⇑(F u) =ᵐ[volume.restrict T.val.oneDimClosedCell] fun y =>
      (q u).val.derivative.derivative.eval (y 0) :=
    oneDimFECellLaplacianLpInternal_ae domain rootCount p M u.val _ T
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    apply Lp.ext
    filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add (F u) (F v)] with x h huv hv huv'
    rw [h, huv', Pi.add_apply, huv, hv, map_add, Submodule.coe_add,
      derivative_add, derivative_add, eval_add]
  · intro c u
    apply Lp.ext
    filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u)] with x h hu hcu
    rw [RingHom.id_apply, h, hcu, Pi.smul_apply, hu, map_smul, Submodule.coe_smul,
      derivative_smul, derivative_smul, eval_smul]

/-- The bounded linear elementwise Laplacian on the spatial FE subspace of
this fixed mesh. Its operator norm may depend on the cell and mesh. -/
noncomputable def oneDimFECellLaplacianContinuousLinearInternal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    oneDimConformingFESpaceSubmodule domain rootCount p M →L[ℝ]
      Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  letI := oneDimConformingFESpaceSubmodule_finiteDimensional domain rootCount p M
  exact (oneDimFECellLaplacianLinearInternal domain rootCount p M T).toContinuousLinearMap

theorem oneDimFECellLaplacianContinuousLinearInternal_apply
    (u : oneDimConformingFESpaceSubmodule domain rootCount p M) :
    oneDimFECellLaplacianContinuousLinearInternal domain rootCount p M T u =
      oneDimFECellLaplacianLpInternal domain rootCount p M u.val
        (oneDimFE_submodule_mem_internal domain rootCount p M u) T := by
  rfl

end SpaceTimeOptimality.Optimality
