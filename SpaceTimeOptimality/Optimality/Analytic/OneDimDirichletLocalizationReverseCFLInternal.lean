module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationTimeDerivativeInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalApproximationInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMeshCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationPhysicalMax

/-! Dual time-derivative control on the physical core produced above
the actual reverse-CFL generation floor. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- The prescribed search floor makes every later core leaf's physical
length at most the square root of reverse CFL times the slab length. -/
theorem OneDimForestMesh.cell_width_le_reverseCFL_of_floor_internal {D : SpatialInterval} {roots : {m : ℕ // 0 < m}}
    (M : OneDimForestMesh D roots) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (s : {t : ℝ // 0 < t}) (hf : (OneDimUniformFloor.mesh D roots gStar Cg Cr s).Refines M)
    (c : SpatialInterval) (hc : c∈M.cells) : c.right-c.left≤Real.sqrt (Cr.val*s.val) := by
  let N := OneDimUniformFloor.mesh D roots gStar Cg Cr s
  obtain ⟨j,hN,_,_,hmax,_⟩ := (OneDimUniformFloor.mesh_iff_firstPhysicalFloor D roots gStar Cg Cr s N).mpr rfl
  obtain ⟨b,hb,hsub⟩ := hf c hc
  have hdiam := Metric.diam_mono hsub b.oneDimClosedCell_isCompact.isBounded
  rw [c.oneDimClosedCell_diam,b.oneDimClosedCell_diam] at hdiam
  change b∈N.cells at hb
  rw [hN] at hb hmax
  dsimp only at hmax
  rw [oneDimUniformGenerationMesh_physicalMaxSq_eq] at hmax
  rw [oneDimUniformGenerationMesh_cell_length D roots (gStar+j) b hb] at hdiam
  have hpos := mul_nonneg Cr.property.le s.property.le
  apply (Real.le_sqrt (sub_nonneg.mpr c.left_lt_right.le) hpos).mpr
  exact (pow_le_pow_left₀ (sub_nonneg.mpr c.left_lt_right.le) hdiam 2).trans
    (hmax.trans (div_le_self hpos Cg.property))

/-- The derivative estimate at an actual core forest, with only the
source H¹ projector stability input at that core. The source's
reverse-CFL floor and the proved nodal approximation supply the
spatial coefficient, and the actual polynomial inverse inequality
supplies the matching inverse power of the slab length. -/
theorem OneDimForestMesh.dirichletCoreDerivative_of_floor_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (gStar : ℕ)
    (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (a b : ℝ) (hab : a<b)
    (hf : (OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨b-a,sub_pos.mpr hab⟩).Refines M)
    (C : ℝ) (hstab : ∀ u : SpatialH10 n₁ D.openDomain,‖oneDimSpatialH10Projection D roots p M u‖≤C*‖u‖)
    (W : PolynomialModule ℝ (SpatialH10 n₁ D.openDomain)) (hW : ∀ n,k<n → W.coeff n=0) :
    let L := M.dirichletSpatialProjectorLinearInternal p
    let E := PolynomialModule.map ℝ ((LinearMap.id : SpatialH10 n₁ D.openDomain →ₗ[ℝ] SpatialH10 n₁ D.openDomain)-L) W
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    ‖J.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab (heatPolynomialModuleDerivativeInternal E))‖^2 ≤
      (4*Cr.val)^2*heatTemporalInverseSquaredConstantInternal k * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab E‖^2 := by
  let H := Real.sqrt (Cr.val*(b-a))
  have hs : 0≤Cr.val*(b-a) := mul_nonneg Cr.property.le (sub_nonneg.mpr hab.le)
  apply M.dirichletCorePolynomialDerivative_le_internal p k a b hab C (2*H) (4*Cr.val)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) Cr.property.le) _ hstab _ W hW
  · dsimp only [H]
    rw [mul_pow,Real.sq_sqrt hs]
    exact le_of_eq (by ring)
  · exact M.exists_fe_value_approximation_internal p H (Real.sqrt_nonneg _)
      (M.cell_width_le_reverseCFL_of_floor_internal gStar Cg Cr ⟨b-a,sub_pos.mpr hab⟩ hf)

end SpaceTimeOptimality.Optimality
