module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationProjectorInternal

/-! The second-order dual gain on the kernel of the actual lifted
spatial L² projector, from first-order spatial L² approximation. -/

public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- If the first-order approximation coefficient of this actual forest
is A, the pivot-dual norm on the projector kernel has coefficient A².
The same approximation estimate is applied to the defect and to each
arbitrary dual test. -/
theorem OneDimForestMesh.dirichletProjectorKernel_pivot_le_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (A : ℝ) (hA : 0≤A)
    (happrox : ∀ z : SpatialH10 n₁ D.openDomain,∃ v∈oneDimConformingFESpace D roots p M,
      ‖z.value.val-v.value.val‖≤A*‖z‖) (g : SpatialH10 n₁ D.openDomain)
    (hg : oneDimSpatialH10Projection D roots p M g=0) :
    ‖spatialGelfandPivotCLMInternal n₁ D.openDomain g.value.val‖≤A^2*‖g‖ := by
  let V := SpatialH10 n₁ D.openDomain
  let H := SpatialL2 n₁ D.openDomain
  let K := spatialH10ValueContinuousInternal n₁ D.openDomain
  let S := oneDimConformingFESpaceL2Submodule D roots p M
  have hzero : S.starProjection (K g)=0 := by
    have h := ((oneDimSpatialH10Projection_iff D roots p M g _).mpr rfl).2
    rw [oneDimSpatialL2Projection_eq_starProjection] at h
    change S.starProjection (K g)=0
    rw [← show K (oneDimSpatialH10Projection D roots p M g)=S.starProjection (K g) from h,hg,map_zero]
  have horth : K g∈Sᗮ := by
    have h := S.sub_starProjection_mem_orthogonal (K g)
    rwa [hzero,sub_zero] at h
  have hmem (v : V) (hv : v∈oneDimConformingFESpace D roots p M) : K v∈S := by
    change K v∈(S : Set H)
    rw [show (S : Set H)=oneDimConformingFESpaceL2 D roots p M from oneDimConformingFESpaceL2Submodule_coe D roots p M]
    exact ⟨v,hv,rfl⟩
  have hH : ‖K g‖≤A*‖g‖ := by
    obtain ⟨v,hv,happ⟩ := happrox g
    let w : S := ⟨K v,hmem v hv⟩
    have hmin := Submodule.starProjection_minimal (U:=S) (K g)
    rw [hzero,sub_zero] at hmin
    rw [hmin]
    exact (ciInf_le (f:=fun w : S => ‖K g-w.val‖) ⟨0,by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩ w).trans happ
  let J : V →L[ℝ] ℝ := spatialGelfandPivotCLMInternal n₁ D.openDomain g.value.val
  change ‖J‖≤_
  apply J.opNorm_le_bound (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  intro z
  obtain ⟨v,hv,happ⟩ := happrox z
  have hz : inner ℝ (K g) (K v)=0 := by
    rw [real_inner_comm]
    exact (S.mem_orthogonal (K g)).mp horth (K v) (hmem v hv)
  have he : J z=inner ℝ (K g) (K z-K v) := by
    rw [inner_sub_right,hz,sub_zero]
    exact spatialGelfandPivotCLMInternal_apply_apply n₁ D.openDomain _ _
  rw [he]
  calc
    _ ≤ ‖K g‖*‖K z-K v‖ := norm_inner_le_norm _ _
    _ ≤ (A*‖g‖)*(A*‖z‖) := mul_le_mul hH happ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
