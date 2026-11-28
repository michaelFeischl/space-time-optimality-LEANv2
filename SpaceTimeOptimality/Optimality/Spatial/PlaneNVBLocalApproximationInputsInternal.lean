module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralModesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellIntegratedBestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! The planar geometric and best-approximation statements used by the
Dirichlet localization citation, with the uniform constants outside the
mesh and target functions. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

/-- Each pair of triangles incident to the same physical mesh vertex is
connected through full edges incident to that vertex. -/
def PlaneNVBMeshV2.localVertexStarsConnectedInternal (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : Prop :=
  ∀ z : NVBPlane,
    let vertex := fun i : Fin M.val.leafNodes.length => (a.nodeTriangle (M.val.leafNodes.get i)).triangle
    let star := {i : Fin M.val.leafNodes.length // z∈Set.range (vertex i).points}
    ∀ i j : star,Relation.ReflTransGen (fun (u v : star) =>
      ∃ d e : Fin 3,(v.val,e)∈M.facetNeighborsInternal u.val d ∧
        z∈Set.range ((vertex u.val).faceOpposite d).points) i j

/-- The planar specialization of the cited connectivity property for interior
vertices and boundary vertices with local Lipschitz graphs. The initial triangulation has the Lipschitz boundary charts and exact coverage. -/
def PlaneNVBLocalLipschitzStarsInternal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) : Prop :=
  ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,M.localVertexStarsConnectedInternal

variable [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- Sum of squared best gradient errors for one physical energy-space
function, using one scalar degree-p polynomial on each triangle. -/
noncomputable def PlaneNVBMeshV2.localGradientErrorSqInternal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (v : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : ℝ :=
  ∑ l : Fin M.val.leafNodes.length,
    let n := M.val.leafNodes.get l
    let g := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
      (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω v)
    ‖g-(a.nodeTriangle n).searchGradientProjectorInternal p.val g‖^2

/-- Squared homogeneous-Dirichlet case of Veeser's Corollary 1 on one
fixed forest, in the equivalent planar diameter-squared/area convention.
This is the external localization input, uniform before meshes and data. -/
def PlaneNVBLocalVeeserFamilyInternal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {q : ℕ // 1≤q}) : Prop :=
  ∀ σ : ℝ,1≤σ → ∃ L : ℝ,1≤L ∧ ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
    (∀ l : Fin M.val.leafNodes.length,
      let K := (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior
      Metric.diam K^2≤σ*volume.real K) →
    M.localVertexStarsConnectedInternal →
    ∀ z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,
      (Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _))^2≤
        L*M.localGradientErrorSqInternal p z

/-- Bound for the ordinary scalar L² projector at precisely this spatial
mesh, measured in the H¹₀ gradient norm. -/
def PlaneNVBMeshV2.localMassProjectorStableInternal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (C : ℝ) : Prop :=
  ∀ v : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,‖M.massProjectorInternal p v‖≤C*‖v‖

theorem planeNVBLocalVeeser_uniform_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (hc : PlaneNVBLocalLipschitzStarsInternal a) (hl : PlaneNVBLocalVeeserFamilyInternal a p) :
    ∃ L : ℝ,1≤L ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      (Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _))^2≤L*M.localGradientErrorSqInternal p z := by
  obtain ⟨σ,hσ,hshape⟩ := a.exists_uniform_diam_area_internal
  obtain ⟨L,hL,h⟩ := hl σ hσ
  exact ⟨L,hL,fun M => h M (fun l => (hshape (M.val.leafNodes.get l)).2) (hc M)⟩

end SpaceTimeOptimality.Optimality
