module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCorePolynomialInternal

/-! Source endpoint choices and reduced-space membership of the bulk
and corrected slab polynomials used in the spatial transfer. -/

public section

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
local notation "V" => SpatialH10 n₁ D.openDomain

private theorem join_self (M : OneDimForestMesh D roots) : M.treeJoin M=M :=
  OneDimForestMesh.refines_antisymm (OneDimForestMesh.refines_treeJoin_least M.refines_refl M.refines_refl) (M.refines_treeJoin_left M)

/-- At the initial and final physical cuts the endpoint projection
space is exactly the active slab core. In particular the last corrected
value is the uncorrected bulk value, as prescribed in the source. -/
theorem OneDimSpaceTimeMesh.dirichletEndpointCore_clamped_internal (M : OneDimSpaceTimeMesh D roots T)
    (i : Fin M.time.slabCount) :
    (i.val=0 → M.dirichletEndpointCoreInternal i false=M.spatial i) ∧
    (i.val+1=M.time.slabCount → M.dirichletEndpointCoreInternal i true=M.spatial i) := by
  have hp {n : ℕ} (j : Fin n) (h : j.val=0) : overlayPrevIndex j=j := by
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      have he : j=0 := Fin.ext h
      simp [he,overlayPrevIndex]
  have hn {n : ℕ} (j : Fin n) (h : j.val+1=n) : overlayNextIndex j=j := by
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      have he : j=Fin.last n := Fin.ext (Nat.succ.inj h)
      simp [he,overlayNextIndex]
  constructor
  · intro h
    change (M.spatial (overlayPrevIndex i)).treeJoin (M.spatial i)=_
    rw [hp i h,join_self]
  · intro h
    change (M.spatial i).treeJoin (M.spatial (overlayNextIndex i))=_
    rw [hn i h,join_self]

/-- The shared right-endpoint join refines into the actual reduced
mesh, including on the final slab. -/
theorem OneDimSpaceTimeMesh.dirichletRightEndpoint_refines_reduced_internal (M : OneDimSpaceTimeMesh D roots T)
    (i : Fin M.time.slabCount) : (M.dirichletEndpointCoreInternal i true).Refines (M.neighborOverlayInternal.reducedSpatial i) := by
  let : Fact (Bornology.IsBounded (D.openDomain : Set X₁)) := ⟨D.openDomain_isBounded⟩
  have hself := (M.dirichletEndpointCore_refinements_internal i true).2
  by_cases h : i.val+1<M.time.slabCount
  · let j : Fin M.time.slabCount := ⟨i.val+1,h⟩
    have he : i.succ=j.castSucc := Fin.ext rfl
    have hnext := (M.dirichletEndpointCore_refinements_internal j false).2
    rw [← M.dirichletEndpointCore_matching_internal he] at hnext
    rw [M.neighborOverlayInternal.reducedSpatial_of_successor i h]
    exact OneDimForestMesh.refines_treeMeet_greatest hself hnext
  · rwa [M.neighborOverlayInternal.reducedSpatial_of_final i h]

/-- Both slab polynomials in the source perturbation calculation take
their right endpoint in the true reduced FE space. -/
theorem OneDimSpaceTimeMesh.dirichletCorrectedPolynomial_right_reduced_internal
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimSpaceTimeMesh D roots T) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2≤q})
    (i : Fin M.time.slabCount) (W : PolynomialModule ℝ V) (hW : ∀ n,k.val<n → W.coeff n=0) :
    let t := M.time.cut i.succ
    let S := oneDimConformingFESpace D roots p (M.neighborOverlayInternal.reducedSpatial i)
    PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i W)∈S ∧
      oneDimSpatialH10Projection D roots p (M.spatial i) (PolynomialModule.eval t W)∈S := by
  intro t S
  constructor
  · rw [(M.dirichletCorrectedPolynomial_spec_internal p k i W hW).2.2.1]
    apply oneDimConformingFESpace_subset_of_refines p (M.dirichletRightEndpoint_refines_reduced_internal i)
    exact ((oneDimSpatialH10Projection_iff D roots p (M.dirichletEndpointCoreInternal i true) _ _).mpr rfl).1
  · apply oneDimConformingFESpace_subset_of_refines p (M.refines_neighborOverlay_reducedSpatial i)
    exact ((oneDimSpatialH10Projection_iff D roots p (M.spatial i) _ _).mpr rfl).1

end SpaceTimeOptimality.Optimality
