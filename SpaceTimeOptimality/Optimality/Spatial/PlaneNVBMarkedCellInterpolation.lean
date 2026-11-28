module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedVertexCompatibility
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedNodalInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleLagrangeInterpolation

/-! Shared nodal values and cell polynomials of the marked spatial interpolant. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

private def incident (z : NVBPlane) (t : PlaneNVBNode r) : Prop :=
  t ∈ M.val.leafNodes ∧ z ∈ (a.nodeTriangle t).triangle.closedInterior

/-- For an interior node choose a marked incident triangle whenever possible,
and any incident triangle otherwise. All boundary nodal values are zero. -/
noncomputable def markedNodalValue (marked : Finset (PlaneNVBNode r)) (p : ℕ) (z : NVBPlane) :
    SpatialL2 n₂ Ω →L[ℝ] ℝ := by
  classical
  exact if z ∈ frontier (Ω : Set NVBPlane) then 0
    else if hm : ∃ t, t ∈ marked ∧ M.incident z t then
      M.cellProjectedNodalValue hm.choose hm.choose_spec.2.1 p z
    else if hi : ∃ t, M.incident z t then
      M.cellProjectedNodalValue hi.choose hi.choose_spec.1 p z
    else 0

theorem markedNodalValue_boundary (marked : Finset (PlaneNVBNode r)) (p : ℕ) (z : NVBPlane)
    (hz : z ∈ frontier (Ω : Set NVBPlane)) : M.markedNodalValue marked p z=0 := by
  simp [markedNodalValue,hz]

/-- At any nonboundary point of a leaf the assembled nodal functional is one
of the physical volume-projected functionals on an incident leaf. -/
theorem exists_markedNodalValue_owner (marked : Finset (PlaneNVBNode r)) (p : ℕ)
    (z : NVBPlane) (boundary : z ∉ frontier (Ω : Set NVBPlane))
    (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (hz : z ∈ (a.nodeTriangle t).triangle.closedInterior) :
    ∃ i : Fin M.val.leafNodes.length, z ∈ (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior ∧
      M.markedNodalValue marked p z = M.cellProjectedNodalValue _ (List.get_mem _ i) p z := by
  classical
  have equal {b c : PlaneNVBNode r} (hb : b ∈ M.val.leafNodes) (hc : c ∈ M.val.leafNodes)
      (eq : b = c) : M.cellProjectedNodalValue b hb p z = M.cellProjectedNodalValue c hc p z := by
    subst c
    rfl
  have hi : ∃ k,M.incident z k := ⟨t,ht,hz⟩
  rw [markedNodalValue,ite_eq_right boundary]
  by_cases hm : ∃ k,k∈marked ∧ M.incident z k
  · rw [dite_eq_left hm]
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hm.choose_spec.2.1
    exact ⟨i,eq.symm ▸ hm.choose_spec.2.2,equal _ _ eq.symm⟩
  · rw [dite_eq_right hm,dite_eq_left hi]
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hi.choose_spec.1
    exact ⟨i,eq.symm ▸ hi.choose_spec.2,equal _ _ eq.symm⟩

/-- Local representatives on marked cells determine the shared nodal functional
at every point of the cell, including contact at a single vertex. -/
theorem markedNodalValue_eq [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (marked : Finset (PlaneNVBNode r)) (p : ℕ) (u : SpatialH10 n₂ Ω)
    (poly : ∀ t ∈ M.val.leafNodes, t ∈ marked → ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
        =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior]
          fun x => MvPolynomial.eval (fun j => x j) q.val)
    (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (hm : t ∈ marked)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p)
    (hq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior] fun x => MvPolynomial.eval (fun j => x j) q.val)
    (z : NVBPlane) (hz : z ∈ (a.nodeTriangle t).triangle.closedInterior) :
    M.markedNodalValue marked p z u.value.val = MvPolynomial.eval (fun j => z j) q.val := by
  classical
  by_cases boundary : z ∈ frontier (Ω : Set NVBPlane)
  · simpa [markedNodalValue,boundary] using
      (M.cell_polynomial_eq_zero_at_boundary_point u t ht q.val z hq hz boundary).symm
  · have h : ∃ k, k ∈ marked ∧ M.incident z k := ⟨t,hm,ht,hz⟩
    obtain ⟨q',hq'⟩ := poly h.choose h.choose_spec.2.1 h.choose_spec.1
    rw [markedNodalValue,ite_eq_right boundary,dite_eq_left h,
      M.cellProjectedNodalValue_eq_of_ae _ _ p z u.value.val q' hq']
    exact M.cell_polynomials_eq_at_common_point u h.choose t h.choose_spec.2.1 ht
      q'.val q.val z hq' hq h.choose_spec.2.2 hz

/-- The physical polynomial on one triangle assembled from the single shared
value at each Lagrange node. -/
@[expose] noncomputable def markedCellPolynomial (marked : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0<p)
    (t : PlaneNVBNode r) : SpatialL2 n₂ Ω →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ p :=
  ((a.nodeTriangle t).interpolateLattice hp).toLinearMap.comp
    (LinearMap.pi fun b => (M.markedNodalValue marked p ((a.nodeTriangle t).latticePoint b)).toLinearMap)

/-- The assembled cell polynomial exactly reproduces the representative on every
marked triangle, for every positive spatial degree. -/
theorem markedCellPolynomial_eq [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (marked : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0 < p) (u : SpatialH10 n₂ Ω)
    (poly : ∀ t ∈ M.val.leafNodes, t ∈ marked → ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
        =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior]
          fun x => MvPolynomial.eval (fun j => x j) q.val)
    (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (hm : t ∈ marked)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p)
    (hq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior] fun x => MvPolynomial.eval (fun j => x j) q.val) :
    M.markedCellPolynomial marked hp t u.value.val = q := by
  let B := a.nodeTriangle t
  change B.interpolateLattice hp (fun b => M.markedNodalValue marked p (B.latticePoint b) u.value.val) = q
  have eq (b) := M.markedNodalValue_eq marked p u poly t ht hm q hq (B.latticePoint b) (B.latticePoint_mem hp b)
  simp_rw [eq]
  exact B.interpolateLattice_polynomial hp q

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
