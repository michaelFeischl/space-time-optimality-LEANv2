module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedCellBoundary
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBClosedCoverLipschitz
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientPolynomialInternal

/-! Global continuous Dirichlet representatives of the marked interpolation map. -/

public section

open Set MeasureTheory TopologicalSpace Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

/-- A physical representative of the assembled polynomial interpolant, extended
by zero outside the mesh. -/
noncomputable def markedPolynomialField (S : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0<p) :
    SpatialL2 n₂ Ω →ₗ[ℝ] (NVBPlane → ℝ) := by
  classical
  exact LinearMap.pi fun x => if h : ∃ t ∈ M.val.leafNodes, x ∈ (a.nodeTriangle t).triangle.closedInterior then
    (((MvPolynomial.aeval (fun j => x j)).toLinearMap).comp (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p).subtype).comp
      (M.markedCellPolynomial S hp h.choose)
  else 0

theorem markedPolynomialField_eq_on_cell (S : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0<p)
    (u : SpatialL2 n₂ Ω) (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (x : NVBPlane)
    (hx : x ∈ (a.nodeTriangle t).triangle.closedInterior) :
    M.markedPolynomialField S hp u x =
      MvPolynomial.eval (fun j => x j) (M.markedCellPolynomial S hp t u).val := by
  classical
  have h : ∃ k ∈ M.val.leafNodes, x ∈ (a.nodeTriangle k).triangle.closedInterior := ⟨t,ht,hx⟩
  simp only [markedPolynomialField,LinearMap.pi_apply,dite_eq_left h,LinearMap.comp_apply]
  exact M.markedCellPolynomial_eqOn_intersection S hp u h.choose t h.choose_spec.1 ht ⟨h.choose_spec.2,hx⟩

theorem markedPolynomialField_zero_exterior (S : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0<p)
    (u : SpatialL2 n₂ Ω) : EqOn (M.markedPolynomialField S hp u) 0 (Ω : Set NVBPlane)ᶜ := by
  classical
  intro x hx
  by_cases h : ∃ k ∈ M.val.leafNodes, x ∈ (a.nodeTriangle k).triangle.closedInterior
  · obtain ⟨k,hk,hit⟩ := h
    obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hk
    have hcl : x ∈ closure (Ω : Set NVBPlane) := by
      rw [← M.val.leafNodes_closed_cells_cover]
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨List.get_mem _ n,hit⟩⟩
    rw [M.markedPolynomialField_eq_on_cell S hp u _ (List.get_mem _ n) x hit]
    exact M.markedCellPolynomial_eq_zero_on_frontier S hp u n x hit
      (Ω.isOpen.frontier_eq ▸ (show x ∈ closure (Ω : Set NVBPlane) \ (Ω : Set NVBPlane) from ⟨hcl,hx⟩))
  · simp [markedPolynomialField,h]

/-- A global Lipschitz bound for each assembled interpolant on its fixed mesh. -/
theorem markedPolynomialField_lipschitz (S : Finset (PlaneNVBNode r)) {p : ℕ} (hp : 0<p)
    (u : SpatialL2 n₂ Ω) : ∃ C : NNReal, LipschitzWith C (M.markedPolynomialField S hp u) := by
  classical
  let B (i : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get i)
  let K (i) := (B i).triangle.closedInterior
  let f := M.markedPolynomialField S hp u
  have cell (i) : ∃ C : NNReal, LipschitzOnWith C f (K i) := by
    let q := M.markedCellPolynomial S hp (M.val.leafNodes.get i) u
    have smooth := TwoDimNVBTriangle.cellBubble_eval_smooth_internal q.val
    have cv : Convex ℝ (K i) := by change Convex ℝ (B i).triangle.closedInterior; rw [←(B i).triangle.convexHull_eq_closedInterior]; exact convex_convexHull ..
    obtain ⟨C,h⟩ := smooth.contDiffOn.exists_lipschitzOnWith (by simp) cv (B i).triangle.isCompact_closedInterior
    refine ⟨C,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [show f x=_ from M.markedPolynomialField_eq_on_cell S hp u _ (List.get_mem _ i) x hx,
      show f y=_ from M.markedPolynomialField_eq_on_cell S hp u _ (List.get_mem _ i) y hy]
    exact h.dist_le_mul _ hx _ hy
  choose C good using cell
  let H := ∑ i,C i
  let cover : Option (Fin M.val.leafNodes.length) → Set NVBPlane := fun i => i.elim (Ω : Set NVBPlane)ᶜ K
  refine ⟨H,plane_lipschitz_of_finite_closed_cover cover ?_ ?_ H f ?_⟩
  · rintro (_|i)
    · exact Ω.isOpen.isClosed_compl
    · exact (B i).triangle.isClosed_closedInterior
  · intro x
    by_cases h : x ∈ (Ω : Set NVBPlane)
    · have cl := subset_closure h
      rw [←M.val.leafNodes_closed_cells_cover] at cl
      obtain ⟨t,ht,hx⟩ := (by simpa only [mem_iUnion,exists_prop] using cl :
        ∃ t ∈ M.val.leafNodes,x ∈ (a.nodeTriangle t).triangle.closedInterior)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨some i,hx⟩
    · exact ⟨none,h⟩
  · rintro (_|i)
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [show f x = 0 from M.markedPolynomialField_zero_exterior S hp u hx,
        show f y = 0 from M.markedPolynomialField_zero_exterior S hp u hy,dist_self]
      exact mul_nonneg H.property dist_nonneg
    · exact (good i).weaken (Finset.single_le_sum (fun j _ => (show 0≤C j from bot_le)) (Finset.mem_univ i))

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
