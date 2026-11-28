module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialFECellPolynomialLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralModalEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One physical common spatial overlay contains the fine solution on
every planar time slab. Its number of triangles and stiffness modes
are bounded linearly in the fine prism count. -/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- There are at most as many independent FE coefficients as there are
degree-p polynomials on all the individual physical triangles. -/
theorem PlaneNVBMeshV2.feFinrank_le_cells_internal (M : Mesh) (p : {q : ℕ // 1≤q}) :
    Module.finrank ℝ (planeNVBConformingFESubmoduleInternal p M)≤
      M.val.cells.toFinset.card*Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val) := by
  let S := planeNVBConformingFESubmoduleInternal p M
  let poly := MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val
  let node := M.val.leafNodes.get
  let C := fun j => (a.nodeTriangle (node j)).triangle.closedInterior
  let L (j : Fin M.val.leafNodes.length) := M.cellPolynomialLinear_internal p (node j) (List.get_mem _ _)
  let J := LinearMap.pi L
  have inj : Function.Injective J := by
    intro u v huv
    apply Subtype.ext
    apply (spatialH10SubmoduleLinearEquiv n₂ Ω).injective
    apply Subtype.ext
    apply Lp.ext
    let value (x : S) : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := x.val.value.val
    have cell (i) : ∀ᵐ x ∂volume.restrict (Ω : Set NVBPlane),x∈C i → value u x=value v x := by
      apply (ae_restrict_iff' (a.nodeTriangle (node i)).triangle.isClosed_closedInterior.measurableSet).mp
      have he : L i u=L i v := congrFun huv i
      exact Germ.coe_eq.mp ((M.cellPolynomialLinear_germ_internal p (node i) (List.get_mem _ _) u).symm.trans
        ((congrArg (heatCellPolynomialValueGermInternal n₂ Ω p (C i)) he).trans
          (M.cellPolynomialLinear_germ_internal p (node i) (List.get_mem _ _) v)))
    filter_upwards [ae_all_iff.mpr cell,ae_restrict_mem (μ:=volume) Ω.isOpen.measurableSet] with x h hΩ
    have cov : x∈⋃ z∈M.val.leafNodes,(a.nodeTriangle z).triangle.closedInterior :=
      M.val.leafNodes_closed_cells_cover.symm ▸ subset_closure hΩ
    obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp cov
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    exact h i hx
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans_eq ?_
  rw [M.physical_cells_card_eq_leafNodes_length,Module.finrank_pi_fintype]
  simp [poly]

/-- The common spatial space is built from the actual fine spatial
selections. Its basis works simultaneously for all slabs. -/
theorem PlaneNVBSpaceTimeMeshV2.exists_spectralForest_internal
    (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) :
    ∃ M : Mesh,(∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (F.spatial i) M) ∧
      M.val.cells.toFinset.card≤2*F.prismCount ∧ Module.finrank ℝ (planeNVBConformingFESubmoduleInternal p M)≤
        2*F.prismCount*Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val) := by
  let seed := F.spatial ⟨0,F.time.slabCount_pos⟩
  let nodes := fun (M : Mesh) (z : PlaneNVBNode r) => PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path
  let cost := fun M : Mesh => M.val.cells.toFinset.card
  have count (L : List Mesh) : cost (L.foldr PlaneNVBMeshV2.overlay seed)≤(L.map cost).sum+cost seed := by
    induction L with
    | nil => simp
    | cons m l ih =>
      exact (m.overlay_card_bounds_internal _).2.2.trans ((Nat.add_le_add_left ih _).trans_eq (by simp [Nat.add_assoc,cost]))
  have contain (L : List Mesh) (m : Mesh) (hm : m∈L) (z) : nodes m z → nodes (L.foldr PlaneNVBMeshV2.overlay seed) z := by
    induction L with
    | nil => simp at hm
    | cons c l ih =>
      intro hz
      apply ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr
      rcases List.mem_cons.mp hm with h|h
      · exact .inl (h ▸ hz)
      · exact .inr (ih h hz)
  let L := List.ofFn F.spatial
  let M := L.foldr PlaneNVBMeshV2.overlay seed
  have hsum : (∑ i,cost (F.spatial i))=F.prismCount := by simp only [prismCount,← Fin.sum_univ_def,cost]
  have hseed : cost seed≤F.prismCount := hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (cost (F.spatial i)))
    (Finset.mem_univ (⟨0,F.time.slabCount_pos⟩ : Fin F.time.slabCount))
  have hsize := count L
  change cost M≤((List.ofFn F.spatial).map cost).sum+cost seed at hsize
  rw [List.map_ofFn,List.sum_ofFn] at hsize
  change cost M≤(∑ i,cost (F.spatial i))+cost seed at hsize
  rw [hsum] at hsize
  have hc : cost M≤2*F.prismCount := by omega
  refine ⟨M,fun i => (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
    (contain L (F.spatial i) (List.mem_ofFn.mpr ⟨i,rfl⟩)),hc,?_⟩
  exact (M.feFinrank_le_cells_internal p).trans (Nat.mul_le_mul_right _ hc)

end SpaceTimeOptimality.Optimality
