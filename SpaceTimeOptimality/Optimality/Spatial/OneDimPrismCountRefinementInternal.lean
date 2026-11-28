module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimAdmissibleComparisonMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCount
import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementPropertiesInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The initial-budget argument of Theorem 3.1 uses monotonicity of the physical
prism count under admissible refinement. Here the comparison meshes are the
one-dimensional midpoint forests, including ungraded spatial partitions. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
  {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
  {P Q : OneDimSpaceTimeMesh domain rootCount tEnd}

/-- A mesh reachable by space and time subdivisions has at least as many
physical prisms as its starting mesh. -/
theorem prismCount_le_of_reachable (h : P.Reachable k Q) :
    P.prismCount ≤ Q.prismCount := by
  classical
  obtain ⟨_, hparent⟩ := reachable_initial_slab_refinement k P Q h
  choose parent hsub href using hparent
  have hsurj : Function.Surjective parent := by
    intro i
    obtain ⟨x, hx⟩ := P.time.slab_nonempty i
    have hx' : x ∈ ⋃ q, Q.time.slab q := by
      rw [Q.time.iUnion_slab_eq_Ioc, ← P.time.iUnion_slab_eq_Ioc]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx'
    refine ⟨q, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (P.time.slabs_disjoint _ _ hne) (hsub q hq) hx
  choose child hchild using hsurj
  have hinj : Function.Injective child := Function.LeftInverse.injective hchild
  have hcost i : (P.spatial i).cells.length ≤ (Q.spatial (child i)).cells.length := by
    have hr := href (child i)
    rw [hchild] at hr
    exact OneDimForestMesh.cells_length_le_of_refines hr
  unfold prismCount
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  calc
    _ ≤ ∑ i, (Q.spatial (child i)).cells.length := Finset.sum_le_sum fun i _ => hcost i
    _ = ∑ q ∈ Finset.univ.image child, (Q.spatial q).cells.length :=
      by rw [Finset.sum_image hinj.injOn]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- A nonempty initial partition and forest give a positive prism count. -/
theorem prismCount_pos (P : OneDimSpaceTimeMesh domain rootCount tEnd) :
    0 < P.prismCount := by
  classical
  let i : Fin P.time.slabCount := ⟨0, P.time.slabCount_pos⟩
  have hpos := rootCount.property.trans_le (P.spatial i).rootCount_le_cells_length
  unfold prismCount
  rw [← Fin.sum_univ_def]
  exact hpos.trans_le (Finset.single_le_sum (f := fun j => (P.spatial j).cells.length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The initial or first successful budget has empty comparison class whenever
the accepted count is strictly smaller than the comparison multiple of the
initial count. This applies with ungraded one-dimensional competitors. -/
theorem comparison_set_eq_empty_of_lt_initial_budget
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : (N : ℝ) < C * P.prismCount) :
    {q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL P |
      C * (q.val.prismCount : ℝ) ≤ N} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hsize : (P.prismCount : ℝ) ≤ q.val.prismCount := by
    exact_mod_cast prismCount_le_of_reachable q.property.1
  exact (not_le_of_gt (hN.trans_le (mul_le_mul_of_nonneg_left hsize hC))) hq

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
