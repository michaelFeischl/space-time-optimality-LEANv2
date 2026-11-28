module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOwnerUniqueInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDirectedFacetIndex
public import Mathlib.Data.Fintype.BigOperators

/-! Directed physical interior facet incidence, reversal, and the
maximum number of two-cell contributions to a leaf. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a)

/-- The dependent incidence sum is exactly the nested owner, local
facet and physical neighbor sum used in the estimator. -/
theorem directedFacet_sum_eq_nested_internal (f : M.directedFacetIndexInternal→ℝ) :
    (∑ e,f e) = ∑ n,∑ i : Fin 3,∑ k : M.facetNeighborsInternal n i,f ⟨n,i,k⟩ := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]

/-- Exchange the two owners and their matching physical facets. -/
noncomputable def directedFacetReverseInternal : M.directedFacetIndexInternal → M.directedFacetIndexInternal := by
  rintro ⟨n,i,⟨⟨m,j⟩,hk⟩⟩
  have h := (M.facetNeighbors_mem_internal n i (m,j)).mp hk
  exact ⟨m,j,⟨(n,i),(M.facetNeighbors_mem_internal m j (n,i)).mpr ⟨h.1.symm,h.2.symm⟩⟩⟩

theorem directedFacetReverse_involutive_internal : Function.Involutive M.directedFacetReverseInternal := by
  rintro ⟨n,i,⟨⟨m,j⟩,hk⟩⟩
  rfl

/-- In the manuscript's directed sum each leaf occurs at most three
times as first owner and at most three times as second owner. -/
theorem directedFacet_charge_le_six_internal (w : Fin M.val.leafNodes.length→ℝ) (hw : ∀ m,0≤w m) :
    (∑ e : M.directedFacetIndexInternal,(w e.1+w e.2.2.val.1)) ≤ 6*∑ m,w m := by
  classical
  let rev := Function.Involutive.toPerm M.directedFacetReverseInternal M.directedFacetReverse_involutive_internal
  have swap : (∑ e : M.directedFacetIndexInternal,w e.2.2.val.1)=∑ e : M.directedFacetIndexInternal,w e.1 :=
    Equiv.sum_comp rev (fun e : M.directedFacetIndexInternal => w e.1)
  have localSum (n : Fin M.val.leafNodes.length) (i : Fin 3) :
      (∑ _ : M.facetNeighborsInternal n i,w n) ≤ w n := by
    have hcard := M.facetNeighbors_card_le_one_internal n i
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,one_mul] using
      (show ((M.facetNeighborsInternal n i).card:ℝ)*w n ≤ 1*w n from
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw n))
  have owners : (∑ e : M.directedFacetIndexInternal,w e.1)≤3*∑ m,w m := by
    rw [M.directedFacet_sum_eq_nested_internal]
    calc
      _ ≤ ∑ n : Fin M.val.leafNodes.length,∑ _ : Fin 3,w n :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ => localSum n i
      _ = _ := by simp [Finset.mul_sum,nsmul_eq_mul]
  rw [Finset.sum_add_distrib,swap]
  linarith only [owners]

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
