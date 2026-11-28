module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimQuasiOrthogonalityOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionGradedInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal
import all SpaceTimeOptimality.Optimality.Spatial.OneDimFEFiniteSpan
import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal

/-! The single graded physical spatial forest used for the spectral
argument and a uniform bound on the dimension of its actual FE space. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

/-- At most one generator per physical leaf and per scalar coefficient. -/
theorem oneDimFEIndicatorGenerators_card_le (D : SpatialInterval) (roots : {m : ℕ // 0<m})
    (p : {q : ℕ // 1≤q}) (M : OneDimForestMesh D roots) :
    (oneDimFEIndicatorGenerators D roots p M).card≤M.cells.length*(p.val+1) := by
  classical
  unfold oneDimFEIndicatorGenerators
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ M.cells.toFinset,(p.val+1) := Finset.sum_le_sum (fun _ _ =>
      Finset.card_image_le.trans (by simp))
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)


variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}

/-- Graded refinement of every active spatial mesh on the fine path. -/
theorem OneDimSpaceTimeMesh.exists_gradedSpectralForest_internal (F : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1≤q}) :
    ∃ M : OneDimForestMesh D roots, M.IsTwoToOneGraded ∧ (∀ i,(F.spatial i).Refines M) ∧
      M.cells.length≤6*F.prismCount ∧ Module.finrank ℝ (oneDimConformingFESpaceSubmodule D roots p M)≤
        6*(p.val+1)*F.prismCount := by
  let seed := F.spatial ⟨0,F.time.slabCount_pos⟩
  have count (xs : List (OneDimForestMesh D roots)) :
      (xs.foldr OneDimForestMesh.treeJoin seed).cells.length≤(xs.map (fun m => m.cells.length)).sum+seed.cells.length := by
    induction xs with
    | nil => simp
    | cons m xs ih =>
      exact ((m.cells_length_treeJoin_le _).trans (Nat.add_le_add_left ih _)).trans_eq (by simp [Nat.add_assoc])
  let A := F.quasiOrthogonalityOverlayInternal
  have hpcount : (∑ i,(F.spatial i).cells.length) = F.prismCount := by
    simp only [OneDimSpaceTimeMesh.prismCount,← Fin.sum_univ_def]
  have hseed : seed.cells.length≤F.prismCount := hpcount ▸ Finset.single_le_sum
    (fun i _ => Nat.zero_le (F.spatial i).cells.length) (Finset.mem_univ (⟨0,F.time.slabCount_pos⟩ : Fin F.time.slabCount))
  have ha : A.cells.length≤2*F.prismCount := by
    have h := count (List.ofFn F.spatial)
    rw [List.map_ofFn,List.sum_ofFn] at h
    change A.cells.length≤(∑ i,(F.spatial i).cells.length)+seed.cells.length at h
    rw [hpcount] at h
    omega
  obtain ⟨M,hM,hgr,hsize⟩ := A.exists_gradedCompletion_physical_internal
  have hc : M.cells.length≤6*F.prismCount := by omega
  refine ⟨M,hgr,fun i => OneDimForestMesh.refines_trans
    (((F.quasiOrthogonalityOverlay_refines_iff_internal A).mp A.refines_refl) i) hM,hc,?_⟩
  let W := oneDimConformingFESpaceSubmodule D roots p M
  let P := oneDimConformingFESpaceL2Submodule D roots p M
  let B := oneDimFEIndicatorGenerators D roots p M
  let S := Submodule.span ℝ (B : Set (SpatialL2 ⟨1,Nat.zero_lt_one⟩ D.openDomain))
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ B.finite_toSet
  letI : FiniteDimensional ℝ P := oneDimConformingFESpaceL2Submodule_finiteDimensional D roots p M
  letI : Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨D.openDomain_isBounded⟩
  let K := spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ D.openDomain
  let J : W →ₗ[ℝ] P := (K.toLinearMap.comp W.subtype).codRestrict P (fun x => by
    change K x.val∈(P:Set _)
    rw [oneDimConformingFESpaceL2Submodule_coe]
    exact ⟨x.val,oneDimConformingFESpaceSubmodule_coe D roots p M ▸ x.property,rfl⟩)
  have hJ : Function.Injective J := by
    intro x y he
    have e : K x.val=K y.val := congrArg (fun v : P => v.val) he
    exact Subtype.ext (spatialH10ValueContinuousInternal_injective _ _ e)
  calc
    Module.finrank ℝ W ≤ Module.finrank ℝ P := LinearMap.finrank_le_finrank_of_injective hJ
    _ ≤ Module.finrank ℝ S := Submodule.finrank_mono (oneDimConformingFESpaceL2Submodule_le_indicator_span D roots p M)
    _ ≤ B.card := finrank_span_finset_le_card B
    _ ≤ M.cells.length*(p.val+1) := oneDimFEIndicatorGenerators_card_le D roots p M
    _ ≤ (6*F.prismCount)*(p.val+1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ac_rfl

end SpaceTimeOptimality.Optimality
