module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPrismEndpointEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendantFaceSumInternal

/-! The total face energy of a fixed trial over actual fine subcells of one
parent on a fine time slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- The physical signed jump with its interior face taken from the faces
of a specified mesh cell. -/
@[expose] noncomputable def oneDimRadauCellFaceFieldInternal
    (P : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (i : Fin P.time.slabCount) (T : {v : SpatialInterval // v ∈ (P.spatial i).cells})
    (x : (P.spatial i).cellInteriorFaceCoordinates T) : Lp ℝ 2 (volume.restrict (P.time.slab i)) :=
  oneDimRadauFaceJumpOnSlabInternal domain roots tEnd P p k u i
    ⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ T x.val).mp x.property).1⟩

/-- On a fine time slab the face energies over all selected subcells are
bounded by those of the time-restricted parent face fields, with the same
two nonnegative weights. -/
theorem oneDimRadauDescendant_faceEnergy_le_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (j : Fin U.time.slabCount) (hI : U.time.slab j ⊆ P.time.slab i)
    (T : {c : SpatialInterval // c ∈ (P.spatial i).cells}) (D : Finset SpatialInterval)
    (hU : ∀ J : D, J.val ∈ (U.spatial j).cells)
    (hT : ∀ J : D, J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp hI
    let R := heatIocL2RestrictionInternal (Z := ℝ) ends.2 ends.1
    (∑ J : D, ∑ x, U.time.weightedEndpointEnergyInternal j k.val a b
      (oneDimRadauCellFaceFieldInternal U p k v j ⟨J.val,hU J⟩ x)) ≤
    ∑ x, U.time.weightedEndpointEnergyInternal j k.val a b
      (R (oneDimRadauCellFaceFieldInternal P p k u i T x)) := by
  classical
  intro ends R
  apply (P.spatial i).sum_descendant_face_le_internal (U.spatial j) T D hU hT
  · intro J x hx
    have h := oneDimRadauFaceJump_eq_restriction_internal p k href u v he i j hI
      ⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ _ _).mp x.property).1⟩
    simp only [dite_eq_right hx] at h
    unfold oneDimRadauCellFaceFieldInternal
    rw [h]
    change a * ‖(0 : Lp ℝ 2 (volume.restrict (U.time.slab j)))‖^2 +
      (b-a) * ‖(U.time.endpointComplementProjection j k.val ℝ) 0‖^2 = 0
    rw [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,add_zero]
  · intro J x hx
    have h := oneDimRadauFaceJump_eq_restriction_internal p k href u v he i j hI
      ⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ _ _).mp x.property).1⟩
    simp only [dite_eq_left hx] at h
    unfold oneDimRadauCellFaceFieldInternal
    rw [h]
  · intro x
    simpa only [TimePartition.weightedEndpointEnergyInternal,zero_mul,sub_self,add_zero]
      using U.time.weightedEndpointEnergy_mono_internal j k.val
        (R (oneDimRadauCellFaceFieldInternal P p k u i T x)) ha hb

end SpaceTimeOptimality.Optimality
