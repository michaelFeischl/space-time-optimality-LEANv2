module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRefinedFaceEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSubcellTimeEnergyPartitionInternal

/-! Physical descendant sums for one coarse cell and one contained time slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- With common length weights the projected and raw energies are both
additive under the actual physical subcell partition. -/
theorem oneDimWeightedEndpointEnergy_subcell_sum_internal
    {M N : OneDimForestMesh domain roots} (href : M.Refines N)
    (T : {c : SpatialInterval // c ∈ M.cells}) (Q : TimePartition tEnd) (j : Fin Q.slabCount)
    (k : ℕ) (a b : ℝ) (g : Lp (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2 (volume.restrict (Q.slab j))) :
    let D := oneDimCellDescendantsInternal N T.val
    let R := fun J : D => oneDimSubcellL2RestrictionInternal T.val J.val
      (oneDimCellDescendants_subset_internal N T.val J.val J.property)
    (∑ J : D, Q.weightedEndpointEnergyInternal j k a b ((R J).compLp g)) =
      Q.weightedEndpointEnergyInternal j k a b g := by
  intro D R
  let E := Q.endpointComplementProjection j k (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell))
  have hraw := oneDimSubcellTimeL2_energy_partition_internal href T (Q.cut j.castSucc) (Q.cut j.succ)
    (Q.cut_strictMono j.castSucc_lt_succ) g
  have hproj := oneDimSubcellTimeL2_energy_partition_internal href T (Q.cut j.castSucc) (Q.cut j.succ)
    (Q.cut_strictMono j.castSucc_lt_succ) (E g)
  have hc (J : D) : Q.endpointComplementProjection j k _ ((R J).compLp g) = (R J).compLp (E g) :=
    oneDimSubcell_endpointComplementProjection_commutes_internal T.val J.val _ _ _ (Q.cut_strictMono j.castSucc_lt_succ) k g
  simp only [TimePartition.weightedEndpointEnergyInternal,hc,Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg₂ (· + ·) (congrArg (a * ·) hraw.symm) (congrArg ((b-a) * ·) hproj.symm)

variable {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- On a contained time slab, sum the actual fine spatial indicators of
a fixed trial over all descendants of the given coarse cell. The two
upper bounds are for the physical fine and reduced diameters. -/
theorem oneDimRadauSpatialIndicatorSq_descendant_slab_le_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (j : Fin U.time.slabCount) (hI : U.time.slab j ⊆ P.time.slab i)
    (T : {c : SpatialInterval // c ∈ (P.spatial i).cells})
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsize : ∀ J : {c : SpatialInterval // c ∈ (U.spatial j).cells},
      J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell →
      J.val.right-J.val.left ≤ a ∧
        (U.reducedCellInternal j J).val.right-(U.reducedCellInternal j J).val.left ≤ b) :
    let D := oneDimCellDescendantsInternal (U.spatial j) T.val
    let child := fun J : D => (⟨J.val,((mem_oneDimCellDescendantsInternal _ _ _).mp J.property).1⟩ :
      {c : SpatialInterval // c ∈ (U.spatial j).cells})
    let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp hI
    let G := heatIocL2RestrictionInternal ends.2 ends.1
      (oneDimRadauPrismResidualInternal domain roots tEnd P p k u i T f)
    (∑ J : D, (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v j (child J) f).val) ≤
      U.time.weightedEndpointEnergyInternal j k.val (a^2) (b^2) G +
      ∑ x, U.time.weightedEndpointEnergyInternal j k.val a b
        (heatIocL2RestrictionInternal ends.2 ends.1 (oneDimRadauCellFaceFieldInternal P p k u i T x)) := by
  classical
  intro D child ends G
  let hsub := fun J : D => oneDimCellDescendants_subset_internal (U.spatial j) T.val J.val J.property
  let R := fun J : D => oneDimSubcellL2RestrictionInternal T.val J.val (hsub J)
  let V := fun J : D => U.time.weightedEndpointEnergyInternal j k.val (a^2) (b^2) ((R J).compLp G)
  let F := fun J : D => ∑ x, U.time.weightedEndpointEnergyInternal j k.val a b
    (oneDimRadauCellFaceFieldInternal U p k v j (child J) x)
  have hlocal (J : D) :
      (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v j (child J) f).val ≤ V J + F J := by
    rw [oneDimRadauSpatialIndicatorSq_eq_weighted_internal]
    obtain ⟨hf,hr⟩ := hsize (child J) (hsub J)
    have hres := oneDimRadauPrismResidual_eq_restriction_internal p k href u v he i j hI T (child J) (hsub J) f
    apply add_le_add
    · rw [hres]
      exact U.time.weightedEndpointEnergy_mono_internal j k.val _ (pow_le_pow_left₀
        (sub_nonneg.mpr (child J).val.left_lt_right.le) hf 2) (pow_le_pow_left₀
        (sub_nonneg.mpr (U.reducedCellInternal j (child J)).val.left_lt_right.le) hr 2)
    · exact Finset.sum_le_sum fun x _ => U.time.weightedEndpointEnergy_mono_internal j k.val _ hf hr
  have hvol := oneDimWeightedEndpointEnergy_subcell_sum_internal
    (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k href j i hI).1 T U.time j k.val (a^2) (b^2) G
  have hface := oneDimRadauDescendant_faceEnergy_le_internal p k href u v he i j hI T D (fun J => (child J).property) hsub ha hb
  exact (Finset.sum_le_sum (fun J _ => hlocal J)).trans
    ((Finset.sum_add_distrib (f := V) (g := F)).le.trans (add_le_add hvol.le hface))

end SpaceTimeOptimality.Optimality
