module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialRefinementWeights
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualTimeRestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSameEndpointSpaceRestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointProjectionFinalChildInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetEnergyTransferInternal

/-! Restriction of a fixed finite-element cell residual with its original load
to a descendant time slab and to its physical subtriangles. -/

public section
open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem residual_last_child {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) {a b c d : ℝ} (hab : a<b) (hcd : c<d) (hac : a≤c) (hdb : d≤b)
    (last : d=b) (k : ℕ) (g : Lp X 2 (volume.restrict (Ioc a b))) :
    let R := heatIocL2RestrictionInternal (Z := X) hac hdb
    let E := heatEndpointComplementProjection X a b hab k
    let F := heatEndpointComplementProjection Y c d hcd k
    ‖F (A.compLp (R g))‖ ≤ ‖A.compLp (R (E g))‖ := by
  subst d
  intro R E F
  have eq := (heatEndpointComplementProjection_finalChild_internal hac hcd k g).1
  have move (v : Lp X 2 (volume.restrict (Ioc c b))) :=
    heatEndpointComplementProjection_compLp_internal A c b hcd k v
  calc
    ‖F (A.compLp (R g))‖ = ‖F (A.compLp (R (E g)))‖ := by
      apply congrArg norm
      exact (move (R g)).trans ((congrArg (fun u => A.compLp u) eq).trans (move (R (E g))).symm)
    _ ≤ _ := (heatEndpointZeroTemporalPolynomialSubmodule Y c b hcd k)ᗮ.norm_starProjection_apply_le _

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

private theorem time_restrict_cell (P Q : TimePartition T) (i : Fin P.slabCount) (j : Fin Q.slabCount)
    (hI : Q.slab j ⊆ P.slab i) (M : Mesh) (m : Fin M.val.leafNodes.length)
    (p : {q : ℕ // 1 ≤ q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    planeNVBFECellResidualTimeInternal Q M p B f j m =
      heatIocL2RestrictionInternal ends.2 ends.1 (planeNVBFECellResidualTimeInternal P M p B f i m) := by
  intro ends
  apply Lp.ext
  exact (planeNVBFECellResidualTime_ae_internal Q M p B f j m).trans
    (((planeNVBFECellResidualTime_ae_internal P M p B f i m).symm.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hI))).trans (heatIocL2RestrictionInternal_ae _ _ _).symm)

/-- On a nested prism, evaluating the coarse polynomial on the fine finite
element space gives exactly the double restriction of the coarse residual.
The load is the same global Bochner class at both levels. -/
theorem PlaneNVBMeshV2.fixedResidual_restrict (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin N.val.leafNodes.length) (m : Fin M.val.leafNodes.length)
    (owner : M.fineCell_coarseParentInternal N history n = m) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let inside := owner ▸ M.fineCell_coarseParent_contains_internal N history n
    let A := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume inside) ℝ
    let R := heatIocL2RestrictionInternal ends.2 ends.1
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    planeNVBFECellResidualTimeInternal Q N p BN f j n =
      A.compLp (R (planeNVBFECellResidualTimeInternal P M p B f i m)) := by
  subst m
  intro ends inside A R BN
  exact (M.coreCellResidualTime_restrict_internal Q j N history p B f n).trans
    (congrArg (fun v => A.compLp v) (time_restrict_cell P Q i j hI M _ p B f))


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
private theorem restriction_sq_sum {I : TimePartition T} (i : Fin I.slabCount)
    (N : Mesh) (C : TwoDimNVBTriangle) {ι : Type*} [Fintype ι]
    (n : ι ↪ Fin N.val.leafNodes.length)
    (inside : ∀ z : ι, (a.nodeTriangle (N.val.leafNodes.get (n z))).triangle.closedInterior ⊆ C.triangle.closedInterior)
    (w : Lp (Lp ℝ 2 (volume.restrict C.triangle.closedInterior)) 2 (volume.restrict (I.slab i))) :
    let A := fun z : ι => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (inside z)) ℝ
    (∑ z, ‖(A z).compLp w‖^2) ≤ ‖w‖^2 := by
  intro A
  have hnorm (z : ι) : ‖(A z).compLp w‖^2 =
      ∫ t, ‖A z (w t)‖^2 ∂volume.restrict (I.slab i) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(A z).coeFn_compLp w] with t ht
    rw [ht,real_inner_self_eq_norm_sq]
  exact (Finset.sum_congr rfl fun z _ => hnorm z).le.trans
    (N.searchCell_subprism_energy_le_internal n C inside w)


/-- Cellwise volume energies of the restriction to any fine slab sum to
at most the time-restricted coarse-cell residual energy. -/
theorem PlaneNVBMeshV2.fixedResidual_sum (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (m : Fin M.val.leafNodes.length) {ι : Type*} [Fintype ι]
    (n : ι ↪ Fin N.val.leafNodes.length) (owner : ∀ z, M.fineCell_coarseParentInternal N history (n z) = m) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    let g := planeNVBFECellResidualTimeInternal P M p B f i m
    (∑ z, ‖planeNVBFECellResidualTimeInternal Q N p BN f j (n z)‖^2)
      ≤ ‖heatIocL2RestrictionInternal ends.2 ends.1 g‖^2 := by
  intro ends BN g
  let C := a.nodeTriangle (M.val.leafNodes.get m)
  have sub (z : ι) : (a.nodeTriangle (N.val.leafNodes.get (n z))).triangle.closedInterior ⊆ C.triangle.closedInterior := by
    simpa only [C, owner z] using M.fineCell_coarseParent_contains_internal N history (n z)
  let w := heatIocL2RestrictionInternal ends.2 ends.1 g
  have eq' (z : ι) := congrArg (fun v => ‖v‖^2) (M.fixedResidual_restrict P Q i j hI N history p B f (n z) m (owner z))
  exact (Finset.sum_congr rfl (fun z _ => eq' z)).le.trans (restriction_sq_sum j N C n sub w)

/-- The fine endpoint complement of a coarse finite-element residual on a
final child is controlled after both restrictions. The sum over every selected
distinct subtriangle costs one coarse-cell energy. -/
theorem PlaneNVBMeshV2.fixedResidual_finalChild_sum (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (last : Q.cut j.succ = P.cut i.succ)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (m : Fin M.val.leafNodes.length) {ι : Type*} [Fintype ι]
    (n : ι ↪ Fin N.val.leafNodes.length) (owner : ∀ z, M.fineCell_coarseParentInternal N history (n z) = m) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    let g := planeNVBFECellResidualTimeInternal P M p B f i m
    (∑ z, ‖Q.endpointComplementProjection j k _ (planeNVBFECellResidualTimeInternal Q N p BN f j (n z))‖^2)
      ≤ ‖heatIocL2RestrictionInternal ends.2 ends.1 (P.endpointComplementProjection i k _ g)‖^2 := by
  intro ends BN g
  let C := a.nodeTriangle (M.val.leafNodes.get m)
  have sub (z : ι) : (a.nodeTriangle (N.val.leafNodes.get (n z))).triangle.closedInterior ⊆ C.triangle.closedInterior :=
    by simpa only [C, owner z] using M.fineCell_coarseParent_contains_internal N history (n z)
  let A := fun z : ι => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (sub z)) ℝ
  let w := heatIocL2RestrictionInternal ends.2 ends.1 (P.endpointComplementProjection i k _ g)
  have hl (z : ι) : ‖Q.endpointComplementProjection j k _
      (planeNVBFECellResidualTimeInternal Q N p BN f j (n z))‖ ≤ ‖(A z).compLp w‖ := by
    have eq := M.fixedResidual_restrict P Q i j hI N history p B f (n z) m (owner z)
    have projected := congrArg (fun v => ‖Q.endpointComplementProjection j k _ v‖) eq
    exact projected.le.trans (residual_last_child (A z) (P.cut_strictMono i.castSucc_lt_succ)
      (Q.cut_strictMono j.castSucc_lt_succ) ends.2 ends.1 last k g)
  apply (Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hl z) 2)).trans
  exact restriction_sq_sum j N C n sub w


private theorem sum_two_bounds {ι : Type*} [Fintype ι] {F G H : ι → ℝ} {x y u v : ℝ}
    (localBound : ∀ z,F z ≤ x*G z+y*H z) (lower : x*(∑ z,G z) ≤ u) (upper : y*(∑ z,H z) ≤ v) :
    (∑ z,F z) ≤ u+v := by
  apply (Finset.sum_le_sum (fun z _ => localBound z)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add lower upper


/-- Two endpoint-complement weights on the actual temporal descendants.
Within each slab the Hilbert fields may live on different spatial cells or
facets. Spatial summation is used separately for the raw field and the final
endpoint complement. -/
private theorem sum_weighted_subfields {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (P Q : TimePartition T)
    (i : Fin P.slabCount) (S : Finset (Fin Q.slabCount)) (subI : ∀ j : S, Q.slab j.val ⊆ P.slab i)
    {ι : S → Type*} [∀ j,Fintype (ι j)] {Y : (j : S) → ι j → Type*}
    [∀ j z,NormedAddCommGroup (Y j z)] [∀ j z,InnerProductSpace ℝ (Y j z)] [∀ j z,CompleteSpace (Y j z)]
    (k : ℕ) (g : Lp X 2 (volume.restrict (P.slab i)))
    (v : (j : S) → (z : ι j) → Lp (Y j z) 2 (volume.restrict (Q.slab j.val)))
    (u U : (j : S) → ι j → ℝ) (h H θ : ℝ) (hp : 0≤h) (order : h≤H) (pos : 0≤θ) :
    let ends := fun j : S => (Ioc_subset_Ioc_iff (Q.cut_strictMono j.val.castSucc_lt_succ)).mp (subI j)
    let R := fun j : S => heatIocL2RestrictionInternal (Z := X) (ends j).2 (ends j).1
    let E := P.endpointComplementProjection i k _ g
    (∀ j : S,(∑ z,‖v j z‖^2) ≤ ‖R j g‖^2) →
    (∀ j : S,Q.cut j.val.succ=P.cut i.succ →
      (∑ z,‖Q.endpointComplementProjection j.val k _ (v j z)‖^2) ≤ ‖R j E‖^2) →
    (∀ (j : S) (z : ι j), u j z ≤ θ*h ∧ U j z ≤ θ*H ∧
        (Q.cut j.val.succ ≠ P.cut i.succ → U j z ≤ θ*h)) →
    (∑ j : S,∑ z,Q.weightedEndpointEnergyInternal j.val k (u j z) (U j z) (v j z)) ≤
      θ*P.weightedEndpointEnergyInternal i k h H g := by
  intro ends R E raw final sizes
  let W := fun j : S => if Q.cut j.val.succ=P.cut i.succ then θ*H else θ*h
  have basePos := mul_nonneg pos hp
  have diff := sub_nonneg.mpr (mul_le_mul_of_nonneg_left order pos)
  let comp := fun (j : S) z => Q.endpointComplementProjection j.val k _ (v j z)
  have upper (j : S) : (W j-θ*h)*(∑ z,‖comp j z‖^2) ≤ (θ*H-θ*h)*‖R j E‖^2 := by
    by_cases last : Q.cut j.val.succ=P.cut i.succ
    · have eq : W j=θ*H := ite_eq_left last
      exact (congrArg (fun w => (w-θ*h)*(∑ z,‖comp j z‖^2)) eq).le.trans
        (mul_le_mul_of_nonneg_left (final j last) diff)
    · have eq : W j=θ*h := ite_eq_right last
      exact (mul_eq_zero_of_left (sub_eq_zero.mpr eq) _).le.trans (mul_nonneg diff (sq_nonneg _))
  have one (j : S) (z : ι j) : Q.weightedEndpointEnergyInternal j.val k (u j z) (U j z) (v j z) ≤
      (θ*h)*‖v j z‖^2+(W j-θ*h)*‖comp j z‖^2 := by
    apply Q.weightedEndpointEnergy_mono_internal j.val k (v j z) (sizes j z).1
    dsimp only [W]
    split_ifs with last
    · exact (sizes j z).2.1
    · exact (sizes j z).2.2 last
  have slab (j : S) := sum_two_bounds (one j) (mul_le_mul_of_nonneg_left (raw j) basePos) (upper j)
  apply (sum_two_bounds slab
    (mul_le_mul_of_nonneg_left (P.restriction_sq_sum_le_internal Q i S subI g) basePos)
    (mul_le_mul_of_nonneg_left (P.restriction_sq_sum_le_internal Q i S subI E) diff)).trans_eq
  change θ*h*‖g‖^2+(θ*H-θ*h)*‖E‖^2=θ*(h*‖g‖^2+(H-h)*‖E‖^2)
  ring

namespace PlaneNVBSpaceTimeMeshV2

/-- The fixed coarse residual over selected descendants has nonincreasing
weighted volume energy. Strict refinement halves the squared contribution. -/
theorem descendant_volumeResidual
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (k : {d : ℕ // 2 ≤ d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (b : P.PrismTagInternal)
    (reduce : Bool) (strict : reduce=true → P.StrictPrismDescendants Q b)
    (p : {d : ℕ // 1 ≤ d}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (P.spatial b.1)))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (S : Finset (Fin Q.time.slabCount)) (subI : ∀ j : S, Q.time.slab j.val ⊆ P.time.slab b.1)
    (cells : (j : S) → Finset (Fin (Q.spatial j.val).val.leafNodes.length))
    (inside : ∀ (j : S) (z : cells j), Q.prismCellInternal ⟨j.val,z.val⟩ ⊆ P.prismCellInternal b) :
    let history := fun j : S => (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
      (spatialRefinement_of_slab_subset reach (subI j))
    let BN := fun j : S => PolynomialModule.map ℝ
      ((P.spatial b.1).coreFEInclusion_internal (Q.spatial j.val) (history j) p) B
    let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
    let g := planeNVBFECellResidualTimeInternal P.time (P.spatial b.1) p B f b.1 b.2
    let v := fun (j : S) (z : cells j) => planeNVBFECellResidualTimeInternal Q.time (Q.spatial j.val) p (BN j) f j.val z.val
    let ρ : ℝ := if reduce then 1/2 else 1
    (∑ j : S, ∑ z : cells j,
      Q.time.weightedEndpointEnergyInternal j.val k.val (area (Q.activePrismNode ⟨j.val,z.val⟩))
        (area (Q.outgoingPrismNode ⟨j.val,z.val⟩)) (v j z)) ≤
      ρ*P.time.weightedEndpointEnergyInternal b.1 k.val
        (area (P.activePrismNode b)) (area (P.outgoingPrismNode b)) g := by
  intro history BN area g v ρ
  have pos : 0 ≤ ρ := by cases reduce <;> norm_num [ρ]
  let h := area (P.activePrismNode b)
  let H := area (P.outgoingPrismNode b)
  have hp : 0 ≤ h := (a.nodeTriangle (P.activePrismNode b)).area_pos_internal.le
  have hH : h ≤ H := measureReal_mono (planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2)
    (a.nodeTriangle (P.outgoingPrismNode b)).triangle.isCompact_closedInterior.measure_ne_top
  have owner (j : S) (z : cells j) :
      (P.spatial b.1).fineCell_coarseParentInternal (Q.spatial j.val) (history j) z.val = b.2 :=
    (P.spatial b.1).cell_containers_eq_internal _ ((Q.spatial j.val).cell_interior_nonempty_subset_domain_internal _
      (List.get_mem _ z.val)).1 _ _ ((P.spatial b.1).fineCell_coarseParent_contains_internal _ (history j) z.val) (inside j z)
  let emb := fun j : S => (⟨Subtype.val,Subtype.val_injective⟩ : cells j ↪ Fin (Q.spatial j.val).val.leafNodes.length)
  apply sum_weighted_subfields P.time Q.time b.1 S subI k.val g v _ _ h H ρ hp hH pos
  · exact fun j => (P.spatial b.1).fixedResidual_sum P.time Q.time b.1 j.val (subI j) _ (history j)
      p B f b.2 (emb j) (owner j)
  · exact fun j last => (P.spatial b.1).fixedResidual_finalChild_sum P.time Q.time b.1 j.val (subI j) last _
      (history j) p k.val B f b.2 (emb j) (owner j)
  · exact fun j z => P.descendantAreas Q reach b reduce strict ⟨j.val,z.val⟩ ⟨subI j,inside j z⟩

/-- The squared volume contribution of an unchanged coarse trial over any
selection of descendants is at most half of its old volume contribution
when every active and outgoing triangle strictly refines. -/
theorem strictDescendant_volumeResidual
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (k : {d : ℕ // 2 ≤ d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (b : P.PrismTagInternal)
    (strict : ∀ q : Q.PrismTagInternal, P.IsPrismParentInternal Q b q →
      PlaneNVBTree.isInternalAt ((Q.spatial q.1).val.refinement (P.activePrismNode b).root)
        (P.activePrismNode b).path ∧
      PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q.1).val.refinement
        (P.outgoingPrismNode b).root) (P.outgoingPrismNode b).path)
    (p : {d : ℕ // 1 ≤ d}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (P.spatial b.1)))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (S : Finset (Fin Q.time.slabCount)) (subI : ∀ j : S, Q.time.slab j.val ⊆ P.time.slab b.1)
    (cells : (j : S) → Finset (Fin (Q.spatial j.val).val.leafNodes.length))
    (inside : ∀ (j : S) (z : cells j), Q.prismCellInternal ⟨j.val,z.val⟩ ⊆ P.prismCellInternal b) :
    let history := fun j : S => (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
      (spatialRefinement_of_slab_subset reach (subI j))
    let BN := fun j : S => PolynomialModule.map ℝ
      ((P.spatial b.1).coreFEInclusion_internal (Q.spatial j.val) (history j) p) B
    let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
    let g := planeNVBFECellResidualTimeInternal P.time (P.spatial b.1) p B f b.1 b.2
    let v := fun (j : S) (z : cells j) => planeNVBFECellResidualTimeInternal Q.time (Q.spatial j.val) p (BN j) f j.val z.val
    (∑ j : S, ∑ z : cells j,
      Q.time.weightedEndpointEnergyInternal j.val k.val (area (Q.activePrismNode ⟨j.val,z.val⟩))
        (area (Q.outgoingPrismNode ⟨j.val,z.val⟩)) (v j z)) ≤
      (1/2 : ℝ)*P.time.weightedEndpointEnergyInternal b.1 k.val
        (area (P.activePrismNode b)) (area (P.outgoingPrismNode b)) g := by
  exact P.descendant_volumeResidual Q k reach b true (fun _ => strict) p B f S subI cells inside

end PlaneNVBSpaceTimeMeshV2


/-- On a directed fine face separating distinct coarse parents, the actual
Bochner flux jump of the fixed coarse trial is obtained by restriction in
both space and time. -/
theorem PlaneNVBMeshV2.fixedJump_restrict (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (e : N.directedFacetIndexInternal) (m : Fin M.val.leafNodes.length)
    (owner : M.fineCell_coarseParentInternal N history e.1 = m)
    (across : M.fineCell_coarseParentInternal N history e.1 ≠
      M.fineCell_coarseParentInternal N history e.2.2.val.1)
    (d : Fin 3) (other : M.facetNeighborsInternal m d)
    (sub : ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior ⊆
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let A := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) sub) ℝ
    let R := heatIocL2RestrictionInternal ends.2 ends.1
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    planeNVBFEFacetJumpTimeInternal Q N p BN j e =
      A.compLp (R (planeNVBFEFacetJumpTimeInternal P M p B i ⟨m,d,other⟩)) := by
  subst m
  let m := M.fineCell_coarseParentInternal N history e.1
  intro ends A R BN
  let z : M.coreBoundaryDirectedFacetIndexInternal N history m := ⟨e,rfl,across.symm⟩
  let field := planeNVBFEFacetJumpTimeInternal P M p B i ⟨m,d,other⟩
  have jump (u : planeNVBConformingFESubmoduleInternal p M) :
      N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (M.coreFEFineLiftInternal N p history u) =
        A (M.facetFluxJumpInternal p m d other u) := by
    obtain ⟨d',_,s,_,hf,he⟩ := M.coreFEFineFacetJump_restrict_of_coarseFacet_internal N history p u e.1 e.2.1 e.2.2 across
    have hd : d'=d := (M.coreBoundaryFacet_existsUnique_internal N history m z).unique hf sub
    subst d'
    have hs : s=other := Subtype.ext ((Finset.card_le_one.mp (M.facetNeighbors_card_le_one_internal m d))
      _ s.property _ other.property)
    subst s
    exact he
  apply Lp.ext
  filter_upwards [planeNVBFEFacetJumpTime_ae_internal Q N p BN j e,
    A.coeFn_compLp (R field), heatIocL2RestrictionInternal_ae ends.2 ends.1 field,
    (planeNVBFEFacetJumpTime_ae_internal P M p B i ⟨m,d,other⟩).filter_mono
       (ae_mono (Measure.restrict_mono_set volume hI))] with t hN hA hR hM
  have hu : PolynomialModule.eval t BN=M.coreFEFineLiftInternal N p history (PolynomialModule.eval t B) :=
    (PolynomialModule.eval_map ℝ (M.coreFEInclusion_internal N history p) B t).trans (Subtype.ext rfl)
  exact hN.trans ((congrArg (N.facetFluxJumpInternal p e.1 e.2.1 e.2.2) hu).trans
    ((jump (PolynomialModule.eval t B)).trans ((congrArg (fun u => A u) (hR.trans hM).symm).trans hA.symm)))

private theorem compLp_sq_sum {ι : Type*} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Y : ι → Type*} [∀ z,NormedAddCommGroup (Y z)] [∀ z,InnerProductSpace ℝ (Y z)]
    (A : (z : ι) → X →L[ℝ] Y z) (bound : ∀ x, (∑ z, ‖A z x‖^2) ≤ ‖x‖^2)
    {μ : Measure ℝ} (g : Lp X 2 μ) : (∑ z, ‖(A z).compLp g‖^2) ≤ ‖g‖^2 := by
  let F := fun (z : ι) t => ‖A z (g t)‖^2
  have hi (z : ι) : Integrable (F z) μ := ((A z).comp_memLp' (Lp.memLp g)).integrable_norm_pow (by decide)
  have eq (z : ι) : ‖(A z).compLp g‖^2 = ∫ t,F z t ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (((A z).coeFn_compLp g).mono fun t ht =>
      (congrArg (fun x => inner ℝ x x) ht).trans (real_inner_self_eq_norm_sq _))
  calc
    _ = ∑ z, ∫ t, F z t ∂μ := Finset.sum_congr rfl (fun z _ => eq z)
    _ = ∫ t, (∑ z, F z t) ∂μ := (integral_finsetSum Finset.univ (fun z _ => hi z)).symm
    _ ≤ ∫ t, ‖g t‖^2 ∂μ := integral_mono (integrable_finsetSum _ (fun z _ => hi z))
      ((Lp.memLp g).integrable_norm_pow (p := 2) (by decide)) (fun t => bound (g t))
    _ = ‖g‖^2 := by
      rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
      exact integral_congr_ae (.of_forall fun t => (real_inner_self_eq_norm_sq (g t)).symm)

/-- Summing all fine directed subfaces along one oriented coarse facet on the
last temporal child costs at most the energy of the restricted coarse endpoint
complement. The same orientation is used in the actual fine and coarse jumps. -/
theorem PlaneNVBMeshV2.fixedJump_finalChild_sum (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (last : Q.cut j.succ=P.cut i.succ)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (m : Fin M.val.leafNodes.length) (d : Fin 3) (other : M.facetNeighborsInternal m d) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    let g := planeNVBFEFacetJumpTimeInternal P M p B i ⟨m,d,other⟩
    (∑ z : M.coreBoundaryFacetFiberInternal N history m d, ‖Q.endpointComplementProjection j k _
      (planeNVBFEFacetJumpTimeInternal Q N p BN j z.val.val)‖^2) ≤
      ‖heatIocL2RestrictionInternal ends.2 ends.1 (P.endpointComplementProjection i k _ g)‖^2 := by
  intro ends BN g
  let F := M.coreBoundaryFacetFiberInternal N history m d
  have inside (z : F) : ((a.nodeTriangle (N.val.leafNodes.get z.val.val.1)).triangle.faceOpposite z.val.val.2.1).closedInterior ⊆
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
    simpa only [z.property] using M.coreBoundaryFacetChoice_contains_internal N history m z.val
  let A := fun z : F => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) (inside z)) ℝ
  let w := heatIocL2RestrictionInternal ends.2 ends.1 (P.endpointComplementProjection i k _ g)
  have hl (z : F) : ‖Q.endpointComplementProjection j k _ (planeNVBFEFacetJumpTimeInternal Q N p BN j z.val.val)‖ ≤
      ‖(A z).compLp w‖ := by
    have across : M.fineCell_coarseParentInternal N history z.val.val.1 ≠
        M.fineCell_coarseParentInternal N history z.val.val.2.2.val.1 := by
      rw [z.val.property.1]
      exact z.val.property.2.symm
    have eq := M.fixedJump_restrict P Q i j hI N history p B z.val.val m z.val.property.1 across d other (inside z)
    have projected := congrArg (fun v => ‖Q.endpointComplementProjection j k _ v‖) eq
    exact projected.le.trans (residual_last_child (A z) (P.cut_strictMono i.castSucc_lt_succ)
      (Q.cut_strictMono j.castSucc_lt_succ) ends.2 ends.1 last k g)
  apply (Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hl z) 2)).trans
  exact compLp_sq_sum A (M.coreBoundaryFacetFiber_energy_le_internal N history m d) w

/-- The actual flux jumps on distinct fine subfaces of one coarse facet
have total raw energy bounded by its time-restricted coarse flux energy. -/
theorem PlaneNVBMeshV2.fixedJump_sum (P Q : TimePartition T)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (hI : Q.slab j ⊆ P.slab i)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1 ≤ q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (m : Fin M.val.leafNodes.length) (d : Fin 3) (other : M.facetNeighborsInternal m d) :
    let ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp hI
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    let g := planeNVBFEFacetJumpTimeInternal P M p B i ⟨m,d,other⟩
    (∑ z : M.coreBoundaryFacetFiberInternal N history m d, ‖planeNVBFEFacetJumpTimeInternal Q N p BN j z.val.val‖^2) ≤
      ‖heatIocL2RestrictionInternal ends.2 ends.1 g‖^2 := by
  intro ends BN g
  let F := M.coreBoundaryFacetFiberInternal N history m d
  have inside (z : F) : ((a.nodeTriangle (N.val.leafNodes.get z.val.val.1)).triangle.faceOpposite z.val.val.2.1).closedInterior ⊆
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
    simpa only [z.property] using M.coreBoundaryFacetChoice_contains_internal N history m z.val
  let A := fun z : F => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) (inside z)) ℝ
  let w := heatIocL2RestrictionInternal ends.2 ends.1 g
  have hl (z : F) : ‖planeNVBFEFacetJumpTimeInternal Q N p BN j z.val.val‖ ≤
      ‖(A z).compLp w‖ := by
    have across : M.fineCell_coarseParentInternal N history z.val.val.1 ≠
        M.fineCell_coarseParentInternal N history z.val.val.2.2.val.1 := by
      rw [z.val.property.1]
      exact z.val.property.2.symm
    have eq := M.fixedJump_restrict P Q i j hI N history p B z.val.val m z.val.property.1 across d other (inside z)
    exact (congrArg norm eq).le
  apply (Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hl z) 2)).trans
  exact compLp_sq_sum A (M.coreBoundaryFacetFiber_energy_le_internal N history m d) w


namespace PlaneNVBSpaceTimeMeshV2

/-- All subfaces of a fixed coarse directed facet on all chosen temporal
descendants obey the reduced endpoint estimate. The squared jump contribution
gains the square root of the area ratio under strict bisection. -/
theorem descendant_facetJump
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (k : {d : ℕ // 2≤d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (b : P.PrismTagInternal)
    (reduce : Bool) (strict : reduce=true → P.StrictPrismDescendants Q b)
    (p : {d : ℕ // 1≤d}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (P.spatial b.1)))
    (S : Finset (Fin Q.time.slabCount)) (subI : ∀ j : S,Q.time.slab j.val ⊆ P.time.slab b.1)
    (d : Fin 3) (other : (P.spatial b.1).facetNeighborsInternal b.2 d) :
    let M := P.spatial b.1
    let history := fun j : S => (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
      (spatialRefinement_of_slab_subset reach (subI j))
    let BN := fun j : S => PolynomialModule.map ℝ (M.coreFEInclusion_internal (Q.spatial j.val) (history j) p) B
    let fiber := fun j : S => M.coreBoundaryFacetFiberInternal (Q.spatial j.val) (history j) b.2 d
    let length := fun n : PlaneNVBNode r => (a.nodeTriangle n).estimatorSizeInternal
    let g := planeNVBFEFacetJumpTimeInternal P.time M p B b.1 ⟨b.2,d,other⟩
    let v := fun (j : S) (z : fiber j) => planeNVBFEFacetJumpTimeInternal Q.time (Q.spatial j.val) p (BN j) j.val z.val.val
    let θ := Real.sqrt (if reduce then (1/2 : ℝ) else 1)
    (∑ j : S,∑ z : fiber j,
      Q.time.weightedEndpointEnergyInternal j.val k.val (length (Q.activePrismNode ⟨j.val,z.val.val.1⟩))
        (length (Q.outgoingPrismNode ⟨j.val,z.val.val.1⟩)) (v j z)) ≤
      θ*P.time.weightedEndpointEnergyInternal b.1 k.val (length (P.activePrismNode b)) (length (P.outgoingPrismNode b)) g := by
  intro M history BN fiber length g v θ
  let ρ : ℝ := if reduce then 1/2 else 1
  have pos : 0 ≤ ρ := by cases reduce <;> norm_num [ρ]
  have order := planeNVBReducedCell_size_internal P.time P.spatial b.1 b.2
  apply sum_weighted_subfields P.time Q.time b.1 S subI k.val g v _ _ _ _ θ order.1.le order.2 (Real.sqrt_nonneg _)
  · exact fun j => M.fixedJump_sum P.time Q.time b.1 j.val (subI j) _ (history j) p B b.2 d other
  · exact fun j last => M.fixedJump_finalChild_sum P.time Q.time b.1 j.val (subI j) last _ (history j) p k.val B b.2 d other
  · intro j z
    let tag : Q.PrismTagInternal := ⟨j.val,z.val.val.1⟩
    have inside : Q.prismCellInternal tag ⊆ P.prismCellInternal b := by
      change (a.nodeTriangle ((Q.spatial j.val).val.leafNodes.get z.val.val.1)).triangle.closedInterior ⊆
        (a.nodeTriangle (M.val.leafNodes.get b.2)).triangle.closedInterior
      simpa only [z.val.property.1] using M.fineCell_coarseParent_contains_internal (Q.spatial j.val) (history j) z.val.val.1
    have sizes := P.descendantAreas Q reach b reduce strict tag ⟨subI j,inside⟩
    have scale {x y : PlaneNVBNode r} (h : volume.real (a.nodeTriangle x).triangle.closedInterior ≤
        ρ*volume.real (a.nodeTriangle y).triangle.closedInterior) : length x ≤ θ*length y :=
      (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul pos _)
    exact ⟨scale sizes.1,scale sizes.2.1,fun cut => scale (sizes.2.2 cut)⟩

end PlaneNVBSpaceTimeMeshV2

end SpaceTimeOptimality.Optimality
