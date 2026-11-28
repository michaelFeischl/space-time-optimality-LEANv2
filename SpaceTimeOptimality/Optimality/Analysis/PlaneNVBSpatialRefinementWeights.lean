module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedPrismAreaInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeightedPhysicalSlabsInternal

/-! Spatial weights at inherited and newly created temporal endpoints in
the fixed-field comparison of the Radau companion paper, Theorem 4.4. -/

@[expose] public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  {T : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}

local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Spatial" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a := a))

/-- The address of the coarse or fine active triangle at a prism. -/
def activePrismNode (P : Mesh) (b : P.PrismTagInternal) : PlaneNVBNode r :=
  (P.spatial b.1).val.leafNodes.get b.2

/-- The address of the reduced triangle containing a prism at its right endpoint. -/
noncomputable def outgoingPrismNode (P : Mesh) (b : P.PrismTagInternal) : PlaneNVBNode r :=
  (planeNVBReducedSpatialInternal P.time P.spatial b.1).val.leafNodes.get
    (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)

/-- Over a fine time slab the active spatial mesh refines the active mesh of its parent. -/
theorem spatialRefinement_of_slab_subset {P Q : Mesh}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) {i j}
    (sub : Q.time.slab j ⊆ P.time.slab i) : Ref (P.spatial i) (Q.spatial j) := by
  obtain ⟨c,hc,ref⟩ := (reachable_parent_internal reach).2 j
  have eq : c=i := by
    by_contra ne
    obtain ⟨t,ht⟩ := Q.time.slab_nonempty j
    exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨hc ht,sub ht⟩
  exact eq ▸ ref

/-- The same physical F-leaf meeting D inside the old cell has D-owner b.
Strict bisection at that address halves its area. -/
private theorem reduced_half {D F : Spatial} (ref : Ref D F)
    (b : Fin D.val.leafNodes.length) (f : Fin F.val.leafNodes.length)
    {X : Set NVBPlane} (nonempty : (interior X).Nonempty)
    (hX : X ⊆ (a.nodeTriangle (F.val.leafNodes.get f)).triangle.closedInterior)
    (hb : X ⊆ (a.nodeTriangle (D.val.leafNodes.get b)).triangle.closedInterior)
    (split : PlaneNVBTree.isInternalAt (F.val.refinement (D.val.leafNodes.get b).root)
      (D.val.leafNodes.get b).path) :
    volume.real (a.nodeTriangle (F.val.leafNodes.get f)).triangle.closedInterior ≤
      volume.real (a.nodeTriangle (D.val.leafNodes.get b)).triangle.closedInterior / 2 := by
  obtain ⟨z,hz,_,_,sub,area⟩ := D.refined_leaf_area_internal F ref _ (List.get_mem _ f)
  obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hz
  have same : c=b := D.cell_containers_eq_internal X nonempty c b (hX.trans sub) hb
  subst c
  exact area split

private theorem interior_history (P Q : Mesh)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal) (q : Q.PrismTagInternal) (parent : P.IsPrismParentInternal Q b q)
    (newEnd : Q.time.cut q.1.succ ≠ P.time.cut b.1.succ) (z : PlaneNVBNode r)
    (hf : ∀ s : Fin Q.time.slabCount, Q.time.slab s ⊆ P.time.slab b.1 →
      PlaneNVBTree.isInternalAt ((Q.spatial s).val.refinement z.root) z.path) :
    PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q.1).val.refinement z.root) z.path := by
  have ends := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono q.1.castSucc_lt_succ)).mp parent.1
  have children (s : Fin Q.time.slabCount) (hs : Q.time.successor q.1=some s) :
      Q.time.slab s ⊆ P.time.slab b.1 := by
    obtain ⟨c,hc,_⟩ := (reachable_parent_internal reach).2 s
    rcases TimePartition.parents_equal_or_successive P.time Q.time hs parent.1 hc with eq|next
    · exact eq.symm ▸ hc
    · have left {U : TimePartition T} {i j} (h : U.successor i=some j) : i.succ=j.castSucc := by
        unfold TimePartition.successor at h
        split at h
        · cases h; rfl
        · contradiction
      have hleft := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono s.castSucc_lt_succ)).mp hc
      rw [← left next,← left hs] at hleft
      exact (newEnd (le_antisymm ends.1 hleft.2)).elim
  dsimp only [planeNVBReducedSpatialInternal]
  split_ifs with hn
  · let s : Fin Q.time.slabCount := ⟨q.1.val+1,hn⟩
    have hs : Q.time.successor q.1=some s := by simp only [TimePartition.successor,dite_eq_left hn,s]
    exact ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
      ⟨hf q.1 parent.1,hf s (children s hs)⟩
  · exact hf q.1 parent.1

/-- For each descendant, the active and outgoing areas halve under the
source strictness premise. At a newly created temporal endpoint even the
outgoing area is bounded by half the old *active* area. -/
theorem strictDescendant_areas (P Q : Mesh)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal)
    (strict : ∀ q : Q.PrismTagInternal, P.IsPrismParentInternal Q b q →
      PlaneNVBTree.isInternalAt ((Q.spatial q.1).val.refinement (P.activePrismNode b).root)
        (P.activePrismNode b).path ∧
      PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q.1).val.refinement
        (P.outgoingPrismNode b).root) (P.outgoingPrismNode b).path)
    (q : Q.PrismTagInternal) (parent : P.IsPrismParentInternal Q b q) :
    let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
    area (Q.activePrismNode q) ≤ area (P.activePrismNode b)/2 ∧
    area (Q.outgoingPrismNode q) ≤ area (P.outgoingPrismNode b)/2 ∧
    (Q.time.cut q.1.succ ≠ P.time.cut b.1.succ →
      area (Q.outgoingPrismNode q) ≤ area (P.activePrismNode b)/2) := by
  intro area
  have first := spatialRefinement_of_slab_subset reach parent.1
  have inner := ((Q.spatial q.1).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ q.2)).1
  have inside := planeNVBReducedCell_contains_internal Q.time Q.spatial q.1 q.2
  obtain ⟨current,outgoing⟩ := strict q parent
  refine ⟨(P.spatial b.1).area_le_half_of_contains_split_internal _ first b.2 q.2 parent.2 current,
    reduced_half (P.reduced_refinement_of_time_parent_internal Q reach _ _ parent.1) _ _ inner inside
      (parent.2.trans (planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2)) outgoing,?_⟩
  intro newEnd
  have ready (s : Fin Q.time.slabCount) (hs : Q.time.slab s ⊆ P.time.slab b.1) :
      PlaneNVBTree.isInternalAt ((Q.spatial s).val.refinement (P.activePrismNode b).root)
        (P.activePrismNode b).path := by
    rcases (P.spatial b.1).leaf_or_split_of_refinement_internal _ (spatialRefinement_of_slab_subset reach hs)
      (P.activePrismNode b) (List.get_mem _ b.2) with leaf|sp
    · obtain ⟨l,hl⟩ := List.mem_iff_get.mp leaf
      have sub : Q.prismCellInternal ⟨s,l⟩ ⊆ P.prismCellInternal b := by
        change (a.nodeTriangle ((Q.spatial s).val.leafNodes.get l)).triangle.closedInterior ⊆
          (a.nodeTriangle (P.activePrismNode b)).triangle.closedInterior
        rw [hl]
      exact (strict ⟨s,l⟩ ⟨hs,sub⟩).1
    · exact sp
  let F := planeNVBReducedSpatialInternal Q.time Q.spatial q.1
  have internal := interior_history P Q reach b q parent newEnd
  have ref : Ref (P.spatial b.1) F := by
    apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
    exact fun z hz => internal z fun _ hs =>
      (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (spatialRefinement_of_slab_subset reach hs) z hz
  exact reduced_half ref b.2 _ inner inside parent.2 (internal _ ready)

/-- Every fine active triangle lies in the coarse active triangle, and the
outgoing triangle lies in the old outgoing one. At an interior time node it
already lies in the old active triangle. -/
theorem descendant_cells_subset (P Q : Mesh)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal) (q : Q.PrismTagInternal) (parent : P.IsPrismParentInternal Q b q) :
    let cell := fun n : PlaneNVBNode r => (a.nodeTriangle n).triangle.closedInterior
    cell (Q.activePrismNode q) ⊆ cell (P.activePrismNode b) ∧
    cell (Q.outgoingPrismNode q) ⊆ cell (P.outgoingPrismNode b) ∧
    (Q.time.cut q.1.succ ≠ P.time.cut b.1.succ →
      cell (Q.outgoingPrismNode q) ⊆ cell (P.activePrismNode b)) := by
  intro cell
  let F := planeNVBReducedSpatialInternal Q.time Q.spatial q.1
  let qo := planeNVBReducedCellIndexInternal Q.time Q.spatial q.1 q.2
  have inside := planeNVBReducedCell_contains_internal Q.time Q.spatial q.1 q.2
  have nonempty := ((Q.spatial q.1).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ q.2)).1
  have contains (D : Spatial) (ref : Ref D F) (l : Fin D.val.leafNodes.length)
      (hD : cell (Q.activePrismNode q) ⊆ cell (D.val.leafNodes.get l)) :
      cell (Q.outgoingPrismNode q) ⊆ cell (D.val.leafNodes.get l) := by
    obtain ⟨z,hz,_,_,sub,_⟩ := D.refined_leaf_area_internal F ref _ (List.get_mem _ qo)
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hz
    have same := D.cell_containers_eq_internal _ nonempty c l (inside.trans sub) hD
    exact same ▸ sub
  refine ⟨parent.2,contains _ (P.reduced_refinement_of_time_parent_internal Q reach _ _ parent.1) _
    (parent.2.trans (planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2)),?_⟩
  intro newEnd
  apply contains (P.spatial b.1) _ b.2 parent.2
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  exact fun z hz => interior_history P Q reach b q parent newEnd z fun _ hs =>
    (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (spatialRefinement_of_slab_subset reach hs) z hz

/-- The history premise of spatial reduction on one old prism. -/
def StrictPrismDescendants (P Q : Mesh) (b : P.PrismTagInternal) : Prop :=
  ∀ q : Q.PrismTagInternal, P.IsPrismParentInternal Q b q →
    PlaneNVBTree.isInternalAt ((Q.spatial q.1).val.refinement (P.activePrismNode b).root) (P.activePrismNode b).path ∧
    PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q.1).val.refinement
      (P.outgoingPrismNode b).root) (P.outgoingPrismNode b).path

/-- Common geometric bounds for the stability and reduction comparisons.
The old active area controls every new interior endpoint, with the same
factor as the old outgoing area at an inherited endpoint. -/
theorem descendantAreas (P Q : Mesh) (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal) (reduce : Bool) (strict : reduce = true → P.StrictPrismDescendants Q b)
    (q : Q.PrismTagInternal) (parent : P.IsPrismParentInternal Q b q) :
    let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
    let ρ : ℝ := if reduce then 1/2 else 1
    area (Q.activePrismNode q) ≤ ρ*area (P.activePrismNode b) ∧
    area (Q.outgoingPrismNode q) ≤ ρ*area (P.outgoingPrismNode b) ∧
    (Q.time.cut q.1.succ ≠ P.time.cut b.1.succ → area (Q.outgoingPrismNode q) ≤ ρ*area (P.activePrismNode b)) := by
  intro area ρ
  cases reduce with
  | false =>
    obtain ⟨active,outgoing,interior⟩ := P.descendant_cells_subset Q reach b q parent
    have mono {n m : PlaneNVBNode r} (sub : (a.nodeTriangle n).triangle.closedInterior ⊆
        (a.nodeTriangle m).triangle.closedInterior) : area n ≤ area m :=
      measureReal_mono sub (a.nodeTriangle m).triangle.isCompact_closedInterior.measure_ne_top
    simpa only [ρ, Bool.false_eq_true, ↓reduceIte, one_mul] using
      And.intro (mono active) (And.intro (mono outgoing) (fun cut => mono (interior cut)))
  | true =>
    obtain ⟨active,outgoing,interior⟩ := P.strictDescendant_areas Q reach b (strict rfl) q parent
    have half {x y : ℝ} (h : x≤y/2) : x≤(1/2 : ℝ)*y := by linarith only [h]
    exact ⟨half active,half outgoing,fun cut => half (interior cut)⟩

/-- A fixed Hilbert-valued residual and a fixed Hilbert-valued flux jump on
the old slab obey the planar squared-energy factors one half and one over
the square root of two. The fine active and reduced weights are read from
the actual descendant triangles selected on each fine slab. -/
theorem strictDescendant_weightedEndpointEnergies (P Q : Mesh)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal)
    (strict : ∀ q : Q.PrismTagInternal, P.IsPrismParentInternal Q b q →
      PlaneNVBTree.isInternalAt ((Q.spatial q.1).val.refinement (P.activePrismNode b).root)
        (P.activePrismNode b).path ∧
      PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q.1).val.refinement
        (P.outgoingPrismNode b).root) (P.outgoingPrismNode b).path)
    (S : Finset (Fin Q.time.slabCount))
    (cell : (j : S) → Fin (Q.spatial j.val).val.leafNodes.length)
    (sub : ∀ j : S, P.IsPrismParentInternal Q b ⟨j.val,cell j⟩)
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (g : Lp V 2 (volume.restrict (P.time.slab b.1)))
    (f : Lp F 2 (volume.restrict (P.time.slab b.1))) :
    let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
    let child := fun j : S => (⟨j.val,cell j⟩ : Q.PrismTagInternal)
    let h := area (P.activePrismNode b)
    let H := area (P.outgoingPrismNode b)
    let u := fun j => area (Q.activePrismNode (child j))
    let U := fun j => area (Q.outgoingPrismNode (child j))
    let ends := fun j : S => (Ioc_subset_Ioc_iff (Q.time.cut_strictMono j.val.castSucc_lt_succ)).mp (sub j).1
    (∑ j : S, Q.time.weightedEndpointEnergyInternal j.val k.val (u j) (U j)
      (heatIocL2RestrictionInternal (ends j).2 (ends j).1 g)) ≤
      (1/2 : ℝ)*P.time.weightedEndpointEnergyInternal b.1 k.val h H g ∧
    (∑ j : S, Q.time.weightedEndpointEnergyInternal j.val k.val (Real.sqrt (u j)) (Real.sqrt (U j))
      (heatIocL2RestrictionInternal (ends j).2 (ends j).1 f)) ≤
      Real.sqrt (1/2 : ℝ)*P.time.weightedEndpointEnergyInternal b.1 k.val (Real.sqrt h) (Real.sqrt H) f := by
  intro area child h H u U ends
  have hI := fun j : S => (sub j).1
  have positive : 0 ≤ h := (a.nodeTriangle (P.activePrismNode b)).area_pos_internal.le
  have order : h ≤ H := measureReal_mono (planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2)
    (a.nodeTriangle (P.outgoingPrismNode b)).triangle.isCompact_closedInterior.measure_ne_top
  have sizes := fun j : S => P.strictDescendant_areas Q reach b strict (child j) (sub j)
  have half {x y : ℝ} (bound : x ≤ y/2) : x ≤ (1/2 : ℝ)*y := by linarith only [bound]
  have face {x y : ℝ} (bound : x ≤ y/2) : Real.sqrt x ≤ Real.sqrt (1/2 : ℝ)*Real.sqrt y :=
    (Real.sqrt_le_sqrt (half bound)).trans_eq (Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2) y)
  refine ⟨P.time.weightedEndpointEnergy_descendant_slabs_le_internal Q.time b.1 S hI k.val u U
    h H (1/2) positive order (by norm_num) (fun j => half (sizes j).1)
    (fun j => half (sizes j).2.1) (fun j cut => half ((sizes j).2.2 cut)) g,?_⟩
  exact P.time.weightedEndpointEnergy_descendant_slabs_le_internal Q.time b.1 S hI k.val
    (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (U j)) (Real.sqrt h) (Real.sqrt H) (Real.sqrt (1/2))
    (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt order) (Real.sqrt_nonneg _) (fun j => face (sizes j).1)
    (fun j => face (sizes j).2.1) (fun j cut => face ((sizes j).2.2 cut)) f

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
