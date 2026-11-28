module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogSearchCellPrice
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPriceInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal

/-! The literal catalog weight equals the physical-slab weight for every
presentation of the same interval. No partition presentation is selected. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem restrict_compLp_norm_sq_eq_integral {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ ν : Measure ℝ} (hμ : ν ≤ μ) (L : E →L[ℝ] H) (g : Lp E 2 μ) :
    ‖L.compLp (((Lp.memLp g).mono_measure hμ).toLp g)‖ ^ 2 =
      ∫ t, ‖L (g t)‖ ^ 2 ∂ν := by
  let hm := (Lp.memLp g).mono_measure hμ
  let v := hm.toLp g
  change ‖L.compLp v‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp v, hm.coeFn_toLp] with t h hv
  change inner ℝ (L.compLp v t) (L.compLp v t) = _
  rw [h, show v t=g t from hv, real_inner_self_eq_norm_sq]
variable
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P F : TimePartition T) (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F C})
    (I : {q : ℝ × ℝ // q ∈ C.val}) (node : PlaneNVBNode r)

/-- The literal catalog price uses the original fields in the direct time integral. -/
theorem planeNVBCatalogSearchCellPrice_eq_integral_internal :
    let B := a.nodeTriangle node
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) ℝ
    let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) NVBPlane
    let g := planeNVBSearchCellFineGradientInternal F M j p x hx f
    (planeNVBCatalogSearchCellPriceInternal P F M j p x hx f C I node : ℝ) =
      (∫ t, ‖G (g t) - B.searchGradientProjectorInternal p.val (G (g t))‖ ^ 2
        ∂volume.restrict (Ioo I.val.1 I.val.2)) +
      volume.real B.triangle.closedInterior *
        (∫ t, ‖R (f t) - B.searchValueProjectorInternal p.val (R (f t))‖ ^ 2
          ∂volume.restrict (Ioo I.val.1 I.val.2)) := by
  let bounds := C.property.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  let hμ : volume.restrict (Ioo I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
    Measure.restrict_mono_set volume (Ioo_subset_Ioo bounds.1 bounds.2.2.1)
  let g := planeNVBSearchCellFineGradientInternal F M j p x hx f
  let gI := ((Lp.memLp g).mono_measure hμ).toLp g
  let fI := ((Lp.memLp f).mono_measure hμ).toLp f
  let B := a.nodeTriangle node
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) ℝ
  let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) NVBPlane
  let D := (ContinuousLinearMap.id ℝ _ - B.searchGradientProjectorInternal p.val).comp G
  let V := (ContinuousLinearMap.id ℝ _ - B.searchValueProjectorInternal p.val).comp R
  change ‖D.compLp gI‖ ^ 2 + volume.real B.triangle.closedInterior * ‖V.compLp fI‖ ^ 2 = _
  exact congrArg₂ (· + ·) (restrict_compLp_norm_sq_eq_integral hμ D g)
    (congrArg (volume.real B.triangle.closedInterior * ·)
      (restrict_compLp_norm_sq_eq_integral hμ V f))

/-- Every actual slab presentation of the catalog interval gives the same price. -/
theorem planeNVBCatalogSearchCellPrice_eq_of_slab_internal
    (K : TimePartition T) (s : Fin K.slabCount)
    (hI : K.slab s = Ioc I.val.1 I.val.2) :
    planeNVBCatalogSearchCellPriceInternal P F M j p x hx f C I node =
      planeNVBSearchCellPriceInternal F M j p x hx f K s node := by
  apply NNReal.eq
  rw [planeNVBCatalogSearchCellPrice_eq_integral_internal P F M j p x hx f C I node,
    planeNVBSearchCellPrice_eq_internal F M j p x hx f K s node]
  rw [hI, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]

/-- In particular, equality of the actual endpoint pair supplies the slab identity. -/
theorem planeNVBCatalogSearchCellPrice_eq_of_endpoints_internal
    (K : TimePartition T) (s : Fin K.slabCount)
    (hI : (K.cut s.castSucc, K.cut s.succ) = I.val) :
    planeNVBCatalogSearchCellPriceInternal P F M j p x hx f C I node =
      planeNVBSearchCellPriceInternal F M j p x hx f K s node := by
  apply planeNVBCatalogSearchCellPrice_eq_of_slab_internal P F M j p x hx f C I node K s
  exact congrArg₂ Ioc (congrArg Prod.fst hI) (congrArg Prod.snd hI)

/-- Fine leaves enter the catalog from its actual refinement history. -/
theorem planeNVBCatalogSearchCellPrice_eq_fine_leaf_internal (i : Fin F.slabCount) :
    let leaf : {q : ℝ × ℝ // q ∈ C.val} :=
      ⟨(F.cut i.castSucc, F.cut i.succ), C.property.roots_leaves_subset.2
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
    planeNVBCatalogSearchCellPriceInternal P F M j p x hx f C leaf node =
      planeNVBSearchCellPriceInternal F M j p x hx f F i node := by
  apply planeNVBCatalogSearchCellPrice_eq_of_endpoints_internal P F M j p x hx f C _ node F i
  rfl

end SpaceTimeOptimality.Optimality
