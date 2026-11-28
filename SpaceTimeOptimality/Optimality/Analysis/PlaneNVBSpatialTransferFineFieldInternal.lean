module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAmbientXInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientInternal

/-! The H¹₀-valued component of the actual fine graph solution and the
gradient used to compute the planar search costs come from the same trial. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))

private theorem selectedValue_slab {n : {d : ℕ // 0<d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (j : ℕ) (S D : Fin I.slabCount → Submodule ℝ (SpatialH10 n Ω))
    (x : SpatialH10 n Ω) (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (P : Fin I.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (hP : HeatPhysicalProjectedTimeEquationInternal n Ω I j S D x f P) (i : Fin I.slabCount) :
    let X := (heatPhysicalProjectedTime_ambient_existsUnique_internal n Ω I j S D x f P hP).choose
    let v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := X.val.1
    ∀ᵐ t ∂volume.restrict (I.slab i),v t=PolynomialModule.eval t (P i) := by
  intro X v
  let U := (heatPhysicalProjectedTime_continuousRepresentative_internal n Ω I j S D x f P hP).choose
  have hμ : volume.restrict (I.slab i)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hu : ⇑v=ᵐ[volume.restrict (Ioo 0 T.val)] fun t => U (projIcc 0 T.val T.property.le t) :=
    (heatPhysicalProjectedTime_ambient_existsUnique_internal n Ω I j S D x f P hP).choose_spec.1.1
  have hs (t : ℝ) (hi : t∈I.slab i) : t∈Icc 0 T.val := by
    exact ⟨by rw [← I.cut_zero]; exact (I.cut_strictMono.monotone (Fin.zero_le _)).trans hi.1.le,
      by rw [← I.cut_last]; exact hi.2.trans (I.cut_strictMono.monotone (Fin.le_last _))⟩
  filter_upwards [hu.filter_mono (ae_mono hμ),self_mem_ae_restrict (s:=I.slab i) measurableSet_Ioc] with t ht hi
  have hr : U ⟨t,hs t hi⟩=PolynomialModule.eval t (P i) :=
    (heatPhysicalProjectedTime_continuousRepresentative_internal n Ω I j S D x f P hP).choose_spec.1 i t ⟨hi.1.le,hi.2⟩ (hs t hi)
  exact ht.trans ((congrArg U (projIcc_of_mem _ (hs t hi))).trans hr)

theorem planeNVBSpatialTransfer_selectedValue_slab_internal (i : Fin I.slabCount) :
    let u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    ∀ᵐ t ∂volume.restrict (I.slab i),u t=PolynomialModule.eval t (P i) := by
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  have hP := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose_spec.1
  exact selectedValue_slab I j (fun i => planeNVBConformingFESubmoduleInternal p (M i))
    (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)) x f P hP i

theorem planeNVBSpatialTransfer_selectedGradient_global_internal :
    let u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
    ∀ᵐ t ∂volume.restrict (Ioo 0 T.val),planeNVBSearchCellFineGradientInternal I M j p x hx f t=
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (u t) := by
  intro u
  let A := fun t => planeNVBSearchCellFineGradientInternal I M j p x hx f t=SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (u t)
  change ∀ᵐ t ∂volume.restrict (Ioo 0 T.val),A t
  rw [restrict_Ioo_eq_restrict_Ioc,← I.iUnion_slab_eq_Ioc,ae_restrict_iUnion_iff]
  intro i
  filter_upwards [planeNVBSpatialTransfer_selectedValue_slab_internal I M j p x hx f i,
    planeNVBSearchCellFineGradient_ae_internal I M j p x hx f i] with t hv hg
  exact hg.trans (congrArg (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω) hv.symm)

end SpaceTimeOptimality.Optimality
