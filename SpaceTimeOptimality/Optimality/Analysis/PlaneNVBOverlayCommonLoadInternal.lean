module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBQuasiOrthogonalityOverlayInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCommonShiftedLoadInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayProjectedLoadMembershipInternal

/-! The genuine terminal planar overlay supplies the auxiliary data and
one common auxiliary Galerkin equation on every earlier reachable mesh. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {s : ℝ // 0<s}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "H₂" => SpatialL2 n₂ Ω
local notation "D₂" => SpatialH10Dual n₂ Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The actual unique least spatial overlay of a terminal space-time mesh. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.quasiOrthogonalityOverlayInternal (F : Mesh) :
    PlaneNVBMeshV2 (Ω : Set NVBPlane) r a := F.quasiOrthogonalityOverlay_existsUnique_internal.choose

/-- Every alternate test is valued almost everywhere in the actual
terminal overlay, even though its time dependence can be nonpolynomial. -/
theorem PlaneNVBSpaceTimeMeshV2.alternateTest_ae_mem_terminalOverlay_internal
    (Q F : Mesh) (k : {m : ℕ // 2≤m}) (p : {m : ℕ // 1≤m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q F) :
    let D := Q.time.radauAdjointTestSpaceInternal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i))
    ∀ v : D,∀ᵐ t ∂μT,v.val t∈planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal := by
  intro D v
  let S := planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal
  have localmem (i : Fin Q.time.slabCount) : ∀ᵐ t ∂volume.restrict (Q.time.slab i),v.val t∈S := by
    obtain ⟨ψ,hψ,hv⟩ := v.property i
    have hsub := (F.quasiOrthogonalityOverlay_existsUnique_internal.choose_spec.1.2.2 k Q reach p i).1
    have hle : planeNVBConformingFESubmoduleInternal p (Q.spatial i)≤S := by
      rwa [←planeNVBConformingFESubmodule_coe_internal,←planeNVBConformingFESubmodule_coe_internal] at hsub
    filter_upwards [hv] with t ht
    rw [ht]
    exact Q.time.radauAdjointLocal_mem_submodule_internal i (k.val-2) ψ S (fun s hs => hle (hψ.2.1 s hs)) t
  have h := (ae_restrict_iUnion_iff (μ:=volume) Q.time.slab (fun t => v.val t∈S)).mpr localmem
  rwa [Q.time.iUnion_slab_eq_Ioc,←restrict_Ioo_eq_restrict_Ioc] at h

/-- Restricting any physical dual class to the terminal overlay through
its discrete elliptic inverse preserves testing by every actual alternate test. -/
theorem PlaneNVBSpaceTimeMeshV2.terminalOverlay_alternatePair_internal
    (Q F : Mesh) (k : {m : ℕ // 2≤m}) (p : {m : ℕ // 1≤m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q F) (d : Lp D₂ 2 μT) :
    let S := planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal
    letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
    let D := Q.time.radauAdjointTestSpaceInternal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i))
    ∀ v : D,inner ℝ ((heatOverlayLoadRieszInternal S).compLp d) v.val=heatTimeDualPairingInternal n₂ Ω T d v.val := by
  intro S
  let : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
  intro D v
  rw [L2.inner_def,heatTimeDualPairingInternal_eq_integral n₂ Ω T d v.val]
  apply integral_congr_ae
  filter_upwards [(heatOverlayLoadRieszInternal S).coeFn_compLp d,Q.alternateTest_ae_mem_terminalOverlay_internal F k p reach v] with t ht hv
  exact (congrArg (fun y : V₂ => inner ℝ y (v.val t)) ht).trans
    ((heatOverlayLoadRiesz_pair_internal S (d t) (v.val t) hv).trans (heatTimeDualPairingIntegrandInternal_apply n₂ Ω T d v.val t).symm)

private theorem assemble_at_mesh (Q F : Mesh) (k : {m : ℕ // 2≤m}) (p : {m : ℕ // 1≤m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q F)
    (z : HeatAmbientGraphCoordinatesInternal n₂ Ω T) (d g₀ : Lp D₂ 2 μT) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
    let S := planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal
    letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
    let R := heatOverlayLoadRieszInternal S
    let q := R.compLp d
    let g := R.compLp g₀
    let D := Q.time.radauAdjointTestSpaceInternal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i))
    let Z := Q.time.overlayPolynomialLoadSpaceInternal k.val S
    (∀ i, Q.time.overlayOpenRestrictInternal i d=heatHilbertSlabPolynomialProjection_internal k.val
       (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
       (Q.time.overlayOpenRestrictInternal i g₀)) →
    (∀ v : D,heatAmbientGraphBilinearInternal n₂ Ω T z v.val=heatTimeDualPairingInternal n₂ Ω T d v.val) →
    q∈Z ∧ (∀ v : D,inner ℝ q v.val=heatTimeDualPairingInternal n₂ Ω T d v.val) ∧
      (∀ v : D,heatAmbientGraphBilinearInternal n₂ Ω T z v.val=inner ℝ q v.val) ∧
      (∀ w : Z,inner ℝ q w.val=inner ℝ g w.val) ∧
      ∀ (v : D) (w : Z),heatAuxiliaryBilinearFormInternal (heatAmbientGraphBilinearInternal n₂ Ω T)
        (WithLp.toLp 2 (z,q)) (v.val,w.val)=inner ℝ g w.val := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  intro S
  let : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
  intro R q g D Z hproj heq
  have h := Q.time.overlayRiesz_projectedLoad_internal (V:=V₂) S k.val d g₀ hproj
  have hp (v : D) : inner ℝ q v.val=heatTimeDualPairingInternal n₂ Ω T d v.val :=
    Q.terminalOverlay_alternatePair_internal F k p reach d v
  have hb (v : D) : heatAmbientGraphBilinearInternal n₂ Ω T z v.val=inner ℝ q v.val := (heq v).trans (hp v).symm
  refine ⟨h.1,hp,hb,h.2,?_⟩
  intro v w
  change heatAmbientGraphBilinearInternal n₂ Ω T z v.val+inner ℝ q (w.val-v.val)=inner ℝ g w.val
  rw [hb v,inner_sub_right,add_sub_cancel]
  exact h.2 w

/-- One physical ramp is chosen before the terminal mesh or the load.
On the terminal mesh's fixed spatial overlay the actual shifted Radau
solutions and their projected loads satisfy the auxiliary form on its
entire test product with a common right-hand side. -/
theorem PlaneNVBSpaceTimeMeshV2.overlayCommonLoad_galerkin_internal
    (P : Mesh) (k : {m : ℕ // 2≤m}) (p : {m : ℕ // 1≤m}) (x : V₂)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩)) :
    let b := P.time.cut (⟨0,P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      ((show Lp V₂ 2 μT from X.val.1) =ᵐ[μT] fun s => max (1-s/b) 0 • x) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (heatAmbientAsWeakGraphInternal n₂ Ω T X)=x.value.val ∧
      let G := (show Lp D₂ 2 μT from X.val.2.val.2)+(heatVariationalLaplacianInternal n₂ Ω).compLp X.val.1
      ∀ F : Mesh,
        let S := planeNVBConformingFESubmoduleInternal p F.quasiOrthogonalityOverlayInternal
        letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
        let R := heatOverlayLoadRieszInternal S
        (∀ d₁ d₂ : Lp D₂ 2 μT,‖R.compLp (d₂-G)-R.compLp (d₁-G)‖≤‖d₂-d₁‖) ∧
        ∀ f : Lp H₂ 2 μT,
          let g := R.compLp ((spatialGelfandPivotCLMInternal n₂ Ω).compLp f-G)
          ∀ (Q : Mesh) (hQ : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
            (_ : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q F),
            let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k hQ p hx
            let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial (k.val-2) p x hxQ f
            let z := heatAmbientGraphPointInternal n₂ Ω T u-heatAmbientGraphPointInternal n₂ Ω T X
            let d := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial (k.val-2) p x hxQ f).choose-G
            let q := R.compLp d
            let D := Q.time.radauAdjointTestSpaceInternal (k.val-2)
              (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
              (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i))
            let Z := Q.time.overlayPolynomialLoadSpaceInternal k.val S
            z∈Q.homogeneousGraphTrialInternal p k ∧ q∈Z ∧
              (∀ v : D,inner ℝ q v.val=heatTimeDualPairingInternal n₂ Ω T d v.val) ∧
              (∀ v : D,heatAmbientGraphBilinearInternal n₂ Ω T z v.val=inner ℝ q v.val) ∧
              (∀ w : Z,inner ℝ q w.val=inner ℝ g w.val) ∧
              ∀ (v : D) (w : Z),heatAuxiliaryBilinearFormInternal (heatAmbientGraphBilinearInternal n₂ Ω T)
                (WithLp.toLp 2 (z,q)) (v.val,w.val)=inner ℝ g w.val := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  intro b
  obtain ⟨X,hramp,htrace,hload⟩ := P.commonShiftedLoad_galerkin_internal k p x hx
  refine ⟨X,hramp,htrace,?_⟩
  intro G F S
  let : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p _
  intro R
  refine ⟨fun d₁ d₂ => heatOverlayLoadRiesz_shiftedDiff_norm_le_internal S d₁ d₂ G,?_⟩
  intro f g Q hQ hF hxQ u z d q D Z
  have hsrc := hload Q hQ f
  let g₀ := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f-G
  have hproj (i : Fin Q.time.slabCount) : Q.time.overlayOpenRestrictInternal i d =
      heatHilbertSlabPolynomialProjection_internal k.val (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) (Q.time.overlayOpenRestrictInternal i g₀) := by
    have hlo : 0≤Q.time.cut i.castSucc := by rw [←Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
    have hhi : Q.time.cut i.succ≤T.val := by rw [←Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)
    rw [Q.time.overlayOpenRestrict_eq_subinterval_internal i hlo hhi d,Q.time.overlayOpenRestrict_eq_subinterval_internal i hlo hhi g₀]
    exact hsrc.2.2 i
  exact ⟨hsrc.1,assemble_at_mesh Q F k p hF z d g₀ hproj hsrc.2.1⟩

end SpaceTimeOptimality.Optimality
