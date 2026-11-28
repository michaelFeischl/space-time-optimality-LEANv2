module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousGraphTrialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingAmbientInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferFineFieldInternal

/-! The actual selected planar Radau solutions, after subtracting one common
initial lifting, belong to the literal homogeneous Hilbert graph trials. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem slab_le (I : TimePartition T) (i : Fin I.slabCount) :
    volume.restrict (I.slab i) ≤ μT := by
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
  exact heatTimeSlabMeasure_le_global_internal T I i

private theorem eval_mem_all (S : Submodule ℝ V₂) (P : PolynomialModule ℝ V₂)
    (I : TimePartition T) (i : Fin I.slabCount)
    (h : ∀ t ∈ I.slab i, PolynomialModule.eval t P ∈ S) (t : ℝ) :
    PolynomialModule.eval t P ∈ S :=
  heatPolynomialModule_eval_mem_submodule_internal S P
    (heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
      (fun s hs => h s ⟨hs.1, hs.2.le⟩)) t

/-- The lifting is fixed before the refined mesh and load. Subtracting it
from the actual degree-k Radau solve gives a member of the entire genuine
homogeneous trial space, including the reduced outgoing condition. -/
theorem PlaneNVBSpaceTimeMeshV2.shiftedSelectedSolution_graphTrial_internal
    (P : SpaceTime) (k : {m : ℕ // 2 ≤ m}) (p : {d : ℕ // 1 ≤ d})
    (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    let b := P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      ((show Lp V₂ 2 μT from X.val.1) =ᵐ[μT] fun t => max (1 - t / b) 0 • x) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
        (heatAmbientAsWeakGraphInternal n₂ Ω T X) = x.value.val ∧
      ∀ (Q : SpaceTime)
        (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
        (f : Lp (SpatialL2 n₂ Ω) 2 μT),
        let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k reach p hx
        let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial (k.val - 2) p x hxQ f
        heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T X ∈
          Q.homogeneousGraphTrialInternal p k := by
  classical
  intro b
  have lift := P.firstSlabRamp_ambient_internal k p x hx
  let X := lift.choose
  have hX := lift.choose_spec
  refine ⟨X, hX.1, hX.2.1, ?_⟩
  intro Q reach f hxQ u
  have pieces := hX.2.2 Q reach
  let A := pieces.choose
  have hA := pieces.choose_spec
  have solve := planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial
    (k.val - 2) p x hxQ f
  let B := solve.choose
  obtain ⟨w, hw0, hw⟩ := solve.choose_spec.1
  have hk : k.val - 2 + 2 = k.val := Nat.sub_add_cancel k.property
  let R : Fin Q.time.slabCount → PolynomialModule ℝ V₂ := fun i => B i - A i
  have hR : R ∈ Q.homogeneousTrialStageInternal p k := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i n hn
      change (B i).coeff n - (A i).coeff n = 0
      rw [(hw i).1.1 n (hk ▸ hn), hA.1 i n (by omega), sub_self]
    · intro i t _
      change PolynomialModule.eval t (B i - A i) ∈ _
      rw [map_sub]
      apply (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).sub_mem
      · exact eval_mem_all _ (B i) Q.time i (hw i).1.2.2.1 t
      · apply eval_mem_all _ (A i) Q.time i _ t
        intro s hs
        exact (Set.ext_iff.mp (planeNVBConformingFESubmodule_coe_internal p _) _).mpr
          (hA.2.1 i s hs)
    · intro i
      change PolynomialModule.eval (Q.time.cut i.succ) (B i - A i) ∈ _
      rw [map_sub]
      exact (planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)).sub_mem (hw i).1.2.2.2.1
        ((Set.ext_iff.mp (planeNVBConformingFESubmodule_coe_internal p _) _).mpr (hA.2.2.1 i))
    · intro i l hil
      change PolynomialModule.eval (Q.time.cut i.succ) (B i - A i) =
        PolynomialModule.eval (Q.time.cut l.castSucc) (B l - A l)
      rw [map_sub, map_sub, (hw i).2, (hw l).1.2.1]
      have hb := (Q.time.cut_strictMono i.castSucc_lt_succ).le
      have hc := (Q.time.cut_strictMono l.castSucc_lt_succ).le
      rw [hA.2.2.2.1 i _ ⟨hb, le_rfl⟩, hA.2.2.2.1 l _ ⟨le_rfl, hc⟩, hil]
    · let i : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
      change PolynomialModule.eval (Q.time.cut i.castSucc) (B i - A i) = 0
      rw [map_sub, (hw i).1.2.1,
        hA.2.2.2.1 i _ ⟨le_rfl, (Q.time.cut_strictMono i.castSucc_lt_succ).le⟩]
      have hi : i.castSucc = 0 := rfl
      have hz : Q.time.cut (0 : Fin (Q.time.slabCount + 1)) = 0 := Q.time.cut_zero
      rw [hi, hw0, hz, zero_div, sub_zero,
        max_eq_left (show (0 : ℝ) ≤ 1 by norm_num), one_smul, sub_self]
  let v := heatAmbientAsWeakGraphInternal n₂ Ω T u - heatAmbientAsWeakGraphInternal n₂ Ω T X
  have hv : v ∈ Q.homogeneousWeakTrialInternal p k := by
    refine ⟨⟨R, hR⟩, fun i => ?_⟩
    have hu := planeNVBSpatialTransfer_selectedValue_slab_internal Q.time Q.spatial
      (k.val - 2) p x hxQ f i
    filter_upwards [(Lp.coeFn_sub (show Lp V₂ 2 μT from u.val.1)
      (show Lp V₂ 2 μT from X.val.1)).filter_mono (ae_mono (slab_le Q.time i)),
      hu, hX.1.filter_mono (ae_mono (slab_le Q.time i)),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t he ht hx htI
    have ha := hA.2.2.2.1 i t ⟨htI.1.le, htI.2⟩
    exact he.trans ((congrArg₂ (· - ·) ht (hx.trans ha.symm)).trans
      (map_sub (PolynomialModule.eval t) (B i) (A i)).symm)
  have hcoord : heatWeakGraphCoordinateLinearInternal n₂ Ω T v ∈
      Q.homogeneousGraphTrialInternal p k := ⟨v, hv, rfl⟩
  change heatWeakGraphCoordinateLinearInternal n₂ Ω T
    (heatAmbientAsWeakGraphInternal n₂ Ω T u - heatAmbientAsWeakGraphInternal n₂ Ω T X) ∈
      Q.homogeneousGraphTrialInternal p k at hcoord
  simpa only [map_sub, heatWeakGraphCoordinateLinear_asWeak_internal] using hcoord

end SpaceTimeOptimality.Optimality
