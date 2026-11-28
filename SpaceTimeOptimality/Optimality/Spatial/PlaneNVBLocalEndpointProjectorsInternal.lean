module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalPivotKernelInternal

/-! The actual mass projections onto a core and its endpoint overlay
commute. The endpoint discrepancy lies in the overlay and is annihilated
by the core projection. -/

public section

open Set TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

private theorem projected_pair_unique {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : V →L[ℝ] H) (hk : Function.Injective K) (W : Submodule ℝ V)
    (x y : W) (h : ∀ v : W,⟪K v.val,K x.val⟫_ℝ=⟪K v.val,K y.val⟫_ℝ) : x=y := by
  let d := x-y
  have hd : K d.val=K x.val-K y.val := map_sub K _ _
  have hz : ⟪K d.val,K d.val⟫_ℝ=0 := by
    conv_lhs => rhs; rw [hd]
    rw [inner_sub_right,h d,sub_self]
  have he : K d.val=K 0 := (inner_self_eq_zero.mp hz).trans (map_zero K).symm
  exact sub_eq_zero.mp (show d=0 from Subtype.ext (hk he))

theorem PlaneNVBMeshV2.localEndpointProjectors_commute_internal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (h : planeNVBConformingFESubmoduleInternal p M≤planeNVBConformingFESubmoduleInternal p N)
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    let P := M.massProjectorInternal p
    let Q := N.massProjectorInternal p
    P (Q x).val=P x ∧ (Q (P x).val).val=(P x).val := by
  intro P Q
  let K := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  have he : P (Q x).val=P x := by
    apply projected_pair_unique K (spatialH10ValueContinuousInternal_injective ⟨2,Nat.zero_lt_succ 1⟩ Ω) _ _ _
    intro d
    let e : planeNVBConformingFESubmoduleInternal p N := ⟨d.val,h d.property⟩
    have h₁ : ⟪K d.val,K (P (Q x).val).val⟫_ℝ=⟪K d.val,K (Q x).val⟫_ℝ := M.localMassProjector_pair_internal p _ d
    have h₂ : ⟪K d.val,K (Q x).val⟫_ℝ=⟪K d.val,K x⟫_ℝ := N.localMassProjector_pair_internal p x e
    have h₃ : ⟪K d.val,K (P x).val⟫_ℝ=⟪K d.val,K x⟫_ℝ := M.localMassProjector_pair_internal p x d
    exact h₁.trans (h₂.trans h₃.symm)
  let v : planeNVBConformingFESubmoduleInternal p N := ⟨(P x).val,h (P x).property⟩
  exact ⟨he,congrArg Subtype.val (N.localMassProjector_fixes_internal p v)⟩

theorem PlaneNVBMeshV2.localEndpointDiscrepancy_internal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (h : planeNVBConformingFESubmoduleInternal p M≤planeNVBConformingFESubmoduleInternal p N)
    (C : ℝ) (hs : N.localMassProjectorStableInternal p C) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    let P := M.massProjectorInternal p
    let Q := N.massProjectorInternal p
    let d := (Q x).val-(P x).val
    d∈planeNVBConformingFESubmoduleInternal p N ∧ P d=0 ∧ ‖d‖≤C*‖x-(P x).val‖ := by
  intro P Q d
  have hcom := M.localEndpointProjectors_commute_internal N p h x
  have hf := M.localMassProjector_fixes_internal p (P x)
  have hz : P d=0 := (map_sub P _ _).trans (sub_eq_zero.mpr (hcom.1.trans hf.symm))
  have he : ((Q (x-(P x).val)).val)=d :=
    (congrArg Subtype.val (map_sub Q x (P x).val)).trans (congrArg ((Q x).val-·) hcom.2)
  exact ⟨Submodule.sub_mem _ (Q x).property (h (P x).property),hz,
    (congrArg norm he.symm).le.trans (hs (x-(P x).val))⟩

end SpaceTimeOptimality.Optimality
