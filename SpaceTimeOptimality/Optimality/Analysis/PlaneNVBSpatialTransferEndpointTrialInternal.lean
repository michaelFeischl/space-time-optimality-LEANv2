module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationAffineInternal

/-! The actual endpoint-corrected polynomial belongs to the three-neighbor
planar realization and takes the two consecutive-core projection traces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

noncomputable def planeNVBSpatialTransferEndpointTrialInternal
    (L M R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (a₀ b : ℝ)
    (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)) :
    PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :=
  let P := M.localAmbientMassProjectorInternal p
  let wL := PolynomialModule.eval a₀ W
  let wR := PolynomialModule.eval b W
  let dL := (L.overlay M).localAmbientMassProjectorInternal p wL-P wL
  let dR := (M.overlay R).localAmbientMassProjectorInternal p wR-P wR
  PolynomialModule.map ℝ P.toLinearMap W+oneDimDirichletAffineCorrectionInternal a₀ b dL dR

theorem planeNVBSpatialTransferEndpointTrial_spec_internal
    (L M R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (a₀ b : ℝ) (hab : a₀<b)
    (k : ℕ) (hk : 1≤k) (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hW : ∀ l,k<l → W.coeff l=0) :
    let Q := planeNVBSpatialTransferEndpointTrialInternal L M R p a₀ b W
    let U := (L.overlay M).overlay R
    (∀ l,k<l → Q.coeff l=0) ∧
      (∀ t : ℝ,PolynomialModule.eval t Q∈planeNVBConformingFESubmoduleInternal p U) ∧
      PolynomialModule.eval a₀ Q=(L.overlay M).localAmbientMassProjectorInternal p (PolynomialModule.eval a₀ W) ∧
      PolynomialModule.eval b Q=(M.overlay R).localAmbientMassProjectorInternal p (PolynomialModule.eval b W) := by
  intro Q U
  let S := planeNVBConformingFESubmoduleInternal (Ω₂:=Ω) (a:=a) p
  let P := M.localAmbientMassProjectorInternal p
  let PL := (L.overlay M).localAmbientMassProjectorInternal p
  let PR := (M.overlay R).localAmbientMassProjectorInternal p
  let wL := PolynomialModule.eval a₀ W
  let wR := PolynomialModule.eval b W
  let dL := PL wL-P wL
  let dR := PR wR-P wR
  let c := oneDimDirichletAffineCorrectionInternal a₀ b dL dR
  have spec := oneDimDirichletAffineCorrection_spec_internal a₀ b hab dL dR
  have he (t) : PolynomialModule.eval t Q=P (PolynomialModule.eval t W)+PolynomialModule.eval t c :=
    (map_add (PolynomialModule.eval t) _ _).trans (congrArg (·+PolynomialModule.eval t c) (PolynomialModule.eval_map ℝ P.toLinearMap W t))
  have spaces := L.localEndpointOverlaySpaces_internal M R p
  have core : S M≤S U := spaces.1.trans spaces.2.2.1
  have hcore (v) : P v∈S U := core (M.massProjectorInternal p v).property
  have left : dL∈S U := Submodule.sub_mem _ (spaces.2.2.1 ((L.overlay M).massProjectorInternal p wL).property) (hcore wL)
  have right : dR∈S U := Submodule.sub_mem _ (spaces.2.2.2 ((M.overlay R).massProjectorInternal p wR).property) (hcore wR)
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    change (PolynomialModule.map ℝ P.toLinearMap W+c).coeff l=0
    rw [PolynomialModule.coeff_add,Finsupp.add_apply]
    change P (W.coeff l)+c.coeff l=0
    rw [hW l hl,map_zero,zero_add]
    exact spec.1 l (lt_of_le_of_lt hk hl)
  · intro t
    rw [he]
    apply Submodule.add_mem _ (hcore _)
    change PolynomialModule.eval t c∈S U
    rw [show PolynomialModule.eval t c=_ from spec.2.2.2.1 t]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ left) (Submodule.smul_mem _ _ right)
  · rw [he,show PolynomialModule.eval a₀ c=dL from spec.2.1]
    change P wL+(PL wL-P wL)=PL wL
    abel
  · rw [he,show PolynomialModule.eval b c=dR from spec.2.2.1]
    change P wR+(PR wR-P wR)=PR wR
    abel

end SpaceTimeOptimality.Optimality
