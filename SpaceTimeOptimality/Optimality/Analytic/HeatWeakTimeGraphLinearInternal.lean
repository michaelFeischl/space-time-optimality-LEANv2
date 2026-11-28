module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VNormedSpaceInstance

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCompleteInternal
public import Mathlib.MeasureTheory.Function.Holder

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Canonical scalar multiplication on the time `L²(V*)` alias. -/
noncomputable instance instNormedSpaceHeatTimeL2VDualInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    NormedSpace ℝ (HeatTimeL2VDual n Ω tEnd) := by
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  change NormedSpace ℝ
    (Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)))
  infer_instance

/-- The exact integrated dual pairing is additive in its dual argument. -/
theorem heatTimeDualPairingInternal_add_left
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du₁ du₂ : HeatTimeL2VDual n Ω tEnd)
    (u : HeatTimeL2V n Ω tEnd) :
    heatTimeDualPairingInternal n Ω tEnd (du₁ + du₂) u =
      heatTimeDualPairingInternal n Ω tEnd du₁ u +
        heatTimeDualPairingInternal n Ω tEnd du₂ u := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let pair := (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
    (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2
  calc
    _ = pair (du₁ + du₂) u := heatTimeDualPairingInternal_eq_lpPairing n Ω tEnd _ _
    _ = pair du₁ u + pair du₂ u := by
      have h := congrArg (fun f : HeatTimeL2V n Ω tEnd →L[ℝ] ℝ => f u)
        (map_add pair du₁ du₂)
      have heval : (pair du₁ + pair du₂) u =
          pair du₁ u + pair du₂ u := by
        exact ContinuousLinearMap.add_apply (pair du₁) (pair du₂) u
      exact h.trans heval
    _ = _ := by rw [← heatTimeDualPairingInternal_eq_lpPairing,
      ← heatTimeDualPairingInternal_eq_lpPairing]

/-- The exact integrated dual pairing is homogeneous in its dual argument. -/
theorem heatTimeDualPairingInternal_smul_left
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) (du : HeatTimeL2VDual n Ω tEnd)
    (u : HeatTimeL2V n Ω tEnd) :
    heatTimeDualPairingInternal n Ω tEnd (a • du) u =
      a • heatTimeDualPairingInternal n Ω tEnd du u := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let pair := (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
    (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2
  calc
    _ = pair (a • du) u := heatTimeDualPairingInternal_eq_lpPairing n Ω tEnd _ _
    _ = a • pair du u := by
      have h := congrArg (fun f : HeatTimeL2V n Ω tEnd →L[ℝ] ℝ => f u)
        (map_smul pair a du)
      have heval : (a • pair du) u = a • pair du u := by
        exact smul_apply (pair du) a u
      exact h.trans heval
    _ = _ := by rw [← heatTimeDualPairingInternal_eq_lpPairing]

/-- The exact time pivot preserves addition on the full `L²(V)` carrier. -/
theorem heatTimePivotLpInternal_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u v : HeatTimeL2V n Ω tEnd) :
    heatTimePivotLpInternal n Ω tEnd (u + v) =
      heatTimePivotLpInternal n Ω tEnd u +
        heatTimePivotLpInternal n Ω tEnd v := by
  rw [heatTimePivotLpInternal_eq_compLpL,
    heatTimePivotLpInternal_eq_compLpL,
    heatTimePivotLpInternal_eq_compLpL]
  exact map_add _ u v

/-- The exact time pivot preserves real scalar multiplication. -/
theorem heatTimePivotLpInternal_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) (u : HeatTimeL2V n Ω tEnd) :
    heatTimePivotLpInternal n Ω tEnd (a • u) =
      a • heatTimePivotLpInternal n Ω tEnd u := by
  rw [heatTimePivotLpInternal_eq_compLpL,
    heatTimePivotLpInternal_eq_compLpL]
  exact map_smul _ a u

/-- The integral characterization recovers the original compact-test
pairing relation without unfolding the imported predicate. -/
private theorem hasHeatWeakTimeDerivativeInternal_iff_pairings
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (du : HeatTimeL2VDual n Ω tEnd) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u du ↔
      ∀ φ : TestFunction
          (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        ∀ v : SpatialH10 n Ω,
          heatTimeDualPairingInternal n Ω tEnd du
            (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
            - heatTimeDualPairingInternal n Ω tEnd (heatTimePivotLpInternal n Ω tEnd u)
              (heatTimeTestVectorInternal n Ω tEnd (deriv φ)
                (φ.contDiff.continuous_deriv (by simp))
                φ.hasCompactSupport.deriv v) := by
  rw [hasHeatWeakTimeDerivativeInternal_iff_integrals]
  simp only [← heatTimeDualPairingInternal_eq_integral]

/-- The exact weak time-derivative relation is additive on both full `L²`
carriers. -/
theorem hasHeatWeakTimeDerivativeInternal_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    {u₁ u₂ : HeatTimeL2V n Ω tEnd}
    {du₁ du₂ : HeatTimeL2VDual n Ω tEnd}
    (h₁ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u₁ du₁)
    (h₂ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u₂ du₂) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd (u₁ + u₂) (du₁ + du₂) := by
  apply (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd _ _).2
  intro φ v
  let test := heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v
  let dtest := heatTimeTestVectorInternal n Ω tEnd (deriv φ)
    (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv v
  have h₁' := (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd u₁ du₁).1 h₁ φ v
  have h₂' := (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd u₂ du₂).1 h₂ φ v
  change heatTimeDualPairingInternal n Ω tEnd (du₁ + du₂) test =
    - heatTimeDualPairingInternal n Ω tEnd
      (heatTimePivotLpInternal n Ω tEnd (u₁ + u₂)) dtest
  rw [heatTimeDualPairingInternal_add_left, heatTimePivotLpInternal_add,
    heatTimeDualPairingInternal_add_left, h₁', h₂', neg_add]

/-- The exact weak time-derivative relation is homogeneous over `ℝ`. -/
theorem hasHeatWeakTimeDerivativeInternal_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) {u : HeatTimeL2V n Ω tEnd}
    {du : HeatTimeL2VDual n Ω tEnd}
    (h : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd (a • u) (a • du) := by
  apply (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd _ _).2
  intro φ v
  let test := heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v
  let dtest := heatTimeTestVectorInternal n Ω tEnd (deriv φ)
    (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv v
  have h' := (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd u du).1 h φ v
  change heatTimeDualPairingInternal n Ω tEnd (a • du) test =
    - heatTimeDualPairingInternal n Ω tEnd
      (heatTimePivotLpInternal n Ω tEnd (a • u)) dtest
  rw [heatTimeDualPairingInternal_smul_left, heatTimePivotLpInternal_smul,
    heatTimeDualPairingInternal_smul_left, h', smul_neg]

/-- The zero pair satisfies the exact weak derivative relation. -/
theorem hasHeatWeakTimeDerivativeInternal_zero
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd 0 0 := by
  have hpivot : heatTimePivotLpInternal n Ω tEnd
      (0 : HeatTimeL2V n Ω tEnd) = 0 := by
    simpa using heatTimePivotLpInternal_smul n Ω tEnd 0
      (0 : HeatTimeL2V n Ω tEnd)
  have hpair (test : HeatTimeL2V n Ω tEnd) :
      heatTimeDualPairingInternal n Ω tEnd
        (0 : HeatTimeL2VDual n Ω tEnd) test = 0 := by
    simpa using heatTimeDualPairingInternal_smul_left n Ω tEnd 0
      (0 : HeatTimeL2VDual n Ω tEnd) test
  apply (hasHeatWeakTimeDerivativeInternal_iff_pairings n Ω tEnd _ _).2
  intro φ v
  rw [hpair, hpivot, hpair, neg_zero]

/-- Negating both components preserves the exact weak derivative relation. -/
theorem hasHeatWeakTimeDerivativeInternal_neg
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    {u : HeatTimeL2V n Ω tEnd}
    {du : HeatTimeL2VDual n Ω tEnd}
    (h : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd (-u) (-du) := by
  simpa only [neg_one_smul] using
    hasHeatWeakTimeDerivativeInternal_smul n Ω tEnd (-1) h

/-- The complete pair graph is a real linear subspace of the product of
the two canonical time `L²` carriers. -/
@[expose] noncomputable def heatWeakTimeDerivativePairsSubmoduleInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    Submodule ℝ (HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd) where
  carrier := {p | HasHeatWeakTimeDerivativeInternal n Ω tEnd p.1 p.2}
  zero_mem' := hasHeatWeakTimeDerivativeInternal_zero n Ω tEnd
  add_mem' := by
    intro p q hp hq
    exact hasHeatWeakTimeDerivativeInternal_add n Ω tEnd hp hq
  smul_mem' := by
    intro a p hp
    exact hasHeatWeakTimeDerivativeInternal_smul n Ω tEnd a hp

/-- The submodule carrier is exactly the complete pair graph predicate. -/
theorem heatWeakTimeDerivativePairsSubmoduleInternal_carrier
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    (heatWeakTimeDerivativePairsSubmoduleInternal n Ω tEnd :
      Set (HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd)) =
        {p | HasHeatWeakTimeDerivativeInternal n Ω tEnd p.1 p.2} := rfl

end SpaceTimeOptimality.Optimality
