module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphValuesSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphAddCommGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphModuleInstance

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceActualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphLinearInternal

/-!
# Linearity of the selected zero-time H trace on the value-only weak graph
-/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Addition of actual weak-time graph values, with the derivative witness
provided by linearity of the complete compact-test relation. -/
@[expose] noncomputable def heatWeakTimeGraphAddInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u v : HeatWeakTimeGraphInternal n Ω tEnd) :
    HeatWeakTimeGraphInternal n Ω tEnd := by
  let du := Classical.choose u.property
  let dv := Classical.choose v.property
  have hdu := Classical.choose_spec u.property
  have hdv := Classical.choose_spec v.property
  exact ⟨u.val + v.val,
    ⟨du + dv, hasHeatWeakTimeDerivativeInternal_add n Ω tEnd hdu hdv⟩⟩

/-- Scalar multiplication of actual weak-time graph values. -/
@[expose] noncomputable def heatWeakTimeGraphSmulInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    HeatWeakTimeGraphInternal n Ω tEnd := by
  let du := Classical.choose u.property
  have hdu := Classical.choose_spec u.property
  exact ⟨a • u.val,
    ⟨a • du, hasHeatWeakTimeDerivativeInternal_smul n Ω tEnd a hdu⟩⟩

/-- The zero-time value of the unique continuous H representative of the
actual value-only weak graph member. -/
@[expose] noncomputable def heatWeakTimeGraphTraceZeroInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) : SpatialL2 n Ω :=
  (Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u))
    ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩

/-- The trace is exactly the zero-time value of the selected unique path. -/
theorem heatWeakTimeGraphTraceZeroInternal_eq_choice
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    heatWeakTimeGraphTraceZeroInternal n Ω tEnd u =
      (Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u))
        ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩ := rfl

private theorem heatWeakTimeGraphValueHInternal_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u v : HeatWeakTimeGraphInternal n Ω tEnd) :
    heatWeakTimeGraphValueHInternal n Ω tEnd
      (heatWeakTimeGraphAddInternal n Ω tEnd u v) =
      heatWeakTimeGraphValueHInternal n Ω tEnd u +
        heatWeakTimeGraphValueHInternal n Ω tEnd v := by
  apply Lp.ext
  filter_upwards [heatWeakTimeGraphValueHInternal_ae n Ω tEnd
      (heatWeakTimeGraphAddInternal n Ω tEnd u v),
    heatWeakTimeGraphValueHInternal_ae n Ω tEnd u,
    heatWeakTimeGraphValueHInternal_ae n Ω tEnd v,
    Lp.coeFn_add u.val v.val,
    Lp.coeFn_add (heatWeakTimeGraphValueHInternal n Ω tEnd u)
      (heatWeakTimeGraphValueHInternal n Ω tEnd v)]
      with t hsum hu hv hval hH
  rw [hsum, hH]
  simp only [Pi.add_apply]
  rw [hu, hv]
  change (spatialH10ValueContinuousInternal n Ω)
      ((show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from u.val + v.val) t) =
    (spatialH10ValueContinuousInternal n Ω)
      ((show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from u.val) t) +
      (spatialH10ValueContinuousInternal n Ω)
        ((show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from v.val) t)
  have hval' :
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from u.val + v.val) t =
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from u.val) t +
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from v.val) t := hval
  rw [hval', map_add]

private theorem heatWeakTimeGraphValueHInternal_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    heatWeakTimeGraphValueHInternal n Ω tEnd
      (heatWeakTimeGraphSmulInternal n Ω tEnd a u) =
      a • heatWeakTimeGraphValueHInternal n Ω tEnd u := by
  apply Lp.ext
  filter_upwards [heatWeakTimeGraphValueHInternal_ae n Ω tEnd
      (heatWeakTimeGraphSmulInternal n Ω tEnd a u),
    heatWeakTimeGraphValueHInternal_ae n Ω tEnd u,
    Lp.coeFn_smul a u.val,
    Lp.coeFn_smul a (heatWeakTimeGraphValueHInternal n Ω tEnd u)]
      with t hs hu hval hH
  rw [hs, hH]
  simp only [Pi.smul_apply]
  rw [hu]
  change (spatialH10ValueContinuousInternal n Ω)
      ((show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from a • u.val) t) =
    a • (spatialH10ValueContinuousInternal n Ω)
      ((show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from u.val) t)
  have hval' :
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from a • u.val) t =
        a • (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from u.val) t := hval
  rw [hval', map_smul]

/-- The selected zero-time H value is additive for the actual graph sum. -/
theorem heatWeakTimeGraphTraceZeroInternal_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u v : HeatWeakTimeGraphInternal n Ω tEnd) :
    heatWeakTimeGraphTraceZeroInternal n Ω tEnd
      (heatWeakTimeGraphAddInternal n Ω tEnd u v) =
      heatWeakTimeGraphTraceZeroInternal n Ω tEnd u +
        heatWeakTimeGraphTraceZeroInternal n Ω tEnd v := by
  let U := Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u)
  let V := Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd v)
  let W := Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd
    (heatWeakTimeGraphAddInternal n Ω tEnd u v))
  have hU := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u)).1
  have hV := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd v)).1
  have hW := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd
      (heatWeakTimeGraphAddInternal n Ω tEnd u v))).2
  have hUV : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
      ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
        (U + V) ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
          (heatWeakTimeGraphValueHInternal n Ω tEnd
            (heatWeakTimeGraphAddInternal n Ω tEnd u v)) t := by
    filter_upwards [hU, hV,
      Lp.coeFn_add (heatWeakTimeGraphValueHInternal n Ω tEnd u)
        (heatWeakTimeGraphValueHInternal n Ω tEnd v)] with t hu hv hval ht
    rw [ContinuousMap.add_apply, hu ht, hv ht]
    rw [heatWeakTimeGraphValueHInternal_add n Ω tEnd u v, hval]
    rfl
  have hEq : U + V = W := hW (U + V) hUV
  have h0 := congrArg (fun F : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) =>
    F ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩) hEq
  simpa only [ContinuousMap.add_apply, heatWeakTimeGraphTraceZeroInternal, U, V, W]
    using h0.symm

/-- The selected zero-time H value is homogeneous for the actual graph
scalar multiple. -/
theorem heatWeakTimeGraphTraceZeroInternal_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (a : ℝ) (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    heatWeakTimeGraphTraceZeroInternal n Ω tEnd
      (heatWeakTimeGraphSmulInternal n Ω tEnd a u) =
      a • heatWeakTimeGraphTraceZeroInternal n Ω tEnd u := by
  let U := Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u)
  let W := Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd
    (heatWeakTimeGraphSmulInternal n Ω tEnd a u))
  have hU := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd u)).1
  have hW := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd
      (heatWeakTimeGraphSmulInternal n Ω tEnd a u))).2
  have hAU : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
      ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
        (a • U) ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
          (heatWeakTimeGraphValueHInternal n Ω tEnd
            (heatWeakTimeGraphSmulInternal n Ω tEnd a u)) t := by
    filter_upwards [hU,
      Lp.coeFn_smul a (heatWeakTimeGraphValueHInternal n Ω tEnd u)]
      with t hu hval ht
    rw [ContinuousMap.smul_apply, hu ht]
    rw [heatWeakTimeGraphValueHInternal_smul n Ω tEnd a u, hval]
    rfl
  have hEq : a • U = W := hW (a • U) hAU
  have h0 := congrArg (fun F : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) =>
    F ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩) hEq
  simpa only [ContinuousMap.smul_apply, heatWeakTimeGraphTraceZeroInternal, U, W]
    using h0.symm

/-- The selected zero-time H trace as a linear map on the actual value-only
weak-time graph. -/
@[expose] noncomputable def heatWeakTimeGraphTraceZeroLinearInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    HeatWeakTimeGraphInternal n Ω tEnd →ₗ[ℝ] SpatialL2 n Ω where
  toFun := heatWeakTimeGraphTraceZeroInternal n Ω tEnd
  map_add' := by
    intro u v
    have h : u + v = heatWeakTimeGraphAddInternal n Ω tEnd u v :=
      Subtype.ext rfl
    rw [h]
    exact heatWeakTimeGraphTraceZeroInternal_add n Ω tEnd u v
  map_smul' := by
    intro a u
    have h : a • u = heatWeakTimeGraphSmulInternal n Ω tEnd a u :=
      Subtype.ext rfl
    rw [h]
    exact heatWeakTimeGraphTraceZeroInternal_smul n Ω tEnd a u

/-- The linear map evaluates to the same selected zero-time H value. -/
theorem heatWeakTimeGraphTraceZeroLinearInternal_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    (heatWeakTimeGraphTraceZeroLinearInternal n Ω tEnd) u =
      heatWeakTimeGraphTraceZeroInternal n Ω tEnd u := rfl

end SpaceTimeOptimality.Optimality
