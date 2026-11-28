module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGraphTrialInternal

/-! The unique continuous V-valued representative depends linearly on the
homogeneous trial even when it is supplied in Hilbert graph coordinates. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω₁" => domain.openDomain
local notation "V₁" => SpatialH10 n₁ Ω₁

/-- Every member of the homogeneous graph subspace comes from a unique
actual trial on the given mesh, including its selected H trace. -/
theorem oneDimGraphPoint_existsUnique_trial_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ x : oneDimHomogeneousGraphTrialInternal Q p k,
      ∃! v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k,
        oneDimRadauTrialInitialHTrace domain roots T Q p k v=0 ∧
        heatAmbientGraphPointInternal n₁ Ω₁ T (oneDimRadauTrialAmbientX_internal domain roots T Q p k v)=x.val := by
  let : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro x
  obtain ⟨v,hz,he⟩ := (oneDimHomogeneousGraphTrial_mem_iff_internal Q p k x).mp x.property
  refine ⟨v,⟨hz,he⟩,?_⟩
  rintro w ⟨_,hw⟩
  have hvw := congrArg (fun z : HeatAmbientGraphCoordinatesInternal n₁ Ω₁ T => z.fst.snd) (hw.trans he.symm)
  have hv := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k v
  have hww := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k w
  exact Subtype.ext (Subtype.ext (hww.symm.trans (hvw.trans hv)))

/-- Every graph trial has a physical L²(V) coordinate and a unique continuous
representative of this coordinate. Addition and scalar multiplication respect
that representative on the full closed time interval. -/
noncomputable def oneDimGraphTrialContinuousLinearInternal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimHomogeneousGraphTrialInternal Q p k →ₗ[ℝ] C(Icc (0:ℝ) T.val,V₁) := by
  let : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let W := oneDimHomogeneousGraphTrialInternal Q p k
  let v (x : W) := (oneDimGraphPoint_existsUnique_trial_internal Q p k x).choose
  let f (x : W) := oneDimRadauTrialContinuousRepresentative domain roots T Q p k (v x)
  have hv (x : W) : (v x).val.val=x.val.fst.snd := by
    have h := (oneDimGraphPoint_existsUnique_trial_internal Q p k x).choose_spec.1.2
    exact (oneDimRadauTrialAmbientX_value_internal domain roots T Q p k (v x)).symm.trans
      (congrArg (fun z : HeatAmbientGraphCoordinatesInternal n₁ Ω₁ T => z.fst.snd) h)
  have ha (x : W) := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k (v x) (f x)).mp rfl
  refine {toFun := f, map_add' := ?_, map_smul' := ?_}
  · intro x y
    symm
    apply (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k (v (x+y)) (f x+f y)).mpr
    have hz : (v (x+y)).val.val=(v x).val.val+(v y).val.val := by rw [hv,hv,hv]; rfl
    rw [hz]
    filter_upwards [ha x,ha y,Lp.coeFn_add (v x).val.val (v y).val.val] with t hx hy h
    intro ht
    rw [ContinuousMap.add_apply,hx ht,hy ht,h,Pi.add_apply]
  · intro r x
    symm
    apply (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k (v (r•x)) (r•f x)).mpr
    have hz : (v (r•x)).val.val=r•(v x).val.val := by rw [hv,hv]; rfl
    rw [hz]
    filter_upwards [ha x,Lp.coeFn_smul r (v x).val.val] with t hx h
    intro ht
    rw [ContinuousMap.smul_apply,hx ht,h,Pi.smul_apply]

theorem oneDimGraphTrialContinuousLinear_apply_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ x : oneDimHomogeneousGraphTrialInternal Q p k, oneDimGraphTrialContinuousLinearInternal Q p k x =
      oneDimRadauTrialContinuousRepresentative domain roots T Q p k (oneDimGraphPoint_existsUnique_trial_internal Q p k x).choose := by
  intro x
  rfl

end SpaceTimeOptimality.Optimality
