module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphResidualBoundInternal

/-! Closedness of the heat operator range on the complete graph pairs with
zero initial trace. The norm on those pairs is the ordinary product norm. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "F" => Lp V 2 μT
local notation "W" => heatWeakTimeDerivativePairsSubmoduleInternal n Ω T

noncomputable def heatWeakPairValueLinearInternal : W →ₗ[ℝ] HeatWeakTimeGraphInternal n Ω T where
  toFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Initial H trace is bounded on the complete distributional pair graph. -/
noncomputable def heatWeakPairInitialTraceCLMInternal : W →L[ℝ] SpatialL2 n Ω := by
  let A := (heatWeakTimeGraphTraceZeroLinearInternal n Ω T).comp (heatWeakPairValueLinearInternal n Ω T)
  let L := ‖spatialH10ValueContinuousInternal n Ω‖^2/T.val
  have hL : 0≤L := div_nonneg (sq_nonneg _) T.property.le
  apply A.mkContinuous (Real.sqrt (L+2))
  intro x
  let g := heatWeakPairValueLinearInternal n Ω T x
  have hd := ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g x.val.2).mp x.property).symm
  have h := heatWeakTimeGraph_selectedHTrace_zero_bound_internal n Ω T g
  change ‖A x‖^2≤‖spatialH10ValueContinuousInternal n Ω‖^2*‖x.val.1‖^2/T.val+
    (‖(show Lp D 2 μT from heatWeakTimeGraphDerivativeInternal n Ω T g)‖^2+‖x.val.1‖^2) at h
  rw [hd,mul_div_right_comm] at h
  have hf : ‖x.val.1‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x.val) 2
  have hw : ‖x.val.2‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x.val) 2
  have hh : 0≤L+2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hh]
  change ‖A x‖^2 ≤ L*‖x.val.1‖^2+(‖x.val.2‖^2+‖x.val.1‖^2) at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hf hL) (add_le_add hw hf)).trans_eq (by ring))

/-- On zero-trace graph pairs the Riesz representative of the residual is
the Riesz-inverted derivative plus the time-dependent field. -/
noncomputable def heatWeakHomogeneousPairOperatorInternal : (heatWeakPairInitialTraceCLMInternal n Ω T).ker →L[ℝ] F :=
  let R := heatTimeRieszInverseInternal n Ω T
  let fst := ContinuousLinearMap.fst ℝ F (Lp D 2 μT)
  let snd := ContinuousLinearMap.snd ℝ F (Lp D 2 μT)
  (R.comp snd+fst).comp ((heatWeakTimeDerivativePairsSubmoduleInternal n Ω T).subtypeL.comp (heatWeakPairInitialTraceCLMInternal n Ω T).ker.subtypeL)

private theorem closed_range_of_norm_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (A : X →L[ℝ] E)
    (h : ∀ x, ‖x‖ ≤ ‖A x‖) : IsClosed (Set.range A) := by
  have ha : AntilipschitzWith 1 A := A.antilipschitz_of_bound (fun x => by simpa only [NNReal.coe_one,one_mul] using h x)
  exact ha.isClosed_range A.uniformContinuous

theorem heatWeakHomogeneousPairOperator_closed_range_internal :
    IsClosed (Set.range (heatWeakHomogeneousPairOperatorInternal n Ω T)) := by
  let A := heatWeakHomogeneousPairOperatorInternal n Ω T
  let : CompleteSpace W := (isClosed_heatWeakTimeDerivativeInternal n Ω T).completeSpace_coe
  let : CompleteSpace (heatWeakPairInitialTraceCLMInternal n Ω T).ker :=
    (heatWeakPairInitialTraceCLMInternal n Ω T).isClosed_ker.completeSpace_coe
  change IsClosed (Set.range A)
  refine closed_range_of_norm_le (X:= ↥(heatWeakPairInitialTraceCLMInternal n Ω T).ker) (E:=F) A ?_
  intro x
  let g := heatWeakPairValueLinearInternal n Ω T x.val
  let z := heatWeakGraphCoordinateLinearInternal n Ω T g
  have hd : z.fst.fst=x.val.val.2 :=
    ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g x.val.val.2).mp x.val.property).symm
  have h₀ : z.snd=0 := x.property
  have h := heatWeakGraph_norm_le_residual_internal n Ω T g h₀
  have hn : ‖heatAmbientGraphBilinearInternal n Ω T z‖=‖A x‖ := by
    change ‖innerSL ℝ (heatTimeRieszInverseInternal n Ω T z.fst.fst+z.fst.snd)‖=_
    rw [innerSL_apply_norm,hd]
    rfl
  have h₁ : ‖z.fst‖≤‖z‖ := WithLp.norm_fst_le (p:=2) (α:=WithLp 2 (Lp D 2 μT × F)) (β:=SpatialL2 n Ω) z
  have h₂ : ‖x.val.val.2‖≤‖z‖ := hd ▸ (WithLp.norm_fst_le (p:=2) (α:=Lp D 2 μT) (β:=F) z.fst).trans h₁
  have h₃ : ‖x.val.val.1‖≤‖z‖ := (WithLp.norm_snd_le (p:=2) (α:=Lp D 2 μT) (β:=F) z.fst).trans h₁
  exact (max_le h₃ h₂).trans (h.trans_eq hn)

end SpaceTimeOptimality.Optimality
