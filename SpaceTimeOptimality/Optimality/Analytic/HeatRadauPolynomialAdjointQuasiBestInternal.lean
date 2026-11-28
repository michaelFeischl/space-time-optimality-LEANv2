module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointConsistencyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousRadauInfSupTransferInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialDifferenceInternal

/-! Direct proof of quasi-best approximation for the selected 1D Radau
solution from the physical augmented stability estimate. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

private theorem homogeneous_bound (γ b : ℝ) (hb : 0≤b) (hγ : OneDimAugmentedRadauInfSupInternal Q p k γ)
    (e : Trial) (he : oneDimRadauTrialInitialHTrace domain roots T Q p k e=0)
    (hz : ∀ z : TestR, |oneDimOrdinaryRadauResidualInternal Q p k e z| ≤ b*‖z.val‖) :
    γ*‖heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q p k e)‖ ≤ b := by
  have hd := (oneDimRadauTrialInitialHTrace_eq_zero_iff_V_zero_internal domain roots T Q p k e).mp he
  have h := hγ e
  dsimp only at h
  rw [hd,norm_zero,mul_zero,add_zero] at h
  apply h.trans
  apply csSup_le (Set.insert_nonempty ..)
  intro r hr
  rcases hr with h0 | ⟨v,z,hvz,rfl⟩
  · exact h0 ▸ hb
  · rw [he,inner_zero_left,zero_add]
    have h1 : ‖z.val‖≤1 := by nlinarith [sq_nonneg ‖v.val.value.val‖,norm_nonneg z.val]
    exact (hz z).trans ((mul_le_mul_of_nonneg_left h1 hb).trans_eq (mul_one b))

/-- The uniform source quasi-best constant is 1+2 Cₖ/γ. Here Cₖ bounds
R⋆ and 2 is the continuity bound for the common graph bilinear form. The
only meshwise stability input is the augmented source estimate. -/
theorem oneDimRadauPolynomialAdjoint_quasiBest_internal
    (P : OneDimSpaceTimeMesh domain roots T) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (hP : P.IsAdmissible Cg Cr) (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P)
    (γ : ℝ) (hγ : 0<γ) (hstab : OneDimAugmentedRadauInfSupInternal M.val p k γ)
    (u₀ : SpatialH10 n₁ Ω) (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    OneDimCitedQuasiBestAtInternal P p k Cg Cr hP (1+2*heatRadauAdjointOperatorBoundInternal (k.val-2)/γ) M u₀ f := by
  intro hu₀ u hu w hw
  let B := heatAmbientGraphBilinearInternal n₁ Ω T
  let A := oneDimRadauTrialAmbientX_internal domain roots T M.val p k
  let Z := fun z => heatAmbientGraphPointInternal n₁ Ω T (A z)
  let C := heatRadauAdjointOperatorBoundInternal (k.val-2)
  let X := heatAmbientGraphPointInternal n₁ Ω T u
  let s := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
  have hC : 0≤C := (heatRadauAdjointOperatorBoundInternal_pos _).le
  have hs := (oneDimRadauSolution_iff domain roots T p k Cg Cr P hP M f u₀.value.val s).mpr rfl
  have htr := oneDimRadauCollocationEquation_initialTrace_of_reachable domain roots T P M.val p k f u₀.value.val s M.property.1 ⟨u₀,hu₀,rfl⟩ hs
  obtain ⟨e,he,_,_⟩ := oneDimRadauTrial_difference_internal M.val p k s w
  have hvalue (z) : (A z).val.1=z.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T M.val p k z
  have hsub : Z e=Z s-Z w := heatAmbientGraphPoint_sub_internal n₁ Ω T (A s) (A w) (A e)
    ((hvalue e).trans (he.trans (congrArg₂ (·-·) (hvalue s).symm (hvalue w).symm)))
  have htrace (z) : (Z z).snd=oneDimRadauTrialInitialHTrace domain roots T M.val p k z :=
    oneDimRadauTrial_graphTrace_eq_initial_internal M.val p k z
  have h0 : oneDimRadauTrialInitialHTrace domain roots T M.val p k e=0 := by
    calc
      _ = (Z e).snd := (htrace e).symm
      _ = (Z s-Z w).snd := congrArg (fun x : HeatAmbientGraphCoordinatesInternal n₁ Ω T => x.snd) hsub
      _ = (Z s).snd-(Z w).snd := rfl
      _ = 0 := by rw [htrace s,htrace w,htr,hw,sub_self]
  let b := 2*C*‖X-Z w‖
  have hb : 0≤b := mul_nonneg (mul_nonneg zero_le_two hC) (norm_nonneg _)
  have h := homogeneous_bound M.val p k γ b hb hstab e h0 (fun z => by
    obtain ⟨v,hv,hform,hconsistent⟩ := oneDimRadauPolynomialAdjoint_consistency_internal M.val p k f u₀.value.val u hu s hs z
    have hid : oneDimOrdinaryRadauResidualInternal M.val p k e z = B (X-Z w) v := by
      have sub (x y : HeatAmbientGraphCoordinatesInternal n₁ Ω T) : B (x-y) v = B x v-B y v := by
        rw [map_sub]
        rfl
      calc
        _ = B (Z e) v := hform e
        _ = B (Z s-Z w) v := congrArg (fun x => B x v) hsub
        _ = B (Z s) v-B (Z w) v := sub _ _
        _ = B X v-B (Z w) v := congrArg (fun r => r-B (Z w) v) hconsistent
        _ = _ := (sub _ _).symm
    rw [hid,← Real.norm_eq_abs]
    calc
      _ ≤ ‖B (X-Z w)‖*‖v‖ := (B (X-Z w)).le_opNorm v
      _ ≤ (2*‖X-Z w‖)*(C*‖z.val‖) := mul_le_mul (heatAmbientGraphBilinear_norm_le_internal n₁ Ω T _) hv (norm_nonneg _) (by positivity)
      _ = b*‖z.val‖ := by dsimp [b]; ring)
  change γ*‖Z e‖≤b at h
  rw [hsub] at h
  have hbnd : ‖Z s-Z w‖ ≤ (2*C/γ)*‖X-Z w‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    exact (mul_comm _ _).le.trans h
  change ‖X-Z s‖≤(1+2*C/γ)*‖X-Z w‖
  calc
    _ = ‖(X-Z w)-(Z s-Z w)‖ := congrArg norm (by abel)
    _ ≤ ‖X-Z w‖+‖Z s-Z w‖ := norm_sub_le ..
    _ ≤ ‖X-Z w‖+(2*C/γ)*‖X-Z w‖ := add_le_add le_rfl hbnd
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
