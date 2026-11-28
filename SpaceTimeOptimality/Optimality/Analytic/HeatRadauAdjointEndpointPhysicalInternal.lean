module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointScalingInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! A concrete broken-polynomial representative and its genuine physical
slab L² class for the alternate Radau endpoint test functional. -/

public section

open Set MeasureTheory Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- The scalar endpoint representer on the whole physical slab. Its concrete
function has the required outgoing trace and local polynomial restrictions,
and its L² class satisfies the degree-only operator bound. -/
theorem heatRadauAdjointEndpoint_physical_L2_internal (k : {j : ℕ // 2≤j}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount),
      ∃ (Φ : ℝ → ℝ) (hΦ : MemLp Φ 2 (volume.restrict (P.slab i))),
        (∀ l : Fin (temporalSubdivisionCount k), ∃ q : ℝ[X], q.natDegree≤k.val-2 ∧
          ∀ t∈Ioc (P.equalChildCut i k l.castSucc) (P.equalChildCut i k l.succ), Φ t=q.eval t) ∧
        (∀ p : ℝ[X], p.natDegree≤k.val → (∫ t in P.cut i.castSucc..P.cut i.succ, p.eval t*Φ t) =
          P.slabLength i/(k.val:ℝ)^2*p.eval (P.cut i.succ)) ∧
        Φ (P.cut i.succ)=1 ∧ ‖hΦ.toLp Φ‖ ≤ C*Real.sqrt (P.slabLength i) := by
  classical
  obtain ⟨C,hC,hAll⟩ := heatRadauAdjointEndpoint_on_physical_slabs_internal k
  refine ⟨C,hC,?_⟩
  intro T P i
  obtain ⟨q,hq,hmom,hend,hbound⟩ := hAll P i
  let m := temporalSubdivisionCount k
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  let c := P.equalChildCut i k
  let S (l : Fin m) := Ioc (c l.castSucc) (c l.succ)
  let I := Ioc a b
  let assemble (f : Fin m → ℝ → ℝ) (t : ℝ) := ∑ l, (S l).indicator (f l) t
  let Φ := assemble (fun l => (q l).eval)
  have hc := P.equalChildCut_strictMono i k
  have hs (l : Fin m) : S l ⊆ I := by
    have hl : a ≤ c l.castSucc := (P.equalChildCut_zero i k).symm.trans_le (hc.monotone (Fin.zero_le l.castSucc))
    have hr : c l.succ ≤ b := (hc.monotone (Fin.le_last l.succ)).trans_eq (P.equalChildCut_last i k)
    exact Ioc_subset_Ioc hl hr
  have same {l j : Fin m} {t : ℝ} (hl : t∈S l) (hj : t∈S j) : l=j := by
    rcases lt_trichotomy l j with h | h | h
    · have hi : l.succ≤j.castSucc := h
      exact False.elim ((not_lt_of_ge (hc.monotone hi)) (hj.1.trans_le hl.2))
    · exact h
    · have hi : j.succ≤l.castSucc := h
      exact False.elim ((not_lt_of_ge (hc.monotone hi)) (hl.1.trans_le hj.2))
  have point (f : Fin m → ℝ → ℝ) (j : Fin m) (t : ℝ) (ht : t∈S j) : assemble f t=f j t := by
    change (∑ l, (S l).indicator (f l) t)=_
    rw [Finset.sum_eq_single j]
    · exact indicator_of_mem ht _
    · intro l _ hne
      exact indicator_of_notMem (fun hl => hne (same hl ht)) _
    · simp
  have missing (f : Fin m → ℝ → ℝ) (t : ℝ) (ht : ∀ l, t∉S l) : assemble f t=0 :=
    Finset.sum_eq_zero (fun l _ => indicator_of_notMem (ht l) _)
  have contInt (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f I volume :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have integrate (f : Fin m → ℝ → ℝ) (hf : ∀ l, Continuous (f l)) :
      (∫ t in a..b, assemble f t) = ∑ l, ∫ t in c l.castSucc..c l.succ, f l t := by
    rw [intervalIntegral.integral_of_le hab.le]
    change (∫ t in I, ∑ l, (S l).indicator (f l) t ∂volume) = _
    rw [integral_finsetSum _ (fun l _ => (contInt _ (hf l)).indicator measurableSet_Ioc)]
    apply Finset.sum_congr rfl
    intro l _
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (hs l),intervalIntegral.integral_of_le (hc l.castSucc_lt_succ).le]
  have hmem : MemLp Φ 2 (volume.restrict I) := by
    apply memLp_finsetSum
    intro l _
    obtain ⟨M,hM⟩ := (isCompact_Icc.image (q l).continuous : IsCompact ((q l).eval '' Icc a b)).isBounded.exists_norm_le
    apply MemLp.indicator measurableSet_Ioc.nullMeasurableSet
    apply MemLp.of_bound (q l).continuous.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=a) (b:=b))] with t ht
    exact hM _ ⟨t,Ioc_subset_Icc_self ht,rfl⟩
  refine ⟨Φ,hmem,fun l => ⟨q l,hq l,point _ l⟩,?_,?_,?_⟩
  · intro p hp
    have he (t) : p.eval t*Φ t = assemble (fun l x => p.eval x*(q l).eval x) t := by
      by_cases ht : ∃ l, t∈S l
      · obtain ⟨l,hl⟩ := ht
        rw [point _ l _ hl,show Φ t=(q l).eval t from point _ l _ hl]
      · push Not at ht
        rw [missing _ _ ht,show Φ t=0 from missing _ _ ht,mul_zero]
    simp_rw [he]
    exact (integrate _ (fun l => p.continuous.mul (q l).continuous)).trans (hmom p hp)
  · let last : Fin m := ⟨m-1,by have := temporalSubdivisionCount_pos k; omega⟩
    have hlast : c last.succ=b := by
      apply (congrArg c (show last.succ=Fin.last m from Fin.ext (by dsimp [last]; have := temporalSubdivisionCount_pos k; dsimp [m] at *; omega))).trans
      exact P.equalChildCut_last i k
    have hb : b∈S last := ⟨(hc last.castSucc_lt_succ).trans_eq hlast,hlast.ge⟩
    exact (point _ last b hb).trans hend
  · let F := hmem.toLp Φ
    have he (t) : Φ t^2=assemble (fun l x => ((q l).eval x)^2) t := by
      by_cases ht : ∃ l, t∈S l
      · obtain ⟨l,hl⟩ := ht
        rw [point _ l _ hl,show Φ t=(q l).eval t from point _ l _ hl]
      · push Not at ht
        rw [missing _ _ ht,show Φ t=0 from missing _ _ ht]; norm_num
    have hi : ‖F‖^2 = ∫ t in a..b, Φ t^2 := by
      rw [← real_inner_self_eq_norm_sq F,L2.inner_def,intervalIntegral.integral_of_le hab.le]
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with t ht
      rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
      exact congrArg (fun z : ℝ => z^2) ht
    simp_rw [he] at hi
    have hsq := hi.trans (integrate _ (fun l => (q l).continuous.pow 2))
    have hn := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg F)] at hn
    exact hn.le.trans hbound

end SpaceTimeOptimality.Optimality
