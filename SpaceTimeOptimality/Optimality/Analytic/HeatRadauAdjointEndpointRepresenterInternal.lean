module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointAnnihilatorInternal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! Simultaneous scalar polynomial moments and outgoing trace for the
discontinuous piecewise polynomial in the alternative Radau test map. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem mem_degree_succ (j : ℕ) (p : ℝ[X]) :
    p∈degreeLT ℝ (j+1) ↔ p.natDegree≤j := by
  by_cases hp : p=0
  · simp [hp]
  · rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hp,Nat.lt_succ_iff]

private noncomputable def polyIntegral (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in a..b, p.eval t
  map_add' p q := by simp only [eval_add]; exact intervalIntegral.integral_add (p.continuous.intervalIntegrable ..) (q.continuous.intervalIntegrable ..)
  map_smul' z p := by simp only [eval_smul,smul_eq_mul,intervalIntegral.integral_const_mul,RingHom.id_apply]

private noncomputable def moment (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ[X]).compr₂ (polyIntegral a b)

/-- Every prescribed linear functional on physical polynomials of degree ≤k
and every chosen outgoing trace can be realized simultaneously by degree-
(k−2) pieces. The physical partition may have unequal lengths. -/
theorem heatRadauAdjointEndpoint_prescribe_internal (k s : ℕ) (hk : 2≤k)
    (hcount : k<s*(k-1)+(k-2)) (c : Fin (s+2) → ℝ) (hc : StrictMono c)
    (g : ℝ[X] →ₗ[ℝ] ℝ) (ξ : ℝ) :
    ∃ q : Fin (s+1) → ℝ[X], (∀ i, (q i).natDegree≤k-2) ∧
      (∀ p : ℝ[X], p.natDegree≤k →
        (∑ i : Fin (s+1), ∫ t in c i.castSucc..c i.succ, p.eval t*(q i).eval t)=g p) ∧
      (q (Fin.last s)).eval (c (Fin.last s).succ)=ξ := by
  classical
  let X := degreeLT ℝ (k+1)
  let Y := degreeLT ℝ ((k-2)+1)
  let H := X × ℝ
  let J := Fin (s+1) → Y
  let : FiniteDimensional ℝ X := (degreeLT.basis ℝ (k+1)).finiteDimensional_of_finite
  let : FiniteDimensional ℝ Y := (degreeLT.basis ℝ ((k-2)+1)).finiteDimensional_of_finite
  let L : H →ₗ[ℝ] ℝ[X] := X.subtype.comp (LinearMap.fst ℝ X ℝ)
  let A : H →ₗ[ℝ] ℝ := LinearMap.snd ℝ X ℝ
  let Z (i : Fin (s+1)) : J →ₗ[ℝ] ℝ[X] := Y.subtype.comp (LinearMap.proj i)
  let endT := c (Fin.last s).succ
  let E : J →ₗ[ℝ] ℝ := (Polynomial.leval endT).comp (Z (Fin.last s))
  let B : H →ₗ[ℝ] J →ₗ[ℝ] ℝ := (∑ i : Fin (s+1), (moment (c i.castSucc) (c i.succ)).compl₁₂ L (Z i)) +
    (LinearMap.mul ℝ ℝ).compl₁₂ A E
  have formula (u : H) (q : J) : B u q =
      (∑ i : Fin (s+1), ∫ t in c i.castSucc..c i.succ, u.1.val.eval t*(q i).val.eval t) + u.2*(q (Fin.last s)).val.eval endT := by
    simp only [B,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.compl₁₂_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (∫ t in c i.castSucc..c i.succ, (u.1.val*(q i).val).eval t) = _
    simp only [eval_mul]
  have hinj : Function.Injective B := by
    intro x y hxy
    let u := x-y
    have hu : B u=0 := (map_sub B x y).trans (sub_eq_zero.mpr hxy)
    have hkern (q : Fin (s+1) → ℝ[X]) (hq : ∀ i, (q i).natDegree≤k-2) :
        (∑ i, ∫ t in c i.castSucc..c i.succ, u.1.val.eval t*(q i).eval t) + u.2*(q (Fin.last s)).eval endT = 0 := by
      let v : J := fun i => ⟨q i,(mem_degree_succ _ _).mpr (hq i)⟩
      exact (formula u v).symm.trans (congrArg (fun f : J →ₗ[ℝ] ℝ => f v) hu)
    have hzero := heatRadauAdjointEndpoint_annihilator_internal k s hk hcount c hc u.1.val
      ((mem_degree_succ _ _).mp u.1.property) u.2 hkern
    apply sub_eq_zero.mp
    exact Prod.ext (Subtype.ext hzero.1) hzero.2
  have hsurj : Function.Surjective B.flip := LinearMap.flip_surjective_iff₁.mpr hinj
  let F : H →ₗ[ℝ] ℝ := g.comp L + ξ • A
  obtain ⟨v,hv⟩ := hsurj F
  have hval (u : H) : B u v = g u.1.val + ξ*u.2 := congrArg (fun L : H →ₗ[ℝ] ℝ => L u) hv
  refine ⟨fun i => (v i).val,fun i => (mem_degree_succ _ _).mp (v i).property,?_,?_⟩
  · intro p hp
    let z : H := (⟨p,(mem_degree_succ _ _).mpr hp⟩,0)
    have h := (formula z v).symm.trans (hval z)
    simpa only [z,zero_mul,mul_zero,add_zero] using h
  · let z : H := (0,1)
    have h := (formula z v).symm.trans (hval z)
    simpa [z,endT] using h

/-- The exact scalar moment and trace equations of the manuscript, on any
physical partition satisfying its degree and child count. -/
theorem heatRadauAdjointEndpoint_exists_internal (k s : ℕ) (hk : 2≤k)
    (hcount : k<s*(k-1)+(k-2)) (c : Fin (s+2) → ℝ) (hc : StrictMono c) :
    ∃ q : Fin (s+1) → ℝ[X], (∀ i, (q i).natDegree≤k-2) ∧
      (∀ p : ℝ[X], p.natDegree≤k →
        (∑ i : Fin (s+1), ∫ t in c i.castSucc..c i.succ, p.eval t*(q i).eval t)=
          (c (Fin.last s).succ-c 0)/(k:ℝ)^2*p.eval (c (Fin.last s).succ)) ∧
      (q (Fin.last s)).eval (c (Fin.last s).succ)=1 :=
  heatRadauAdjointEndpoint_prescribe_internal k s hk hcount c hc
    (((c (Fin.last s).succ-c 0)/(k:ℝ)^2) • Polynomial.leval (c (Fin.last s).succ)) 1

end SpaceTimeOptimality.Optimality
