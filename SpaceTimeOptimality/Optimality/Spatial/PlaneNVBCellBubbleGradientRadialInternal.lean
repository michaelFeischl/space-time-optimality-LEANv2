module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleRadialSamplingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleContractionInternal
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Fixed-degree sampling of the directional derivative on rays from
a vertex and its physical triangular L² bound. -/

public section

open Set Polynomial MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem derivative_samples (p : ℕ) :
    ∃ (s w : Fin (p+1) → ℝ), (∀ i, 0<s i ∧ s i≤1) ∧
      ∀ P : ℝ[X], P.natDegree≤p →
        P.derivative.eval 1 = ∑ i, w i * P.eval (s i) := by
  classical
  let d : ℝ := (p:ℝ)+1
  have hd : 0<d := by dsimp [d]; positivity
  let s := fun i : Fin (p+1) => ((i.val:ℝ)+1)/d
  have hs (i) : 0<s i ∧ s i≤1 := by
    refine ⟨div_pos (by positivity) hd,(div_le_one hd).mpr ?_⟩
    have hi : (i.val:ℝ)≤p := by exact_mod_cast (show i.val≤p from Nat.le_of_lt_succ i.isLt)
    simpa [d] using hi
  have inj : Function.Injective s := by
    intro i j e
    apply Fin.ext
    exact_mod_cast (add_right_cancel ((div_left_inj₀ hd.ne').mp e) : (i.val:ℝ)=j.val)
  let w i := (Lagrange.basis Finset.univ s i).derivative.eval 1
  refine ⟨s,w,hs,?_⟩
  intro P hp
  have hdg : P.degree < ((p+1:ℕ):WithBot ℕ) := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hI : P=Lagrange.interpolate Finset.univ s (fun i => P.eval (s i)) :=
    Lagrange.eq_interpolate inj.injOn (by simpa using hdg)
  conv_lhs => rw [hI]
  simp only [Lagrange.interpolate_apply,map_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,w,mul_comm]

/-- For a scalar field polynomial on rays of degree at most p, the L²
radial derivative about any center of the triangle obeys a p-only bound. -/
theorem planeNVBCellBubble_radialDerivativeBound_internal (p : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : TwoDimNVBTriangle) (c : NVBPlane),
      c∈t.triangle.closedInterior → ∀ (f : NVBPlane → ℝ), ContDiff ℝ 1 f →
      (∀ x, ∃ P : ℝ[X], P.natDegree≤p ∧ ∀ s, P.eval s=f (AffineMap.lineMap c x s)) →
      (∫ x in t.triangle.closedInterior,(fderiv ℝ f x (x-c))^2) ≤
        C*(∫ x in t.triangle.closedInterior,(f x)^2) := by
  obtain ⟨s,w,hs,hsample⟩ := derivative_samples p
  let A := ∑ i,(w i)^2
  let B := ∑ i,((s i)^2)⁻¹
  have ha : 0≤A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0≤B := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨1+A*B,by linarith only [mul_nonneg ha hb],?_⟩
  intro t c hc f hf hpoly
  let K := t.triangle.closedInterior
  let L := fun (i : Fin (p+1)) (x : NVBPlane) => AffineMap.lineMap c x (s i)
  have hK : IsCompact K := t.triangle.isCompact_closedInterior
  have hL (i) : Continuous (L i) := by simp only [L,AffineMap.lineMap_apply_module]; fun_prop
  have hm (i) : IntegrableOn (fun x => f (L i x)^2) K := ((hf.continuous.comp (hL i)).pow 2).continuousOn.integrableOn_compact hK
  have hsamp (x) : (fderiv ℝ f x (x-c))^2≤A*∑ i,(f (L i x))^2 := by
    obtain ⟨P,hp,he⟩ := hpoly x
    have hP := P.hasDerivAt 1
    have hline : HasDerivAt (AffineMap.lineMap c x) (x-c) (1 : ℝ) := AffineMap.hasDerivAt_lineMap
    have hd := ((hf.differentiable (by simp) (AffineMap.lineMap c x 1)).hasFDerivAt.comp_hasDerivAt 1 hline)
    have eqv : (fun s => P.eval s)=f ∘ AffineMap.lineMap c x := funext he
    rw [eqv] at hP
    have h := hd.unique hP
    rw [AffineMap.lineMap_apply_one] at h
    rw [h,hsample P hp]
    simpa only [he,L] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => P.eval (s i))
  have hdf : Continuous (fun x : NVBPlane => fderiv ℝ f x (x-c)) :=
    (hf.continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const)
  have hi := integral_mono (μ:=volume.restrict K) ((hdf.pow 2).continuousOn.integrableOn_compact hK)
    ((integrable_finsetSum _ fun i _ => hm i).const_mul A) hsamp
  have hnon : 0≤∫ x in K,f x^2 := integral_nonneg (fun x => sq_nonneg _)
  have heach (i) : (∫ x in K, f (L i x)^2) ≤ ((s i)^2)⁻¹*(∫ x in K,f x^2) := by
    rw [show (∫ x in K,f (L i x)^2)=_ from TwoDimNVBTriangle.cellBubble_integral_lineMap_internal K c (s i) (hs i).1 (fun x => f x^2)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    apply setIntegral_mono_set ((hf.continuous.pow 2).continuousOn.integrableOn_compact hK)
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))
    apply Filter.Eventually.of_forall
    rintro y ⟨x,hx,rfl⟩
    have hcon : Convex ℝ K := by dsimp [K]; rw [← t.triangle.convexHull_eq_closedInterior]; exact convex_convexHull ..
    exact hcon.lineMap_mem hc hx ⟨(hs i).1.le,(hs i).2⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hm i)] at hi
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => heach i)
  rw [← Finset.sum_mul] at hsum
  exact hi.trans ((mul_le_mul_of_nonneg_left hsum ha).trans <| by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hnon)

end SpaceTimeOptimality.Optimality
