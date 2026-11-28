module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleRadialSamplingInternal
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! The barycentric extension of a reference edge polynomial and its
quadratic face bubble on either of its triangular owners. -/

public section

open Set Polynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

private theorem affine_polynomial (F : NVBPlane →ᵃ[ℝ] ℝ) :
    ∃ L : MvPolynomial (Fin 2) ℝ, L.totalDegree ≤ 1 ∧
      ∀ x : NVBPlane, MvPolynomial.eval (fun j => x j) L=F x := by
  let e := fun j : Fin 2 => EuclideanSpace.single j (1:ℝ)
  let L := MvPolynomial.C (F 0)+∑ j : Fin 2,MvPolynomial.C (F.linear (e j))*MvPolynomial.X j
  refine ⟨L,(MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_)),?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · intro x
    have he : ∑ j : Fin 2,x j • e j=x := by
      ext i
      fin_cases i <;> simp [e,Fin.sum_univ_two,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]
    change MvPolynomial.eval (fun j => x j) (MvPolynomial.C (F 0) + ∑ j : Fin 2,_) = _
    rw [map_add,map_sum,MvPolynomial.eval_C]
    have hs := congrArg F.linear he
    simp only [map_sum,map_smul,smul_eq_mul] at hs
    rw [show F x=F.linear x+F 0 by simpa only [vadd_eq_add,add_zero] using (F.map_vadd (0 : NVBPlane) x)]
    rw [add_comm,← hs]
    apply congrArg (· + F 0)
    exact Finset.sum_congr rfl (fun j _ => by simp [e,mul_comm])

private theorem polynomial_compose (P : ℝ[X]) (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree≤1) :
    ∃ E : MvPolynomial (Fin 2) ℝ,E.totalDegree≤P.natDegree ∧
      ∀ y : Fin 2 → ℝ, MvPolynomial.eval y E=P.eval (MvPolynomial.eval y F) := by
  let E := ∑ k ∈ P.support, MvPolynomial.C (P.coeff k) * F^k
  refine ⟨E,MvPolynomial.totalDegree_finsetSum_le (fun k hk => ?_),?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C,zero_add]
      exact (MvPolynomial.totalDegree_pow ..).trans <| by
        have h := Nat.mul_le_mul_left k hF
        simpa [Nat.mul_comm] using h.trans ((Nat.mul_one k).le.trans (Polynomial.le_natDegree_of_mem_supp k hk))
  · intro y
    change MvPolynomial.eval y (∑ k ∈ P.support,_) = _
    rw [map_sum]
    simp only [map_mul,map_pow,MvPolynomial.eval_C]
    rw [Polynomial.eval_eq_sum]
    rfl

/-- The extension factors through the barycentric coordinate at the
second endpoint. The weighted polynomial vanishes on the two other
edges and its trace is the same reference bubble on the entire line. -/
theorem exists_facetBubbleExtension_internal (t : TwoDimNVBTriangle)
    (i a b : Fin 3) (hia : i≠a) (hib : i≠b) (hab : a≠b) (P : ℝ[X]) :
    ∃ E W : MvPolynomial (Fin 2) ℝ,
      E.totalDegree≤P.natDegree ∧ W.totalDegree≤P.natDegree+2 ∧
      (∀ x : NVBPlane, MvPolynomial.eval (fun j => x j) E=P.eval (t.facetBasisInternal.coord b x)) ∧
      (∀ x : NVBPlane, MvPolynomial.eval (fun j => x j) W=
        t.facetBasisInternal.coord a x * t.facetBasisInternal.coord b x * MvPolynomial.eval (fun j => x j) E) ∧
      (∀ s : ℝ, let z := AffineMap.lineMap (t.triangle.points a) (t.triangle.points b) s
        MvPolynomial.eval (fun j => z j) E=P.eval s ∧
        MvPolynomial.eval (fun j => z j) W=s*(1-s)*P.eval s) ∧
      (∀ k : Fin 3, k≠i → ∀ x∈(t.triangle.faceOpposite k).closedInterior,
        MvPolynomial.eval (fun j => x j) W=0) := by
  obtain ⟨A,hA,eA⟩ := affine_polynomial (t.facetBasisInternal.coord a)
  obtain ⟨B,hB,eB⟩ := affine_polynomial (t.facetBasisInternal.coord b)
  obtain ⟨E,hE,eE⟩ := polynomial_compose P B hB
  let W := A*B*E
  have hW : W.totalDegree≤P.natDegree+2 := by
    have hab := MvPolynomial.totalDegree_mul A B
    have h := MvPolynomial.totalDegree_mul (A*B) E
    dsimp only [W]; omega
  have extv (x : NVBPlane) : MvPolynomial.eval (fun j => x j) E=P.eval (t.facetBasisInternal.coord b x) :=
    (eE _).trans (congrArg P.eval (eB x))
  have extw (x : NVBPlane) : MvPolynomial.eval (fun j => x j) W=
      t.facetBasisInternal.coord a x * t.facetBasisInternal.coord b x * MvPolynomial.eval (fun j => x j) E := by
    simp only [W,map_mul,eA,eB]
  refine ⟨E,W,hE,hW,extv,extw,?_,?_⟩
  · intro s z
    have ha : t.facetBasisInternal.coord a z=1-s := by
      change t.facetBasisInternal.coord a (AffineMap.lineMap (t.facetBasisInternal a) (t.facetBasisInternal b) s)=_
      rw [(t.facetBasisInternal.coord a).apply_lineMap]
      simp [t.facetBasisInternal.coord_apply,hab,AffineMap.lineMap_apply_module,smul_eq_mul]
    have hb : t.facetBasisInternal.coord b z=s := by
      change t.facetBasisInternal.coord b (AffineMap.lineMap (t.facetBasisInternal a) (t.facetBasisInternal b) s)=_
      rw [(t.facetBasisInternal.coord b).apply_lineMap]
      simp [t.facetBasisInternal.coord_apply,Ne.symm hab,AffineMap.lineMap_apply_module,smul_eq_mul]
    exact ⟨by rw [extv,hb],by rw [extw,extv,ha,hb,mul_comm (1-s) s]⟩
  · intro k hk x hx
    have h : k=a ∨ k=b := by
      by_contra! hn
      have hcard := Finset.card_le_univ ({i,a,b,k} : Finset (Fin 3))
      simp [hia,hib,hab,hk.symm,hn.1.symm,hn.2.symm] at hcard
    rcases h with rfl|rfl <;> rw [extw,t.facetBasis_coord_face_internal _ x hx] <;> ring

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
