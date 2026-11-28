module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubblePolynomialInternal
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceAffineSimplexInternal

/-! Equispaced Lagrange interpolation on a closed physical triangle, for every
positive degree. The index records two barycentric weights. Their complement
is the third weight. -/

public section

open Set MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- The indices of the triangular degree-`p` lattice. -/
abbrev LatticeIndex (p : ℕ) := {a : Fin 2 →₀ ℕ // a.sum (fun _ k => k) ≤ p}

noncomputable def indexBasis (p : ℕ) :
    Module.Basis (LatticeIndex p) ℝ (restrictTotalDegree (Fin 2) ℝ p) :=
  basisRestrictSupport ℝ {n : Fin 2 →₀ ℕ | n.sum (fun _ k => k) ≤ p}

noncomputable instance (p : ℕ) : Fintype (LatticeIndex p) :=
  @Fintype.ofFinite _ (Module.Finite.finite_basis (indexBasis p))

private def count {p : ℕ} (a : LatticeIndex p) : Fin 3 → ℕ :=
  ![a.val 0,a.val 1,p-(a.val 0+a.val 1)]

private theorem count_sum {p : ℕ} (a : LatticeIndex p) : ∑ j, count a j = p := by
  have h := a.property
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at h
  simp [count,Fin.sum_univ_three,Nat.add_sub_of_le h]

private theorem count_lt {p : ℕ} {a b : LatticeIndex p} (hne : a≠b) :
    ∃ j, count b j < count a j := by
  by_contra! h
  have same : ∀ j, count a j = count b j := by
    intro j
    by_contra! hn
    have := Finset.sum_lt_sum (s:=Finset.univ) (fun k _ => h k)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (h j) hn⟩
    simp only [count_sum] at this
    omega
  apply hne
  apply Subtype.ext
  ext j
  fin_cases j
  · exact same 0
  · exact same 1

private noncomputable def weight {p : ℕ} (a : LatticeIndex p) (j : Fin 3) : ℝ :=
  (count a j : ℝ)/p

private theorem weight_sum {p : ℕ} (hp : 0<p) (a : LatticeIndex p) : ∑ j, weight a j = 1 := by
  simp only [weight,← Finset.sum_div,← Nat.cast_sum,count_sum,div_self (show (p:ℝ) ≠0 by exact_mod_cast hp.ne')]

/-- Physical interpolation point associated with a triangular lattice index. -/
noncomputable def latticePoint (B : TwoDimNVBTriangle) {p : ℕ} (a : LatticeIndex p) : NVBPlane :=
  Finset.univ.affineCombination ℝ B.facetBasisInternal (weight a)

/-- Vertex-matching affine maps carry every lattice node to the matching
lattice node of the target triangle. -/
theorem vertexAffineEquiv_latticePoint (S B : TwoDimNVBTriangle) {p : ℕ} (hp : 0 < p) (b : LatticeIndex p) :
    S.vertexAffineEquivInternal B (S.latticePoint b) = B.latticePoint b := by
  let e := (S.vertexAffineEquivInternal B).toAffineMap
  change e (Finset.univ.affineCombination ℝ S.facetBasisInternal (weight b)) = _
  rw [Finset.map_affineCombination _ _ _ (weight_sum hp b)]
  exact congrArg (fun v : Fin 3 → NVBPlane => Finset.univ.affineCombination ℝ v (weight b))
    (funext (S.vertexAffineEquiv_points_internal B))

theorem latticePoint_mem (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) (a : LatticeIndex p) :
    B.latticePoint a ∈ B.triangle.closedInterior := by
  rw [← B.triangle.convexHull_eq_closedInterior]
  exact affineCombination_mem_convexHull (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (weight_sum hp a)

private theorem count_eq_coord (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) (a : LatticeIndex p) (j : Fin 3) :
    (p:ℝ) * B.facetBasisInternal.coord j (B.latticePoint a) = (count a j : ℝ) := by
  rw [latticePoint,B.facetBasisInternal.coord_apply_combination_of_mem (Finset.mem_univ _) (weight_sum hp a)]
  dsimp [weight]
  field_simp

private theorem coordinate_polynomial (B : TwoDimNVBTriangle) (j : Fin 3) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 1 ∧
      ∀ x : NVBPlane, MvPolynomial.eval (fun k => x k) F = B.facetBasisInternal.coord j x := by
  have other (i : Fin 3) : i+1≠i+2 ∧ i+1≠i ∧ i+2≠i := by decide +revert
  obtain ⟨F,_,hF,_,ev,_⟩ := B.exists_facetBubbleExtension_internal (j+1) (j+2) j
    (other j).1 (other j).2.1 (other j).2.2 (Polynomial.X : Polynomial ℝ)
  exact ⟨F,by simpa using hF,by simpa using ev⟩

private theorem cardinal_polynomial (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) (a : LatticeIndex p) :
    ∃ q : restrictTotalDegree (Fin 2) ℝ p,
      ∀ b : LatticeIndex p, MvPolynomial.eval (fun j => B.latticePoint b j) q.val = if a=b then 1 else 0 := by
  classical
  choose F deg ev using coordinate_polynomial B
  let factor (i : Fin 3) (k : ℕ) :=
    C (((count a i : ℝ)-k)⁻¹) * (C (p:ℝ) * F i - C (k:ℝ))
  have df (i k) : (factor i k).totalDegree ≤ 1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_sub ..).trans (max_le _ (by rw [totalDegree_C]; decide))
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using deg i)
  let q := ∏ i, ∏ k ∈ Finset.range (count a i), factor i k
  have dq : q.totalDegree ≤ p := by
    apply (totalDegree_finsetProd ..).trans
    apply le_trans _ (count_sum a).le
    apply Finset.sum_le_sum
    intro i _
    apply (totalDegree_finsetProd ..).trans
    exact (Finset.sum_le_sum fun k _ => df i k).trans_eq (by simp)
  refine ⟨⟨q,(mem_restrictTotalDegree _ _ _).mpr dq⟩,?_⟩
  intro b
  have ef (i k) : MvPolynomial.eval (fun j => B.latticePoint b j) (factor i k) =
      ((count a i:ℝ)-k)⁻¹ * ((count b i:ℝ)-k) := by
    simp [factor,ev,count_eq_coord B hp]
  change MvPolynomial.eval _ (∏ i, ∏ k ∈ Finset.range (count a i), factor i k) = _
  simp only [map_prod,ef]
  split_ifs with h
  · subst b
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro k hk
    apply inv_mul_cancel₀
    exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hk).ne')
  · obtain ⟨i,hi⟩ := count_lt h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)

noncomputable def latticeEval (B : TwoDimNVBTriangle) (p : ℕ) :
    restrictTotalDegree (Fin 2) ℝ p →ₗ[ℝ] (LatticeIndex p → ℝ) :=
  LinearMap.pi fun a => ((MvPolynomial.aeval (fun j => B.latticePoint a j)).toLinearMap).comp
    (restrictTotalDegree (Fin 2) ℝ p).subtype

private theorem latticeEval_bijective (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) :
    Function.Bijective (B.latticeEval p) := by
  classical
  choose q hq using cardinal_polynomial B hp
  have surj : Function.Surjective (B.latticeEval p) := by
    intro f
    refine ⟨∑ a, f a • q a,?_⟩
    ext b
    rw [map_sum,Finset.sum_apply]
    have he (a) : B.latticeEval p (f a • q a) b = f a * (if a=b then 1 else 0) := by
      rw [map_smul]
      change f a * MvPolynomial.eval _ (q a).val = _
      rw [hq]
    simp [he]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (indexBasis p).equivFun.finrank_eq).mpr surj,surj⟩

/-- The local polynomial determined by the prescribed values at the full
degree-`p` nodal lattice. -/
noncomputable def interpolateLattice (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) :
    (LatticeIndex p → ℝ) ≃ₗ[ℝ] restrictTotalDegree (Fin 2) ℝ p :=
  (LinearEquiv.ofBijective (B.latticeEval p) (B.latticeEval_bijective hp)).symm

theorem eval_interpolateLattice (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p)
    (f : LatticeIndex p → ℝ) (b : LatticeIndex p) :
    MvPolynomial.eval (fun j => B.latticePoint b j) (B.interpolateLattice hp f).val = f b :=
  congrFun ((B.interpolateLattice hp).symm_apply_apply f) b

theorem interpolateLattice_polynomial (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p)
    (q : restrictTotalDegree (Fin 2) ℝ p) :
    B.interpolateLattice hp (fun b => MvPolynomial.eval (fun j => B.latticePoint b j) q.val) = q :=
  (B.interpolateLattice hp).apply_symm_apply q

private theorem exists_count {p : ℕ} (w : Fin 3 → ℕ) (hw : ∑ i, w i = p) :
    ∃ a : LatticeIndex p, ∀ i, count a i=w i := by
  let f := Finsupp.equivFunOnFinite.symm (fun j : Fin 2 => w j.castSucc)
  have sum : w 0+w 1+w 2=p := by simpa [Fin.sum_univ_three,add_assoc] using hw
  have hf : f.sum (fun _ k => k)≤p := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
    change w 0+w 1≤p
    omega
  refine ⟨⟨f,hf⟩,?_⟩
  intro i
  fin_cases i
  · rfl
  · rfl
  · change p - (w 0 + w 1) = w 2
    omega

/-- All the equally spaced edge interpolation points occur in the triangular lattice,
with either ordering of the endpoints. -/
theorem exists_edge_latticePoint (B : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p)
    (a b : Fin 3) (hab : a≠b) (k : Fin (p+1)) :
    ∃ u : LatticeIndex p, B.latticePoint u =
      AffineMap.lineMap (B.triangle.points a) (B.triangle.points b) ((k.val:ℝ)/p) := by
  classical
  let w (j : Fin 3) := (if j=a then p-k.val else 0) + (if j=b then k.val else 0)
  have hk : k.val≤p := Nat.le_of_lt_succ k.isLt
  have hw : ∑ i,w i=p := by simp [w,Finset.sum_add_distrib,Nat.sub_add_cancel hk]
  obtain ⟨u,hu⟩ := exists_count w hw
  refine ⟨u,B.facetBasisInternal.ext_elem (fun j => ?_)⟩
  change _ = B.facetBasisInternal.coord j
    (AffineMap.lineMap (B.facetBasisInternal a) (B.facetBasisInternal b) ((k.val:ℝ)/p))
  rw [latticePoint,B.facetBasisInternal.coord_apply_combination_of_mem (Finset.mem_univ _) (weight_sum hp u),
    (B.facetBasisInternal.coord j).apply_lineMap,B.facetBasisInternal.coord_apply,B.facetBasisInternal.coord_apply,
    AffineMap.lineMap_apply_module]
  unfold weight
  rw [hu]
  by_cases ja : j=a
  · subst j
    simp [w,hab,Nat.cast_sub hk,sub_div,hp.ne']
  · by_cases jb : j=b
    · subst j
      simp [w,ja]
    · simp [w,ja,jb]

/-- Polynomials of degree at most `p` on two triangles agree along the whole
shared edge whenever they reproduce the same nodal data on that edge. -/
theorem polynomial_traces_eq_of_edge_nodal_values (B D : TwoDimNVBTriangle)
    {p : ℕ} (hp : 0<p) (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (hc : B.triangle.points a=D.triangle.points c) (hd : B.triangle.points b=D.triangle.points d)
    (f : NVBPlane → ℝ) (v w : restrictTotalDegree (Fin 2) ℝ p)
    (hv : ∀ n : LatticeIndex p, MvPolynomial.eval (fun j => B.latticePoint n j) v.val=f (B.latticePoint n))
    (hw : ∀ n : LatticeIndex p, MvPolynomial.eval (fun j => D.latticePoint n j) w.val=f (D.latticePoint n)) (s : ℝ) :
    let x := AffineMap.lineMap (B.triangle.points a) (B.triangle.points b) s
    MvPolynomial.eval (fun j => x j) v.val=MvPolynomial.eval (fun j => x j) w.val := by
  intro x
  let l := AffineMap.lineMap (k:=ℝ) (B.triangle.points a) (B.triangle.points b)
  obtain ⟨P,hP,eP⟩ := planeNVBCellBubble_exists_linePolynomial_internal (B.triangle.points a) (B.triangle.points b) v.val
  obtain ⟨Q,hQ,eQ⟩ := planeNVBCellBubble_exists_linePolynomial_internal (B.triangle.points a) (B.triangle.points b) w.val
  let t (k : Fin (p+1)) := (k.val:ℝ)/p
  have inj : Function.Injective t := by
    intro i j h
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hp.ne' : (p:ℝ)≠0)).mp h)
  have eq : P=Q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro k
      obtain ⟨m,hm⟩ := B.exists_edge_latticePoint hp a b hab k
      obtain ⟨n,hn⟩ := D.exists_edge_latticePoint hp c d hcd k
      rw [←hc,←hd] at hn
      rw [eP,eQ]
      change MvPolynomial.eval (fun j => l (t k) j) v.val = MvPolynomial.eval (fun j => l (t k) j) w.val
      have hvm := hv m
      have hwn := hw n
      rw [hm] at hvm
      rw [hn] at hwn
      exact hvm.trans hwn.symm
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (hP.trans ((mem_restrictTotalDegree _ _ _).mp v.property))
        (hQ.trans ((mem_restrictTotalDegree _ _ _).mp w.property)))
  exact (eP s).symm.trans ((congrArg (fun Z : Polynomial ℝ => Z.eval s) eq).trans (eQ s))

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
