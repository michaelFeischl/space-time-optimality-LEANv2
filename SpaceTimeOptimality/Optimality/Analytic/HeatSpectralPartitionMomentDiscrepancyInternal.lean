module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMomentDiscrepancyInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength

public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

/-- Joint full moments, actual scalar derivative discrepancies and short
endpoint corrections on an arbitrary actual coarse partition. -/
theorem TimePartition.spectralPartitionMomentDiscrepancy_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0<t}} (F : TimePartition T)
    (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ → E)
    (hc : ContinuousOn v (Icc 0 T.val))
    (hv : ∀ q t, t∈Icc (F.cut q.castSucc) (F.cut q.succ) →
      v t=PolynomialModule.eval t (U q))
    (I : TimePartition T) {eig : ℝ} (heig : 0<eig)
    (k : ℕ) (hk : 1≤k) (L : E →L[ℝ] ℝ) :
    ∃ u : (i : Fin I.slabCount) → Lp E 2 (volume.restrict (I.slab i)),
    ∃ B : Fin I.slabCount → PolynomialModule ℝ E,
    ∃ g : (i : Fin I.slabCount) → Lp ℝ 2
      (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
    ∃ A : Fin I.slabCount → ℝ[X],
      let d := fun i t => L (v t-PolynomialModule.eval t (B i))
      let energy := fun i => eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ), (d i t)^2)
        + eig⁻¹*‖g i‖^2
      (∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
        IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
          (I.cut_strictMono i.castSucc_lt_succ) k (u i) (B i)) ∧
      (∀ i q, ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        g i t=L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
      (∀ i, (A i).natDegree≤1 ∧ (A i).natDegree≤k) ∧
      (∀ i, eig*I.slabLength i<1 →
        (A i).eval (I.cut i.castSucc)=d i (I.cut i.castSucc) ∧
        (A i).eval (I.cut i.succ)=d i (I.cut i.succ)) ∧
      (∀ i, 1≤eig*I.slabLength i → A i=0) ∧
      (∑ i : Fin I.slabCount, if eig*I.slabLength i<1 then
        eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).eval t)^2)+
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((A i).derivative.eval t)^2)
        else 0) ≤ 6*(∑ i : Fin I.slabCount, if eig*I.slabLength i<1 then energy i else 0) ∧
      (∑ i : Fin I.slabCount, if 1≤eig*I.slabLength i then
        (d i (I.cut i.castSucc))^2+(d i (I.cut i.succ))^2 else 0) ≤
        4*(∑ i : Fin I.slabCount, if 1≤eig*I.slabLength i then energy i else 0) := by
  classical
  have cut_mem (q : Fin (I.slabCount+1)) : I.cut q∈Icc 0 T.val := by
    constructor
    · rw [← I.cut_zero]
      exact I.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← I.cut_last]
      exact I.cut_strictMono.monotone (Fin.le_last _)
  have hs (i : Fin I.slabCount) : 0<I.slabLength i :=
    sub_pos.mpr (I.cut_strictMono i.castSucc_lt_succ)
  have hend (i : Fin I.slabCount) : I.cut i.castSucc+I.slabLength i=I.cut i.succ := by
    dsimp [TimePartition.slabLength]
    ring
  have hmem : MemLp v 2 (volume.restrict (Icc 0 T.val)) :=
    (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Icc)).mpr
      (hc.norm.pow 2).integrableOn_Icc
  have hμ (i : Fin I.slabCount) : volume.restrict (I.slab i) ≤ volume.restrict (Icc 0 T.val) :=
    Measure.restrict_mono_set volume (fun t ht =>
      ⟨(cut_mem i.castSucc).1.trans ht.1.le,ht.2.trans (cut_mem i.succ).2⟩)
  let u (i : Fin I.slabCount) : Lp E 2 (volume.restrict (I.slab i)) :=
    ((hmem.mono_measure (hμ i))).toLp v
  have hu (i : Fin I.slabCount) : ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v :=
    ((hmem.mono_measure (hμ i))).coeFn_toLp
  let B (i : Fin I.slabCount) := (heatTimeMomentOn_existsUnique_internal
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) k (u i)).choose
  have hB (i : Fin I.slabCount) : IsHeatTimeMomentOnInternal
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) k (u i) (B i) :=
    (heatTimeMomentOn_existsUnique_internal _ _ _ k (u i)).choose_spec.1
  let d := fun i t => L (v t-PolynomialModule.eval t (B i))
  have hlocal (i : Fin I.slabCount) :
      ∃ g : Lp ℝ 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
        (∀ q,∀ᵐ t ∂volume.restrict (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
          g t=L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
        (eig*I.slabLength i≤1 →
          let C := heatSpectralAffineCorrectionInternal (I.cut i.castSucc) (I.slabLength i)
            (d i (I.cut i.castSucc)) (d i (I.cut i.succ))
          eig*(∫ t in I.cut i.castSucc..I.cut i.succ,(C.eval t)^2)+
          eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ,(C.derivative.eval t)^2) ≤6*eig⁻¹*‖g‖^2) ∧
        (1≤eig*I.slabLength i → ∀ y,y=I.cut i.castSucc ∨ y=I.cut i.succ →
          (d i y)^2≤2*(eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),(d i t)^2)+eig⁻¹*‖g‖^2)) := by
    have hb : I.cut i.castSucc+I.slabLength i≤T.val := by
      rw [hend i]
      exact (cut_mem i.succ).2
    have transport (b : ℝ) (e : I.cut i.castSucc+I.slabLength i=b)
        (hab : I.cut i.castSucc<b)
        (ui : Lp E 2 (volume.restrict (Ioc (I.cut i.castSucc) b)))
        (hui : ⇑ui =ᵐ[volume.restrict (Ioc (I.cut i.castSucc) b)] v)
        (hBi : IsHeatTimeMomentOnInternal (I.cut i.castSucc) b hab k ui (B i)) :
      ∃ g : Lp ℝ 2 (volume.restrict (Ioo (I.cut i.castSucc) (b))),
        (∀ q,∀ᵐ t ∂volume.restrict (F.slab q ∩ Ioo (I.cut i.castSucc) (b)),
          g t=L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) ∧
        (eig*I.slabLength i≤1 →
          let C := heatSpectralAffineCorrectionInternal (I.cut i.castSucc) (I.slabLength i)
            (d i (I.cut i.castSucc)) (d i (b))
          eig*(∫ t in I.cut i.castSucc..b,(C.eval t)^2)+
          eig⁻¹*(∫ t in I.cut i.castSucc..b,(C.derivative.eval t)^2) ≤6*eig⁻¹*‖g‖^2) ∧
        (1≤eig*I.slabLength i → ∀ y,y=I.cut i.castSucc ∨ y=b →
          (d i y)^2≤2*(eig*(∫ t in Ioo (I.cut i.castSucc) (b),(d i t)^2)+eig⁻¹*‖g‖^2)) := by
      subst b
      exact F.spectralMomentDiscrepancy_internal U v hc hv
        (cut_mem i.castSucc).1 (hs i) hb heig (B i) ui hui hBi L
    exact transport (I.cut i.succ) (hend i) (I.cut_strictMono i.castSucc_lt_succ)
      (u i) (hu i) (hB i)
  choose g hrep hshort hlong using hlocal
  let energy := fun i => eig*(∫ t in Ioo (I.cut i.castSucc) (I.cut i.succ),(d i t)^2)+eig⁻¹*‖g i‖^2
  have henergy (i : Fin I.slabCount) : eig⁻¹*‖g i‖^2≤energy i :=
    le_add_of_nonneg_left (mul_nonneg heig.le (integral_nonneg fun _ => sq_nonneg _))
  let A := fun i : Fin I.slabCount => if eig*I.slabLength i<1 then
    heatSpectralAffineCorrectionInternal (I.cut i.castSucc) (I.slabLength i)
      (d i (I.cut i.castSucc)) (d i (I.cut i.succ)) else 0
  refine ⟨u,B,g,A,?_,hrep,?_,?_,?_,?_,?_⟩
  · exact fun i => ⟨hu i,hB i⟩
  · intro i
    have hd : (A i).natDegree≤1 := by
      by_cases hi : eig*I.slabLength i<1
      · simp only [A,ite_eq_left hi]
        dsimp [heatSpectralAffineCorrectionInternal]
        compute_degree
      · simp only [A,ite_eq_right hi,natDegree_zero,Nat.zero_le]
    exact ⟨hd,hd.trans hk⟩
  · intro i hi
    have hp := heatSpectralAffineCorrection_endpoints_internal (hs i) (I.cut i.castSucc)
      (d i (I.cut i.castSucc)) (d i (I.cut i.succ))
    rw [hend i] at hp
    simpa only [A,ite_eq_left hi] using hp
  · intro i hi
    exact ite_eq_right (not_lt.mpr hi)
  · have hi (i : Fin I.slabCount) :
        (if eig*I.slabLength i<1 then
          eig*(∫ t in I.cut i.castSucc..I.cut i.succ,((A i).eval t)^2)+
          eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ,((A i).derivative.eval t)^2) else 0) ≤
        6*(if eig*I.slabLength i<1 then energy i else 0) := by
      by_cases h : eig*I.slabLength i<1
      · have H := hshort i h.le
        dsimp only at H
        simp only [A,ite_eq_left h]
        have h6 : 6*eig⁻¹*‖g i‖^2≤6*energy i := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (henergy i) (by norm_num)
        exact H.trans h6
      · simp only [ite_eq_right h,mul_zero,le_refl]
    calc
      _ ≤ ∑ i : Fin I.slabCount, 6*(if eig*I.slabLength i<1 then energy i else 0) :=
        Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by rw [Finset.mul_sum]
  · have hi (i : Fin I.slabCount) :
        (if 1≤eig*I.slabLength i then
          (d i (I.cut i.castSucc))^2+(d i (I.cut i.succ))^2 else 0) ≤
        4*(if 1≤eig*I.slabLength i then energy i else 0) := by
      by_cases h : 1≤eig*I.slabLength i
      · simp only [ite_eq_left h]
        exact (add_le_add (hlong i h _ (.inl rfl)) (hlong i h _ (.inr rfl))).trans_eq (by ring)
      · simp only [ite_eq_right h,mul_zero,le_refl]
    calc
      _ ≤ ∑ i : Fin I.slabCount, 4*(if 1≤eig*I.slabLength i then energy i else 0) :=
        Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by rw [Finset.mul_sum]

end SpaceTimeOptimality.Optimality
