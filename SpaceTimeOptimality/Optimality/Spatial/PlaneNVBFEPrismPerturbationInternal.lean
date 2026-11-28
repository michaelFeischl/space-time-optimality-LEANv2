module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualDifferenceInternal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Reverse triangle estimate for the literal spatial indicator on source Y_I. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem weighted_norm_diff {E : Type*} [NormedAddCommGroup E]
    (w : ℝ) (hw : 0≤w) (u v : E) :
    |Real.sqrt (w*‖u‖^2)-Real.sqrt (w*‖v‖^2)| ≤ Real.sqrt (w*‖u-v‖^2) := by
  simp only [Real.sqrt_mul hw,Real.sqrt_sq (norm_nonneg _)]
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (Real.sqrt_nonneg _)

private theorem aggregate {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (hc : ∀ i,0≤c i)
    (h : ∀ i,|Real.sqrt (a i)-Real.sqrt (b i)|≤Real.sqrt (c i)) :
    |Real.sqrt (∑ i,a i)-Real.sqrt (∑ i,b i)|≤Real.sqrt (∑ i,c i) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (a i))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (b i))
  have hnx : ‖x‖=Real.sqrt (∑ i,a i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [x,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ha _)]
  have hny : ‖y‖=Real.sqrt (∑ i,b i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hb _)]
  rw [← hnx,← hny]
  apply (abs_norm_sub_norm_le x y).trans
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hc i))]
  apply Finset.sum_le_sum
  intro i _
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa only [PiLp.sub_apply,x,y,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hc i)] using hi

private theorem sum_channels {F : Type*} [Fintype F] (a b : ℝ) (c d : F → ℝ) :
    (∑ t : (Unit ⊕ F) × Bool, Sum.elim
      (fun _ : Unit => if t.2 then a else b)
      (fun e : F => if t.2 then c e else d e) t.1) = a+b+(∑ e : F, (c e+d e)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true]

/-- The full cell-and-face spatial indicator obeys the reverse triangle
bound by the zero-load indicator of the actual trial difference. -/
theorem planeNVBFEPrismSpatialIndicator_reverseTriangle_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B D : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) :
    |Real.sqrt (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val -
      Real.sqrt (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i D f n).val| ≤
      Real.sqrt (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i (B-D) 0 n).val := by
  let h := (a.nodeTriangle ((M i).val.leafNodes.get n)).estimatorSizeInternal
  let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
    (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
  have hh : 0≤h := (planeNVBReducedCell_size_internal I M i n).1.le
  have hle : h≤H := (planeNVBReducedCell_size_internal I M i n).2
  have hd : 0≤H-h := sub_nonneg.mpr hle
  have hs : 0≤H^2-h^2 := sub_nonneg.mpr (pow_le_pow_left₀ hh hle 2)
  let F := Σ l : Fin 3, (M i).facetNeighborsInternal n l
  let A := (Unit ⊕ F) × Bool
  let energy (X : planeNVBSlabFETrialInternal I M p k i)
      (g : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) : A → ℝ := fun t =>
    Sum.elim
      (fun _ : Unit => if t.2 then h^2*‖planeNVBFECellResidualTimeInternal I (M i) p X.val g i n‖^2
        else (H^2-h^2)*‖I.endpointComplementProjection i k.val _
          (planeNVBFECellResidualTimeInternal I (M i) p X.val g i n)‖^2)
      (fun e : F => if t.2 then h*‖planeNVBFEFacetJumpTimeInternal I (M i) p X.val i ⟨n,e.1,e.2⟩‖^2
        else (H-h)*‖I.endpointComplementProjection i k.val _
          (planeNVBFEFacetJumpTimeInternal I (M i) p X.val i ⟨n,e.1,e.2⟩)‖^2)
      t.1
  have nonneg (X g t) : 0≤energy X g t := by
    rcases t with ⟨e,b⟩
    rcases e with u | ⟨l,s⟩ <;> cases b <;> dsimp only [energy,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have total (X g) : ∑ t,energy X g t =
      (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i X g n).val := by
    rw [planeNVBFEPrismSpatialIndicatorSq_eq_internal]
    have eq := sum_channels
      (h^2*‖planeNVBFECellResidualTimeInternal I (M i) p X.val g i n‖^2)
      ((H^2-h^2)*‖I.endpointComplementProjection i k.val _
        (planeNVBFECellResidualTimeInternal I (M i) p X.val g i n)‖^2)
      (fun e : F => h*‖planeNVBFEFacetJumpTimeInternal I (M i) p X.val i ⟨n,e.1,e.2⟩‖^2)
      (fun e : F => (H-h)*‖I.endpointComplementProjection i k.val _
        (planeNVBFEFacetJumpTimeInternal I (M i) p X.val i ⟨n,e.1,e.2⟩)‖^2)
    change (∑ t,energy X g t) = _ at eq
    exact eq.trans (congrArg (fun z : ℝ =>
      h^2*‖planeNVBFECellResidualTimeInternal I (M i) p X.val g i n‖^2+
      (H^2-h^2)*‖I.endpointComplementProjection i k.val _
        (planeNVBFECellResidualTimeInternal I (M i) p X.val g i n)‖^2+z)
      (Fintype.sum_sigma _))
  rw [← total B f,← total D f,← total (B-D) 0]
  apply aggregate _ _ _ (nonneg B f) (nonneg D f) (nonneg (B-D) 0)
  rintro ⟨e,b⟩
  rcases e with u | ⟨l,s⟩
  · cases b
    · have eq := congrArg (I.endpointComplementProjection i k.val _)
        (planeNVBFECellResidualTime_sub_internal I (M i) p B.val D.val i f n)
      simp only [map_sub] at eq
      simpa only [energy,Submodule.coe_sub,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,← eq] using weighted_norm_diff (H^2-h^2) hs
        (I.endpointComplementProjection i k.val _ (planeNVBFECellResidualTimeInternal I (M i) p B.val f i n))
        (I.endpointComplementProjection i k.val _ (planeNVBFECellResidualTimeInternal I (M i) p D.val f i n))
    · simpa only [energy,Submodule.coe_sub,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,← planeNVBFECellResidualTime_sub_internal I (M i) p B.val D.val i f n] using
        weighted_norm_diff (h^2) (sq_nonneg h)
          (planeNVBFECellResidualTimeInternal I (M i) p B.val f i n)
          (planeNVBFECellResidualTimeInternal I (M i) p D.val f i n)
  · cases b
    · have eq := congrArg (I.endpointComplementProjection i k.val _)
        (planeNVBFEFacetJumpTime_sub_internal I (M i) p B.val D.val i ⟨n,l,s⟩)
      simp only [map_sub] at eq
      simpa only [energy,Submodule.coe_sub,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,← eq] using weighted_norm_diff (H-h) hd
        (I.endpointComplementProjection i k.val _ (planeNVBFEFacetJumpTimeInternal I (M i) p B.val i ⟨n,l,s⟩))
        (I.endpointComplementProjection i k.val _ (planeNVBFEFacetJumpTimeInternal I (M i) p D.val i ⟨n,l,s⟩))
    · simpa only [energy,Submodule.coe_sub,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,← planeNVBFEFacetJumpTime_sub_internal I (M i) p B.val D.val i ⟨n,l,s⟩] using
        weighted_norm_diff h hh
          (planeNVBFEFacetJumpTimeInternal I (M i) p B.val i ⟨n,l,s⟩)
          (planeNVBFEFacetJumpTimeInternal I (M i) p D.val i ⟨n,l,s⟩)

end SpaceTimeOptimality.Optimality
