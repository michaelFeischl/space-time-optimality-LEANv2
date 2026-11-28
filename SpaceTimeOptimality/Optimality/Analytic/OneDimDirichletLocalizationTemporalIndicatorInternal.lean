module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationRadauDefectInternal

/-! The actual temporal indicator of the endpoint-corrected trial in
the spatial realization estimate. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "H" => SpatialVectorL2 n₁ D.openDomain

/-- The corrected trial gradient has exactly the same defect as its
bulk spatial projection. The sharp polynomial stability bound measures
the difference from the original approximation by the physical core
projection error. -/
theorem OneDimSpaceTimeMesh.dirichletOverlay_temporalDefect_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2≤q}) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k.val<n → W.coeff n=0)
    (u : OneDimRadauTrialGlobalLpIntersection D roots T M.neighborOverlayInternal p k)
    (hu : ∀ t,t∈M.time.slab i → ∀ ht : t∈Icc 0 T.val,
      oneDimRadauTrialContinuousRepresentative D roots T M.neighborOverlayInternal p k u ⟨t,ht⟩=
        PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i W))
    (d : Lp H 2 (volume.restrict (M.time.slab i)))
    (hd : OneDimTrialSlabGradientDefectInternal D roots T M.neighborOverlayInternal p k u i d) :
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let G := (oneDimGradientCLM_internal D).toLinearMap
    let Δ := M.time.radauPolynomialDefectLpInternal i (k.val-2)
    let a := M.time.cut i.castSucc
    let b := M.time.cut i.succ
    let e := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W
    d=Δ (PolynomialModule.map ℝ G (PolynomialModule.map ℝ P W)) ∧
      ‖d-Δ (PolynomialModule.map ℝ G W)‖ ≤ Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1))*
        ‖heatPolynomialModule_evalLp_Ioc_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) e‖ := by
  intro P G Δ a b e
  let B := PolynomialModule.map ℝ P W
  let A := M.dirichletCorrectedPolynomialInternal p i W
  let j := k.val-2
  have hkj : j+2=k.val := Nat.sub_add_cancel k.property
  have hA := (M.dirichletCorrectedPolynomial_spec_internal p k i W hW).1
  have hB (n) (hn : k.val<n) : B.coeff n=0 := by change P (W.coeff n)=0; rw [hW n hn,map_zero]
  have he (n) (hn : k.val<n) : e.coeff n=0 := by change W.coeff n-P (W.coeff n)=0; rw [hW n hn,map_zero,sub_zero]
  have hgrad (q : PolynomialModule ℝ V) (hq : ∀ n,k.val<n → q.coeff n=0) (n) (hn : j+2<n) :
      (PolynomialModule.map ℝ G q).coeff n=0 := by change G (q.coeff n)=0; rw [hq n (hkj ▸ hn),map_zero]
  have ha := M.neighborOverlayInternal.dirichletTrialGradientDefect_polynomial_internal p k u i A hA hu
  have hsame : d=Δ (PolynomialModule.map ℝ G A) := by
    have uniq := (oneDimTrialSlabGradientDefect_existsUnique_internal D roots T M.neighborOverlayInternal p k u i).choose_spec.2
    exact (uniq d hd).trans (uniq _ ha).symm
  let Q := fun s => (M.dirichletEndpointCoreInternal i s).dirichletSpatialProjectorLinearInternal p
  let l := Q false (PolynomialModule.eval a W)-P (PolynomialModule.eval a W)
  let r := Q true (PolynomialModule.eval b W)-P (PolynomialModule.eval b W)
  let c := oneDimDirichletAffineCorrectionInternal a b l r
  have hc : c.coeff (j+2)=0 := (oneDimDirichletAffineCorrection_spec_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) l r).1 _ (by omega)
  have htop : (PolynomialModule.map ℝ G A).coeff (j+2)=(PolynomialModule.map ℝ G B).coeff (j+2) := by
    change G (B.coeff (j+2)+c.coeff (j+2))=G (B.coeff (j+2))
    rw [hc,add_zero]
  have hb : d=Δ (PolynomialModule.map ℝ G B) := hsame.trans
    (M.time.radauDefect_eq_of_topCoeff_internal i j _ _ (hgrad A hA) (hgrad B hB) htop)
  refine ⟨hb,?_⟩
  have hsub : Δ (PolynomialModule.map ℝ G W)-Δ (PolynomialModule.map ℝ G B)=Δ (PolynomialModule.map ℝ G e) := by
    apply M.time.radauDefect_sub_of_topCoeff_internal i j _ _ _ (hgrad W hW) (hgrad B hB) (hgrad e he)
    exact (map_sub G (W.coeff (j+2)) (P (W.coeff (j+2)))).symm
  rw [hb,norm_sub_rev,hsub]
  have hnorm := (oneDimRadauGradientDefectBound_sharp_internal D T k).2 M.time i _ (hgrad e he)
  exact hnorm.trans_eq (congrArg (_ * ·) (oneDimDirichletGradient_polynomialLp_norm_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) e))

/-- With any common nonnegative oscillation, including the true load
oscillation on this physical slab, the transfer gives the printed
temporal indicator estimate. -/
theorem OneDimSpaceTimeMesh.dirichletOverlay_temporalIndicator_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2≤q}) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k.val<n → W.coeff n=0)
    (u : OneDimRadauTrialGlobalLpIntersection D roots T M.neighborOverlayInternal p k)
    (hu : ∀ t,t∈M.time.slab i → ∀ ht : t∈Icc 0 T.val,
      oneDimRadauTrialContinuousRepresentative D roots T M.neighborOverlayInternal p k u ⟨t,ht⟩=
        PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i W))
    (d : Lp H 2 (volume.restrict (M.time.slab i)))
    (hd : OneDimTrialSlabGradientDefectInternal D roots T M.neighborOverlayInternal p k u i d)
    (σ : ℝ) (hσ : 0≤σ) :
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let g := M.time.radauPolynomialDefectLpInternal i (k.val-2) (PolynomialModule.map ℝ (oneDimGradientCLM_internal D).toLinearMap W)
    let e := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W
    let E := Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1))*‖heatPolynomialModule_evalLp_Ioc_internal
      (M.time.cut i.castSucc) (M.time.cut i.succ) (M.time.cut_strictMono i.castSucc_lt_succ) e‖
    Real.sqrt (‖d‖^2+σ) ≤ ‖g‖+Real.sqrt σ+E ∧ ‖d‖^2+σ ≤ 2*(‖g‖^2+σ)+2*E^2 := by
  intro P g e E
  have h := (M.dirichletOverlay_temporalDefect_internal p k i W hW u hu d hd).2
  have hn : ‖d‖≤‖g‖+E := (norm_le_norm_add_norm_sub' d g).trans (add_le_add (le_refl _) h)
  constructor
  · have hs : Real.sqrt (‖d‖^2+σ)≤‖d‖+Real.sqrt σ := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _),by nlinarith only [Real.sq_sqrt hσ,mul_nonneg (norm_nonneg d) (Real.sqrt_nonneg σ)]⟩
    linarith only [hs,hn]
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hs,hσ,sq_nonneg (‖g‖-E)]

end SpaceTimeOptimality.Optimality
