module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationOverlayTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationOverlayPriceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationAmbientEnergyInternal

/-! A single same-trace trial on the actual spatial realization with
its full ambient graph distance to the temporal candidate bounded by
the practical core prices. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The source's actual same-trace overlay trial, with the full
mesh-independent parabolic graph norm compared to the temporal
candidate. The latter is any continuous degree-k physical polynomial
path with the resolved initial value. -/
theorem OneDimSpaceTimeMesh.exists_dirichletOverlayTrial_graphPrice_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (hf : ∀ i,(OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩).Refines (M.spatial i))
    (C : ℝ) (hC : 0≤C)
    (hcore : ∀ i (z : V),‖oneDimSpatialH10Projection D roots p (M.spatial i) z‖≤C*‖z‖)
    (hends : ∀ i (s : Bool) (z : V),‖oneDimSpatialH10Projection D roots p (M.dirichletEndpointCoreInternal i s) z‖≤C*‖z‖)
    (w : HeatAmbientXFTCIntersection n₁ D.openDomain T) (v : C(Icc (0:ℝ) T.val,V))
    (hv : ∀ᵐ t ∂μT,∀ ht : t∈Icc 0 T.val,v ⟨t,ht⟩=(show Lp V 2 μT from w.val.1) t)
    (W : Fin M.time.slabCount → PolynomialModule ℝ V) (hW : ∀ i n,k.val<n → (W i).coeff n=0)
    (hP : ∀ i t,t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ) →
      ∀ ht : t∈Icc 0 T.val,v ⟨t,ht⟩=PolynomialModule.eval t (W i))
    (hfe : v ⟨0,le_rfl,T.property.le⟩∈oneDimConformingFESpace D roots p (M.spatial ⟨0,M.time.slabCount_pos⟩))
    (z : Lp V 2 μT) (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT) :
    let U := M.neighborOverlayInternal
    ∃ u : OneDimRadauTrialGlobalLpIntersection D roots T U p k,
      let G := oneDimRadauTrialContinuousRepresentative D roots T U p k u
      G ⟨0,le_rfl,T.property.le⟩=v ⟨0,le_rfl,T.property.le⟩ ∧
      (∀ i t,t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        G ⟨t,ht⟩=PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i (W i))) ∧
      ‖heatAmbientGraphPointInternal n₁ D.openDomain T (oneDimRadauTrialAmbientX_internal D roots T U p k u)-
        heatAmbientGraphPointInternal n₁ D.openDomain T w‖^2 ≤
        (oneDimDirichletTransferSquaredConstantInternal k.val Cr.val C*(2*(1+C)^2))*
          (‖(show Lp V 2 μT from w.val.1)-z‖^2+∑ i,oneDimSearchForestPriceInternal p z f (M.time.slab i) (M.spatial i)) := by
  intro U
  have hc (j : Fin (M.time.slabCount+1)) : M.time.cut j∈Icc 0 T.val := by
    constructor
    · rw [← M.time.cut_zero]
      exact M.time.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← M.time.cut_last]
      exact M.time.cut_strictMono.monotone (Fin.le_last _)
  have hmatch (i j : Fin M.time.slabCount) (h : i.succ=j.castSucc) :
      PolynomialModule.eval (M.time.cut i.succ) (W i)=PolynomialModule.eval (M.time.cut j.castSucc) (W j) := by
    rw [← hP i _ ⟨(M.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩ (hc _),
      ← hP j _ ⟨le_rfl,(M.time.cut_strictMono j.castSucc_lt_succ).le⟩ (hc _)]
    exact congrArg v (Subtype.ext (congrArg M.time.cut h))
  let i : Fin M.time.slabCount := ⟨0,M.time.slabCount_pos⟩
  have hz : M.time.cut i.castSucc=0 := M.time.cut_zero
  have hinit := (hP i 0 ⟨hz.le,(hc i.succ).1⟩ ⟨le_rfl,T.property.le⟩).symm
  obtain ⟨u,h₀,hU⟩ := M.exists_dirichletCorrectedOverlayTrial_internal p k _ W hW hmatch hinit hfe
  refine ⟨u,h₀,hU,?_⟩
  let G := oneDimRadauTrialContinuousRepresentative D roots T U p k u
  let A := oneDimRadauTrialAmbientX_internal D roots T U p k u
  have hG := (oneDimRadauTrialContinuousRepresentative_iff D roots T U p k u G).mp rfl
  have hA : A.val.1=u.val.val := oneDimRadauTrialAmbientX_value_internal D roots T U p k u
  have hrep : ∀ᵐ t ∂μT,∀ ht : t∈Icc 0 T.val,(G-v) ⟨t,ht⟩=(show Lp V 2 μT from A.val.1-w.val.1) t := by
    rw [hA]
    filter_upwards [hG,hv,Lp.coeFn_sub u.val.val (show Lp V 2 μT from w.val.1)] with t hu hw he
    intro ht
    exact (congrArg₂ (·-·) (hu ht) (hw ht)).trans he.symm
  let R := fun j => M.dirichletCorrectedPolynomialInternal p j (W j)-W j
  have hR (j) (t) (ht : t∈Icc (M.time.cut j.castSucc) (M.time.cut j.succ)) (hT : t∈Icc 0 T.val) :
      (G-v) ⟨t,hT⟩=PolynomialModule.eval t (R j) := by
    change G _-v _=PolynomialModule.eval t (_-_)
    rw [map_sub,hU j t ht hT,hP j t ht hT]
  have hw (j) : ⇑(show Lp V 2 μT from w.val.1)=ᵐ[volume.restrict (M.time.slab j)] fun t => PolynomialModule.eval t (W j) := by
    have hμ : volume.restrict (M.time.slab j)≤μT := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T M.time j]
      exact heatTimeSlabMeasure_le_global_internal T M.time j
    filter_upwards [hv.filter_mono (ae_mono hμ),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=M.time.cut j.castSucc) (b:=M.time.cut j.succ))] with t he ht
    have hT := oneDimSlab_mem_global_internal M j ⟨t,ht⟩
    exact (he hT).symm.trans (hP j t ⟨ht.1.le,ht.2⟩ hT)
  have h0 : (G-v) ⟨0,le_rfl,T.property.le⟩=0 := sub_eq_zero.mpr h₀
  exact (oneDimDirichlet_ambientDistance_eq_internal M.time A w (G-v) R hrep h0 hR).le.trans
    (M.dirichletCorrectedPolynomial_price_internal p k.val gStar Cg Cr hf C hC hcore hends _ z f W hW hw)

end SpaceTimeOptimality.Optimality
