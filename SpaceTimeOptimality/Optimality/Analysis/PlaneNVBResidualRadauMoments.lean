module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauNodalWeightedEnergy
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentMapInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabCharacterization
import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlabPropertiesInternal

/-! Radau samples of the actual residual and jumps compared with their physical
cell and directed-face indicators, including the outgoing weights. -/

public section
open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "H" => SpatialL2 n₂ Ω

private theorem inner_sub_eq_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ ν : Measure ℝ} (h : μ=ν) (x y z : Lp V 2 μ) (u v w : Lp V 2 ν)
    (x' : ⇑x=ᵐ[μ] ⇑u) (y' : ⇑y=ᵐ[μ] ⇑v) (z' : ⇑z=ᵐ[μ] ⇑w) :
    inner ℝ (x-y) z=inner ℝ (u-v) w := by
  subst ν
  rw [Lp.ext x',Lp.ext y',Lp.ext z']

private theorem loadMoment (I : TimePartition T) (i : Fin I.slabCount) (k : ℕ)
    (f : Lp H 2 (volume.restrict (Ioo 0 T.val))) :
    let F := ((Lp.memLp f).mono_measure (I.radauAdjoint_slab_measure_le_global_internal i)).toLp f
    IsHeatTimeMomentOnInternal _ _ (I.cut_strictMono i.castSucc_lt_succ) k F
      (heatTemporalProjectLoadOnSlab n₂ Ω T I k f i).val := by
  intro F
  let μ := volume.restrict (I.slab i)
  let a := I.cut i.castSucc
  let b := I.cut i.succ
  let hab := I.cut_strictMono i.castSucc_lt_succ
  let G := heatTemporalProjectLoadOnSlab n₂ Ω T I k f i
  let R := heatRestrictLoadToSlab n₂ Ω T I f i
  let hμ : μ=volume.restrict (Ioo a b) := restrict_Ioo_eq_restrict_Ioc.symm
  have rep (q : HeatTemporalPolynomialLe n₂ Ω k) :
      ⇑(heatPolynomialModule_evalLp_Ioc_internal a b hab q.val) =ᵐ[μ] ⇑(q.evalLp a b) :=
    (heatPolynomialModule_eval_memLp_Ioc_internal q.val a b hab).coeFn_toLp.trans
      ((heatTemporalPolynomial_eval_memLp_internal q.val a b).coeFn_toLp.filter_mono (ae_mono hμ.le)).symm
  refine ⟨G.property,?_⟩
  intro B deg
  let test : HeatTemporalPolynomialLe n₂ Ω k := ⟨B,deg⟩
  have orth := ((heatTemporalProjectLoadOnSlab_iff n₂ Ω T I k f i G).mpr rfl) test
  refine Eq.trans (inner_sub_eq_of_ae hμ F _ _ R (G.evalLp a b) (test.evalLp a b) ?_ (rep G) (rep test)) orth
  exact ((Lp.memLp f).mono_measure (I.radauAdjoint_slab_measure_le_global_internal i)).coeFn_toLp.trans
    ((heatRestrictLoadToSlab_ae n₂ Ω T I f i).filter_mono (ae_mono hμ.le)).symm

private theorem moment_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} {h : a<b} {k : ℕ} {u : Lp E 2 (volume.restrict (Ioc a b))} {P : PolynomialModule ℝ E}
    (hm : IsHeatTimeMomentOnInternal a b h k u P) (D Z : PolynomialModule ℝ E)
    (hd : ∀ m,k<m → D.coeff m=0) (hz : ∀ m,k<m → Z.coeff m=0) :
    let L := heatPolynomialModule_evalLp_Ioc_internal (E:=E) a b h
    IsHeatTimeMomentOnInternal a b h k (u-L D+L Z) (P-D+Z) := by
  intro L
  constructor
  · intro m hmk
    change P.coeff m-D.coeff m+Z.coeff m=0
    rw [hm.1 m hmk,hd m hmk,hz m hmk,sub_zero,add_zero]
  intro B hB
  have eq : L (P-D+Z) = L P-L D+L Z := by
    apply Lp.ext
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal (P-D+Z) a b h).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal P a b h).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal D a b h).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal Z a b h).coeFn_toLp,
      Lp.coeFn_add (L P-L D) (L Z),Lp.coeFn_sub (L P) (L D)] with t hp hu hd hz ha hs
    exact hp.trans ((map_add (PolynomialModule.eval t) _ _).trans
      ((congrArg₂ (·+·) ((map_sub (PolynomialModule.eval t) _ _).trans (congrArg₂ (·-·) hu.symm hd.symm))
        hz.symm).trans ((congrArg₂ (·+·) hs.symm rfl).trans ha.symm)))
  change inner ℝ (u-L D+L Z-L (P-D+Z)) (L B) = 0
  rw [eq,show u-L D+L Z-(L P-L D+L Z)=u-L P by abel]
  exact hm.2 B hB

/-- The nodal test weights on a planar cell bound the exact projected volume
residual samples by the cell's two physical estimator terms. -/
theorem PlaneNVBMeshV2.radau_cellResidual_weighted_bound
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (I : TimePartition T) (i : Fin I.slabCount)
    (p : {d : ℕ // 1≤d}) (j : ℕ) (n : Fin M.val.leafNodes.length)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (deg : ∀ m,j+2<m → B.coeff m=0)
    (f : Lp H 2 (volume.restrict (Ioo 0 T.val))) (low high : ℝ) (pos : 0≤low) (order : low≤high) :
    let W := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
    let rule := I.rightRadauSelectedPhysicalRuleAllInternal i j
    (∑ l,let t := I.rightRadauNode i j l
         rule.weight l*((if l=Fin.last (j+1) then high else low)*
           ‖M.facetCellResidualInternal p n (PolynomialModule.eval t B) (PolynomialModule.eval t W)
             (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val‖^2)) ≤
      ((j:ℝ)+3)^2*I.weightedEndpointEnergyInternal i (j+2) low high (planeNVBFECellResidualTimeInternal I M p B f i n) := by
  intro W rule
  let R := M.cellL2RestrictionInternal _ (List.get_mem _ n)
  let Dmap := (R.comp (spatialH10ValueContinuousInternal n₂ Ω)).comp (planeNVBConformingFESubmoduleInternal p M).subtypeL
  let Lap := M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n) (List.get_mem _ n)
  let D := PolynomialModule.map ℝ Dmap.toLinearMap (heatPolynomialModuleDerivativeInternal B)
  let Z := PolynomialModule.map ℝ Lap B
  let F := PolynomialModule.map ℝ R.toLinearMap W
  have hd (m) (h : j+2<m) : D.coeff m=0 := by
    change Dmap ((heatPolynomialModuleDerivativeInternal B).coeff m)=0
    rw [heatPolynomialModuleDerivative_coeff_eq_zero B (j+1) deg m (by omega),map_zero]
  have hz (m) (h : j+2<m) : Z.coeff m=0 := by
    change Lap (B.coeff m)=0
    rw [deg m h,map_zero]
  have moment := moment_shift (heatTimeMomentOn_mapCLM_internal (loadMoment I i (j+2) f) R) D Z hd hz
  have h := I.radauNodalMoment_weighted_energy i j low high pos order (planeNVBFECellResidualTimeInternal I M p B f i n) (F-D+Z) moment
  have ev (t : ℝ) : PolynomialModule.eval t (F-D+Z) =
      M.facetCellResidualInternal p n (PolynomialModule.eval t B) (PolynomialModule.eval t W)
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val := by
    rw [map_add,map_sub]
    exact congrArg₂ (·+·) (congrArg₂ (·-·) (PolynomialModule.eval_map ℝ R.toLinearMap W t)
      (PolynomialModule.eval_map ℝ Dmap.toLinearMap (heatPolynomialModuleDerivativeInternal B) t))
      (PolynomialModule.eval_map ℝ Lap B t)
  simpa only [ev] using h

private theorem moment_of_polynomial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (h : a<b) (k : ℕ) (P : PolynomialModule ℝ E)
    (deg : ∀ m,k<m → P.coeff m=0) :
    IsHeatTimeMomentOnInternal a b h k (heatPolynomialModule_evalLp_Ioc_internal a b h P) P := by
  refine ⟨deg,fun U _ => ?_⟩
  rw [sub_self,inner_zero_left]

/-- For each physical directed face, all flux-jump samples are values of the
actual degree-k jump field, so its moment projection is exact. -/
theorem PlaneNVBMeshV2.radau_facetJump_weighted_bound
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (I : TimePartition T) (i : Fin I.slabCount)
    (p : {d : ℕ // 1≤d}) (j : ℕ) (e : M.directedFacetIndexInternal)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (deg : ∀ m,j+2<m → B.coeff m=0) (low high : ℝ) (pos : 0≤low) (order : low≤high) :
    let rule := I.rightRadauSelectedPhysicalRuleAllInternal i j
    (∑ l, rule.weight l*((if l=Fin.last (j+1) then high else low)*
      ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval (I.rightRadauNode i j l) B)‖^2)) ≤
      ((j:ℝ)+3)^2*I.weightedEndpointEnergyInternal i (j+2) low high (planeNVBFEFacetJumpTimeInternal I M p B i e) := by
  intro rule
  let jump := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let Z := PolynomialModule.map ℝ jump.toLinearMap B
  have moment : IsHeatTimeMomentOnInternal _ _ (I.cut_strictMono i.castSucc_lt_succ) (j+2)
      (planeNVBFEFacetJumpTimeInternal I M p B i e) Z := by
    apply moment_of_polynomial
    intro m hm
    change jump (B.coeff m)=0
    rw [deg m hm,map_zero]
  have h := I.radauNodalMoment_weighted_energy i j low high pos order _ Z moment
  have eval (t : ℝ) : PolynomialModule.eval t Z = jump (PolynomialModule.eval t B) :=
    PolynomialModule.eval_map ℝ jump.toLinearMap B t
  simpa only [eval] using h

/-- The complete per-prism nodal sum, with the outgoing cell's size at the
right endpoint, is bounded uniformly by the full physical spatial indicator. -/
theorem PlaneNVBSpaceTimeMeshV2.radau_prism_spatial_samples
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d})
    (j : ℕ) (i : Fin Q.time.slabCount)
    (B : planeNVBSlabFETrialInternal Q.time Q.spatial p ⟨j+2,Nat.le_add_left 2 j⟩ i)
    (f : Lp H 2 (volume.restrict (Ioo 0 T.val))) (n : Fin (Q.spatial i).val.leafNodes.length) :
    let I := Q.time
    let M := Q.spatial i
    let h := (a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal
    let outgoingSize := (a.nodeTriangle ((planeNVBReducedSpatialInternal I Q.spatial i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I Q.spatial i n))).estimatorSizeInternal
    let W := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
    let rule := I.rightRadauSelectedPhysicalRuleAllInternal i j
    (∑ l,let t := I.rightRadauNode i j l
         let length := if l=Fin.last (j+1) then outgoingSize else h
         let cell := M.facetCellResidualInternal p n (PolynomialModule.eval t B.val) (PolynomialModule.eval t W)
           (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B.val)).val.value.val
         rule.weight l*(length^2*‖cell‖^2+
           ∑ d : Fin 3,∑ s : M.facetNeighborsInternal n d,
             length*‖M.facetFluxJumpInternal p n d s (PolynomialModule.eval t B.val)‖^2)) ≤
      ((j:ℝ)+3)^2*(planeNVBFEPrismSpatialIndicatorSqInternal I Q.spatial p ⟨j+2,Nat.le_add_left 2 j⟩ i B f n).val := by
  intro I M h outgoingSize W rule
  let t := I.rightRadauNode i j
  let length (l) := if l=Fin.last (j+1) then outgoingSize else h
  let cell (l) := M.facetCellResidualInternal p n (PolynomialModule.eval (t l) B.val) (PolynomialModule.eval (t l) W)
    (PolynomialModule.eval (t l) (heatPolynomialModuleDerivativeInternal B.val)).val.value.val
  let face l (d : Fin 3) (s : M.facetNeighborsInternal n d) :=
    M.facetFluxJumpInternal p n d s (PolynomialModule.eval (t l) B.val)
  let v := I.weightedEndpointEnergyInternal i (j+2) (h^2) (outgoingSize^2) (planeNVBFECellResidualTimeInternal I M p B.val f i n)
  let z (d : Fin 3) (s : M.facetNeighborsInternal n d) := I.weightedEndpointEnergyInternal i (j+2) h outgoingSize
    (planeNVBFEFacetJumpTimeInternal I M p B.val i ⟨n,d,s⟩)
  let K := ((j:ℝ)+3)^2
  have size := planeNVBReducedCell_size_internal I Q.spatial i n
  have vBound := M.radau_cellResidual_weighted_bound I i p j n B.val B.property.1 f (h^2) (outgoingSize^2) (sq_nonneg _)
    (pow_le_pow_left₀ size.1.le size.2 2)
  have eq (l : Fin (j+2)) : (if l=Fin.last (j+1) then outgoingSize^2 else h^2)=(length l)^2 := by
    by_cases h : l=Fin.last (j+1) <;> simp only [length,h,↓reduceIte]
  have vBound' : ∑ l,rule.weight l*((length l)^2*‖cell l‖^2) ≤ K*v := by
    simpa only [eq] using vBound
  have fBound (d : Fin 3) (s : M.facetNeighborsInternal n d) :
      ∑ l, rule.weight l*(length l*‖face l d s‖^2) ≤ K*z d s :=
    M.radau_facetJump_weighted_bound I i p j ⟨n,d,s⟩ B.val B.property.1 h outgoingSize size.1.le size.2
  have prism : (planeNVBFEPrismSpatialIndicatorSqInternal I Q.spatial p ⟨j+2,Nat.le_add_left 2 j⟩ i B f n).val =
      v+∑ d : Fin 3,∑ s,z d s := planeNVBFEPrismSpatialIndicatorSq_eq_internal I Q.spatial p _ i B f n
  rw [prism,mul_add]
  change (∑ l,rule.weight l*((length l)^2*‖cell l‖^2+
    ∑ d : Fin 3,∑ s : M.facetNeighborsInternal n d,length l*‖face l d s‖^2)) ≤ _
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add vBound'
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun s _ => fBound d s

end SpaceTimeOptimality.Optimality
