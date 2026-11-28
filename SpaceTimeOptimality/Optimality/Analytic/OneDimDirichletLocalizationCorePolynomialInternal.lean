module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationAffineInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayAdmissibleInternal

/-! Source endpoint joins and the corrected degree-k physical polynomial
on each individual slab of the three-neighbor overlay. -/

@[expose] public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain

/-- The adjacent-core L² projection space at the two physical ends
of slab i. The clamped end repeats the only neighboring core. -/
def OneDimSpaceTimeMesh.dirichletEndpointCoreInternal (M : OneDimSpaceTimeMesh D roots T) (i : Fin M.time.slabCount)
    (right : Bool) : OneDimForestMesh D roots :=
  if right then (M.spatial i).treeJoin (M.spatial (overlayNextIndex i))
  else (M.spatial (overlayPrevIndex i)).treeJoin (M.spatial i)

theorem OneDimSpaceTimeMesh.dirichletEndpointCore_matching_internal (M : OneDimSpaceTimeMesh D roots T)
    {i j : Fin M.time.slabCount} (h : i.succ=j.castSucc) :
    M.dirichletEndpointCoreInternal i true=M.dirichletEndpointCoreInternal j false := by
  have idx {n : ℕ} (a b : Fin n) (eqn : a.succ=b.castSucc) : overlayNextIndex a=b ∧ overlayPrevIndex b=a := by
    cases n with
    | zero => exact Fin.elim0 a
    | succ n =>
      have e : a.val+1=b.val := congrArg Fin.val eqn
      let t : Fin n := ⟨a.val,by have := b.isLt; omega⟩
      have ha : t.castSucc=a := Fin.ext rfl
      have hb : t.succ=b := Fin.ext e
      rw [← ha,← hb]
      simp [overlayNextIndex,overlayPrevIndex]
  obtain ⟨hn,hp⟩ := idx i j h
  simp only [dirichletEndpointCoreInternal,ite_true,ite_false,Bool.false_eq_true,hn,hp]

theorem OneDimSpaceTimeMesh.dirichletEndpointCore_refinements_internal (M : OneDimSpaceTimeMesh D roots T)
    (i : Fin M.time.slabCount) (right : Bool) :
    (M.spatial i).Refines (M.dirichletEndpointCoreInternal i right) ∧
      (M.dirichletEndpointCoreInternal i right).Refines (M.neighborOverlayInternal.spatial i) := by
  let A := M.spatial (overlayPrevIndex i)
  let B := M.spatial i
  let C := M.spatial (overlayNextIndex i)
  change B.Refines _ ∧ OneDimForestMesh.Refines _ ((A.treeJoin B).treeJoin C)
  cases right
  · exact ⟨A.refines_treeJoin_right B,(A.treeJoin B).refines_treeJoin_left C⟩
  · exact ⟨B.refines_treeJoin_left C,OneDimForestMesh.refines_treeJoin_least
      (OneDimForestMesh.refines_trans (A.refines_treeJoin_right B) ((A.treeJoin B).refines_treeJoin_left C))
      ((A.treeJoin B).refines_treeJoin_right C)⟩

/-- Corrected physical polynomial on one core slab. Applying the active
core projector to the temporal candidate gives its bulk polynomial.
The affine correction supplies the two shared projected endpoint values. -/
noncomputable def OneDimSpaceTimeMesh.dirichletCorrectedPolynomialInternal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (i : Fin M.time.slabCount) (W : PolynomialModule ℝ V) : PolynomialModule ℝ V :=
  let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
  let Q := fun r => (M.dirichletEndpointCoreInternal i r).dirichletSpatialProjectorLinearInternal p
  let a := M.time.cut i.castSucc
  let b := M.time.cut i.succ
  PolynomialModule.map ℝ P W+oneDimDirichletAffineCorrectionInternal a b
    (Q false (PolynomialModule.eval a W)-P (PolynomialModule.eval a W))
    (Q true (PolynomialModule.eval b W)-P (PolynomialModule.eval b W))

/-- Exact endpoints, nominal degree and actual overlay-space membership
of the corrected polynomial, with no spatial projector bound needed to
construct the trial. -/
theorem OneDimSpaceTimeMesh.dirichletCorrectedPolynomial_spec_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k.val<n → W.coeff n=0) :
    let A := M.dirichletCorrectedPolynomialInternal p i W
    let Q := fun r => (M.dirichletEndpointCoreInternal i r).dirichletSpatialProjectorLinearInternal p
    let a := M.time.cut i.castSucc
    let b := M.time.cut i.succ
    (∀ n,k.val<n → A.coeff n=0) ∧
      PolynomialModule.eval a A=Q false (PolynomialModule.eval a W) ∧
      PolynomialModule.eval b A=Q true (PolynomialModule.eval b W) ∧
      ∀ t,PolynomialModule.eval t A∈oneDimConformingFESpace D roots p (M.neighborOverlayInternal.spatial i) := by
  intro A Q a b
  let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
  let l := Q false (PolynomialModule.eval a W)-P (PolynomialModule.eval a W)
  let r := Q true (PolynomialModule.eval b W)-P (PolynomialModule.eval b W)
  let c := oneDimDirichletAffineCorrectionInternal a b l r
  have hp := oneDimDirichletAffineCorrection_spec_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) l r
  have he (t) : PolynomialModule.eval t A=P (PolynomialModule.eval t W)+PolynomialModule.eval t c := by
    rw [show A=PolynomialModule.map ℝ P W+c from rfl,map_add,show PolynomialModule.eval t (PolynomialModule.map ℝ P W)=_ from PolynomialModule.eval_map ℝ P W t]
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    change P (W.coeff n)+c.coeff n=0
    rw [hW n hn,map_zero,hp.1 n (by have := k.property; omega),add_zero]
  · rw [he,hp.2.1]
    dsimp only [l]
    abel
  · rw [he,hp.2.2.1]
    dsimp only [r]
    abel
  · intro t
    let S := oneDimConformingFESpaceSubmodule D roots p (M.neighborOverlayInternal.spatial i)
    have hS : (S : Set V)=oneDimConformingFESpace D roots p (M.neighborOverlayInternal.spatial i) := oneDimConformingFESpaceSubmodule_coe ..
    have hjoin (s : Bool) (v : V) : Q s v∈S := by
      change _∈(S : Set V)
      rw [hS]
      apply oneDimConformingFESpace_subset_of_refines p (M.dirichletEndpointCore_refinements_internal i s).2
      exact ((oneDimSpatialH10Projection_iff D roots p (M.dirichletEndpointCoreInternal i s) v _).mpr rfl).1
    have hcore (v : V) : P v∈S := by
      have h := M.dirichletEndpointCore_refinements_internal i true
      change _∈(S : Set V)
      rw [hS]
      apply oneDimConformingFESpace_subset_of_refines p (OneDimForestMesh.refines_trans h.1 h.2)
      exact ((oneDimSpatialH10Projection_iff D roots p (M.spatial i) v _).mpr rfl).1
    rw [he,hp.2.2.2.1 t,← hS]
    exact S.add_mem (hcore _) (S.add_mem (S.smul_mem _ (S.sub_mem (hjoin false _) (hcore _)))
      (S.smul_mem _ (S.sub_mem (hjoin true _) (hcore _))))

end SpaceTimeOptimality.Optimality
