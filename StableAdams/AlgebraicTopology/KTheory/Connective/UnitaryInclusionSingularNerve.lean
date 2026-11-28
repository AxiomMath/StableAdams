module

public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B_sing 𝒰 → B_sing GL^top(ℂ)` is a Kan–Quillen weak equivalence

* `LevelI A k`: the `k`-th nerve level of an internal category with the *induced* coordinate topology (the
  level topology is its k-ification);
* on induced levels, the unitary inclusion `gI k` has the homotopy inverse `rI k` (the polar retraction on
  every arrow; `rI ∘ gI = id`) and `gI ∘ rI ≃ id` by the polar homotopy on every arrow (`hStr`), so
  `gI k` is a homotopy equivalence (`levelHomotopyEquiv`);
* hence every level map of `arrowOf inclFunctor` is a weak homotopy equivalence
  (`isWeakHomotopyEquivalence_kC_iff`), and **`isWeakEquivalence_singNerveMap_incl`**:
  `B_sing 𝒰 → B_sing GL^top(ℂ)` is a Kan–Quillen weak equivalence;
* `isWeakEquivalence_singNerveMap_of_levelWeak`: the level criterion with weak homotopy equivalences.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology TopologicalSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The level criterion with weak homotopy equivalences -/

theorem isWeakEquivalence_singNerveMap_of_levelWeak {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)
    (h : ∀ p : ℕ, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (Φ.nerveMap.app (op ⦋p⦌)).hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence Φ.singNerveMap := by
  rw [singNerveMap_eq_gammaDiag Φ]
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun m => ?_
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ p =>
  exact isWeakEquivalence_toSSet_map _ (h p)

/-! ### Induced levels -/

/-- A nerve level with the induced coordinate topology. -/
def LevelI (A : ContArrowCat.{0}) (k : ℕ) : Type := A.Level k

instance (A : ContArrowCat.{0}) (k : ℕ) : TopologicalSpace (LevelI A k) := induced (A.coords k) inferInstance

theorem continuous_coordsI (A : ContArrowCat.{0}) (k : ℕ) : Continuous fun F : LevelI A k => A.coords k F :=
  continuous_induced_dom

/-- The unitary category. -/
abbrev UC : ContArrowCat.{0} := uContPermCat.toContArrowCat

/-- The general-linear category. -/
abbrev GC : ContArrowCat.{0} := glNatContPermCat.toContArrowCat

/-- A chosen polar deformation of `GL_n`. -/
def pd (n : ℕ) : PolarDeformation n := (polarDeformation_exists n).some

/-- The polar retraction on an arrow of `GL^top(ℂ)`. -/
def polarArr (m : GLMor) : UMor := ⟨m.1, (pd m.1).retraction m.2⟩

/-- The polar homotopy on an arrow of `GL^top(ℂ)`. -/
def homArr (t : I) (m : GLMor) : GLMor := ⟨m.1, (pd m.1).homotopy (t, m.2)⟩

theorem continuous_polarArr : Continuous polarArr :=
  continuous_sigma fun i => continuous_sigmaMk.comp (pd i).retraction.continuous

theorem continuous_homArr : Continuous fun p : GLMor × I => homArr p.2 p.1 := by
  have hc : Continuous fun q : (Σ i, (MatrixUnits i × I)) => (⟨q.1, (pd q.1).homotopy (q.2.2, q.2.1)⟩ : GLMor) :=
    continuous_sigma fun i => (continuous_sigmaMk (σ := fun i => MatrixUnits i)).comp
      ((pd i).homotopy.continuous.comp continuous_swap)
  exact hc.comp (Homeomorph.sigmaProdDistrib (X := fun i => MatrixUnits i) (Y := I)).continuous

/-- The arrow `F_j → F_{j+1}` of a string. -/
abbrev sArr {A : ContArrowCat.{0}} {k : ℕ} (F : A.Level k) (j : Fin k) : F.obj j.castSucc ⟶ F.obj j.succ :=
  F.map' j (j + 1)

/-- The vertices of a general-linear string, as unitary objects. -/
def rObj {k : ℕ} (F : GC.Level k) : Fin (k + 1) → UC.Obj := fun j => F.obj j

/-- The polar retraction of a general-linear string. -/
def rStr {k : ℕ} (F : GC.Level k) : UC.Level k :=
  ComposableArrows.mkOfObjOfMapSucc (rObj F) fun j =>
    (⟨polarArr ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).val, ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
      ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩ :
      ArrowCat.Hom UC.toArrowCat (rObj F j.castSucc) (rObj F j.succ))

/-- The polar homotopy of a general-linear string at time `t`. -/
def hStr {k : ℕ} (t : I) (F : GC.Level k) : GC.Level k :=
  ComposableArrows.mkOfObjOfMapSucc (fun j => F.obj j) fun j =>
    (⟨homArr t ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).val, ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
      ((sArr F j : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩ : ArrowCat.Hom GC.toArrowCat _ _)

theorem coords_rStr {k : ℕ} (F : GC.Level k) :
    UC.coords k (rStr F) = ((GC.coords k F).1, fun j => polarArr ((GC.coords k F).2 j)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change (((rStr F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [rStr, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ j j.2]
  rfl

theorem coords_hStr {k : ℕ} (t : I) (F : GC.Level k) :
    GC.coords k (hStr t F) = ((GC.coords k F).1, fun j => homArr t ((GC.coords k F).2 j)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change (((hStr t F).map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [hStr, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ j j.2]
  rfl

/-- The level map of the unitary inclusion. -/
abbrev inclLevel (k : ℕ) : UC.Level k → GC.Level k := (GammaSpaceRigidSections.arrowOf inclFunctor).levelMap k

theorem coords_inclLevel {k : ℕ} (F : UC.Level k) :
    GC.coords k (inclLevel k F) = ((UC.coords k F).1, fun j => inclFunctor.morMap ((UC.coords k F).2 j)) := rfl

/-- The inclusion on induced levels. -/
def gI (k : ℕ) : C(LevelI UC k, LevelI GC k) :=
  ⟨inclLevel k, continuous_induced_rng.2 <|
    ((continuous_fst.comp (continuous_coordsI UC k)).prodMk (continuous_pi fun j =>
      inclFunctor.continuous_morMap.comp ((continuous_apply j).comp
        (continuous_snd.comp (continuous_coordsI UC k))))).congr fun F => (coords_inclLevel F).symm⟩

/-- The polar retraction on induced levels. -/
def rI (k : ℕ) : C(LevelI GC k, LevelI UC k) :=
  ⟨rStr, continuous_induced_rng.2 <|
    ((continuous_fst.comp (continuous_coordsI GC k)).prodMk (continuous_pi fun j =>
      continuous_polarArr.comp ((continuous_apply j).comp
        (continuous_snd.comp (continuous_coordsI GC k))))).congr fun F => (coords_rStr F).symm⟩

theorem rI_gI (k : ℕ) (F : LevelI UC k) : rI k (gI k F) = F := by
  apply UC.coords_injective k
  refine (coords_rStr (inclLevel k F)).trans (Prod.ext rfl (funext fun j => ?_))
  change (⟨((UC.coords k F).2 j).1, (pd _).retraction (Unitary.toUnits ((UC.coords k F).2 j).2)⟩ : UMor) = _
  exact congrArg (Sigma.mk _) ((pd _).retracts _)

/-- **`id ≃ gI ∘ rI` by the polar homotopy on arrows.** -/
def levelHomotopy (k : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (LevelI GC k)) ((gI k).comp (rI k)) where
  toFun p := hStr p.1 p.2
  continuous_toFun := continuous_induced_rng.2 <|
    ((continuous_fst.comp ((continuous_coordsI GC k).comp continuous_snd)).prodMk (continuous_pi fun j =>
      continuous_homArr.comp
        (((continuous_apply j).comp (continuous_snd.comp ((continuous_coordsI GC k).comp continuous_snd))).prodMk
          continuous_fst))).congr fun p => (coords_hStr p.1 p.2).symm
  map_zero_left F := by
    apply GC.coords_injective k
    refine (coords_hStr _ _).trans (Prod.ext rfl (funext fun j => ?_))
    exact congrArg (Sigma.mk _) ((pd _).at_zero _)
  map_one_left F := by
    apply GC.coords_injective k
    refine (coords_hStr _ _).trans ?_
    refine Eq.trans ?_ (coords_inclLevel (rStr F)).symm
    refine Prod.ext rfl (funext fun j => ?_)
    refine (congrArg (Sigma.mk _) ((pd _).at_one _)).trans ?_
    exact (congrArg (fun x : (Fin (k + 1) → UC.Ob) × (Fin k → UC.Mor) => inclFunctor.morMap (x.2 j))
      (coords_rStr F)).symm

/-- **The inclusion is a homotopy equivalence on induced levels.** -/
def levelHomotopyEquiv (k : ℕ) : ContinuousMap.HomotopyEquiv (LevelI UC k) (LevelI GC k) where
  toFun := gI k
  invFun := rI k
  left_inv := by
    have : (rI k).comp (gI k) = ContinuousMap.id _ := ContinuousMap.ext (rI_gI k)
    rw [this]
  right_inv := ⟨(levelHomotopy k).symm⟩

/-- **Every level map of the unitary inclusion is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_inclLevel (k : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((GammaSpaceRigidSections.arrowOf inclFunctor).nerveMap.app (op ⦋k⦌)).hom := by
  have h := StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (levelHomotopyEquiv k)
  have hk := (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_kC_iff (gI k)).2 h
  exact hk

/-- **`B_sing 𝒰 → B_sing GL^top(ℂ)` is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_singNerveMap_incl :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (GammaSpaceRigidSections.arrowOf inclFunctor).singNerveMap :=
  isWeakEquivalence_singNerveMap_of_levelWeak _ isWeakHomotopyEquivalence_inclLevel

end StableAdams.ConnectiveComplexKTheory.KGeom
