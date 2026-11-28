module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.LevelZero
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
universe u
noncomputable section
namespace StableAdams.SuspensionSpectrumHomEquiv.Enriched
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.FreeSequentialSpectra
def assocHom (A B C : PtSSet.{u}) : smash (smash A B) C ⟶ smash A (smash B C) where
  app _ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.assocHom _ _ _
  naturality _ _ _ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl

variable (K : SSet.{u})

/-! ### Base case: `Σ^∞ A ⊗ K` -/

/-- Components of the map `Σ^∞ A ⊗ K → E` extending `A ∧ K₊ → E_0`. -/
def baseLiftF {A : PtSSet.{u}} {E : Spectrum.{u}}
    (h : smash A (plus.obj K) ⟶ E.E 0) (m : ℕ) :
    smash (leftLevel A m) (plus.obj K) ⟶ E.E m :=
  Nat.rec (motive := fun m ↦ smash (leftLevel A m) (plus.obj K) ⟶ E.E m) h
    (fun m g ↦ assocHom ptCircle (leftLevel A m) (plus.obj K) ≫
      smashMap (𝟙 ptCircle) g ≫ E.σ m) m

lemma assocHom_tensorσ (A : PtSSet.{u}) (m : ℕ) :
    assocHom ptCircle (leftLevel A m) (plus.obj K) ≫
      Spectrum.tensorσ (freeZero A) K m = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl

/-- `Hom(Σ^∞ A ⊗ K, E) ≃ Hom(A ∧ K₊, E_0)`. -/
def baseEquiv (A : PtSSet.{u}) (E : Spectrum.{u}) :
    (Spectrum.tensor (freeZero A) K ⟶ E) ≃ (smash A (plus.obj K) ⟶ E.E 0) where
  toFun g := g.f 0
  invFun h := ⟨baseLiftF K h, fun m =>
    NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_right fun _ _ _ => rfl⟩
  left_inv g := by
    refine Spectrum.hom_ext fun m => ?_
    induction m with
    | zero => rfl
    | succ m ih =>
      change assocHom ptCircle (leftLevel A m) (plus.obj K) ≫
        smashMap (𝟙 ptCircle) (baseLiftF K (g.f 0) m) ≫ E.σ m = g.f (m + 1)
      rw [show baseLiftF K (E := E) (g.f 0) m = g.f m from ih]
      have hc := g.comm m
      refine (congrArg (assocHom ptCircle (leftLevel A m) (plus.obj K) ≫ ·) hc.symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g.f (m + 1)) (assocHom_tensorσ K A m)).trans (Category.id_comp _))
  right_inv _ := rfl


lemma baseEquiv_naturality_left {K' : SSet.{u}} (j : K' ⟶ K)
    (A : PtSSet.{u}) (E : Spectrum.{u})
    (g : Spectrum.tensor (freeZero A) K ⟶ E) :
    baseEquiv K' A E (Spectrum.tensorMapRight _ j ≫ g) =
      smashMap (𝟙 A) (plus.map j) ≫ baseEquiv K A E g := rfl

lemma baseEquiv_naturality_right (A : PtSSet.{u}) {E E' : Spectrum.{u}} (h : E ⟶ E')
    (g : Spectrum.tensor (freeZero A) K ⟶ E) :
    baseEquiv K A E' (g ≫ h) = baseEquiv K A E g ≫ h.f 0 := rfl

open StableAdams.GammaSpaceHomotopyTheory.PtSSet (curryEquiv plusEquiv mapObj mapObjMap toSSet MapFam app_naturality_toFun)

lemma curryEquiv_naturality_right {A B X X' : PtSSet.{u}} (f : smash A B ⟶ X) (h : X ⟶ X') :
    curryEquiv (f ≫ h) = curryEquiv f ≫ mapObjMap h := rfl

lemma plusEquiv_naturality_left {K' : SSet.{u}} {X : PtSSet.{u}} (j : K' ⟶ K)
    (f : plus.obj K ⟶ X) : plusEquiv (plus.map j ≫ f) = j ≫ plusEquiv f := rfl

lemma plusEquiv_naturality_right {X X' : PtSSet.{u}} (f : plus.obj K ⟶ X) (h : X ⟶ X') :
    plusEquiv (f ≫ h) = plusEquiv f ≫ toSSet.map h := rfl

end StableAdams.SuspensionSpectrumHomEquiv.Enriched
