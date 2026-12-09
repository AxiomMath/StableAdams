module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The first level of `∇(B)` is Segal's bar construction `q ↦ B(𝐪)`

For every Γ-space `B`,

`∇(B)₁ ≅ diag (q ↦ B(C_q)) = diag (q ↦ B(𝐪))`

(`nablaOneIsoSegalBar`), where `C_q = 𝐪` is the simplicial circle: this is Segal's classifying
space of the homotopy monoid `B(𝟏) = ∇(B)₀`, whose `q`-th outer stage `B(𝐪)` is weakly equivalent to
`B(𝟏)^q` by the Segal map when `B` is special.
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open GammaSpace

/-- `𝟏 ∧ X ≅ X`. -/
def oneSmash (X : FinPt) : FinPt.smashObj (FinPt.of 1) X ≅ X where
  hom := ⟨fun k => if hk : k = 0 then 0 else (finProdFinEquiv.symm (k.pred hk)).2.succ, by simp⟩
  inv := FinPt.smashLeft (FinPt.of 1) 1 X
  hom_inv_id := FinPt.smash_hom_ext fun i j => by
    change FinPt.smashPair 1 (if hk : FinPt.smashPair i j = 0 then 0 else
      (finProdFinEquiv.symm ((FinPt.smashPair i j).pred hk)).2.succ) = FinPt.smashPair i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · simp
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
    · simp
    have ha : a = 0 := Subsingleton.elim (h := inferInstanceAs (Subsingleton (Fin 1))) _ _
    subst ha
    rw [FinPt.smashPair_succ_succ]
    simp [Fin.succ_ne_zero]
    rfl
  inv_hom_id := FinPt.hom_ext fun s => by
    change (if hk : FinPt.smashPair (1 : Fin 2) s = 0 then 0 else
      (finProdFinEquiv.symm ((FinPt.smashPair (1 : Fin 2) s).pred hk)).2.succ) = s
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨b, rfl⟩
    · simp
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, FinPt.smashPair_succ_succ]
    simp [Fin.succ_ne_zero]

lemma oneSmash_hom_smashPair {X : FinPt} (j : X.Elt) :
    (oneSmash X).hom.toFun (FinPt.smashPair (1 : Fin 2) j) = j := by
  have := congrArg (fun f => FinPt.Hom.toFun f j) (oneSmash X).inv_hom_id
  exact this

lemma oneSmash_naturality {X Y : FinPt} (f : X ⟶ Y) :
    FinPt.smashHom (𝟙 (FinPt.of 1)) f ≫ (oneSmash Y).hom = (oneSmash X).hom ≫ f :=
  FinPt.smash_hom_ext fun i j => by
    change (oneSmash Y).hom.toFun ((FinPt.smashHom (𝟙 (FinPt.of 1)) f).toFun
      (FinPt.smashPair i j)) = f.toFun ((oneSmash X).hom.toFun (FinPt.smashPair i j))
    rw [FinPt.smashHom_smashPair]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · change (oneSmash Y).hom.toFun (FinPt.smashPair 0 (f.toFun j)) =
        f.toFun ((oneSmash X).hom.toFun (FinPt.smashPair 0 j))
      simp only [FinPt.smashPair_zero_left]
      rw [(oneSmash Y).hom.map_zero, (oneSmash X).hom.map_zero, f.map_zero]
    have ha : a = 0 := Subsingleton.elim (h := inferInstanceAs (Subsingleton (Fin 1))) _ _
    subst ha
    change (oneSmash Y).hom.toFun (FinPt.smashPair 1 (f.toFun j)) =
      f.toFun ((oneSmash X).hom.toFun (FinPt.smashPair 1 j))
    rw [oneSmash_hom_smashPair, oneSmash_hom_smashPair]

/-- `𝟏 ∧ C_• ≅ C_•` as simplicial finite pointed sets. -/
def circleSmashOneIso : circleSmash (FinPt.of 1) ≅ circle :=
  NatIso.ofComponents (fun K => oneSmash (circle.obj K)) fun _ => oneSmash_naturality _

/-- Segal's bar construction of the homotopy monoid `B(𝟏)`: `diag (q ↦ B(C_q)) = diag (q ↦ B(𝐪))`. -/
def segalBar (B : GammaSpace.{u}) : PtSSet.{u} := diagonal (circle ⋙ B.obj)

/-- **`∇(B)₁` is Segal's bar construction.** -/
def nablaOneIsoSegalBar (B : GammaSpace.{u}) : B.nablaLevel 1 ≅ segalBar B :=
  B.nablaOneIsoBar ≪≫
    { hom := diagonalMap (Functor.whiskerRight circleSmashOneIso.hom B.obj)
      inv := diagonalMap (Functor.whiskerRight circleSmashOneIso.inv B.obj)
      hom_inv_id := by
        refine NatTrans.ext (funext fun K => ?_)
        change (B.obj.map (circleSmashOneIso.hom.app K)).app K ≫
          (B.obj.map (circleSmashOneIso.inv.app K)).app K = 𝟙 _
        rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id]
        rfl
      inv_hom_id := by
        refine NatTrans.ext (funext fun K => ?_)
        change (B.obj.map (circleSmashOneIso.inv.app K)).app K ≫
          (B.obj.map (circleSmashOneIso.hom.app K)).app K = 𝟙 _
        rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id]
        rfl }

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
