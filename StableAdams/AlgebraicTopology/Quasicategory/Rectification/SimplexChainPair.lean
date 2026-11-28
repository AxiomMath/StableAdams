module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification adjunction: pairs and labels

Cast-free simplices of `L_B E (b) = E ×_{N B} N(B/b)`: `pair2 e y hy` for a simplex `e` of `E` and a chain
`y` in `B/b` whose underlying chain is `p(e)`. Restriction and postcomposition act on the two
coordinates.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (p : E ⟶ nerve B)

/-- **A simplex of `L_B E (b)`** from `e` and a chain `y` in `B/b` over `p(e)`. -/
noncomputable def pair2 {n : ℕ} {b : B} (e : E _⦋n⦌) (y : ComposableArrows (Over b) n)
    (hy : y ⋙ Over.forget b = p.app _ e) : (LB p b) _⦋n⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm y)
    ((SSet.yonedaEquiv_symm_comp e p).trans ((congrArg _ hy.symm).trans (SSet.yonedaEquiv_symm_comp y (fgt b)).symm)))

lemma fst_pair2 {n : ℕ} {b : B} (e : E _⦋n⦌) (y : ComposableArrows (Over b) n) (hy) :
    (pullback.fst p (fgt b)).app _ (pair2 p e y hy) = e := by
  unfold pair2
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

lemma snd_pair2 {n : ℕ} {b : B} (e : E _⦋n⦌) (y : ComposableArrows (Over b) n) (hy) :
    (pullback.snd p (fgt b)).app _ (pair2 p e y hy) = y := by
  unfold pair2
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply _ _

lemma pair2_ext {n : ℕ} {b : B} {e e' : E _⦋n⦌} {y y' : ComposableArrows (Over b) n} (he : e = e') (hy' : y = y')
    (hy : y ⋙ Over.forget b = p.app _ e) (hy₂ : y' ⋙ Over.forget b = p.app _ e') :
    pair2 p e y hy = pair2 p e' y' hy₂ := by
  subst he hy'
  rfl

/-- Restriction of a pair. -/
lemma map_pair2 {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {b : B} (e : E _⦋n⦌) (y : ComposableArrows (Over b) n) (hy) :
    (LB p b).map θ.op (pair2 p e y hy) = pair2 p (E.map θ.op e) ((nerve (Over b)).map θ.op y) (by
      rw [NatTrans.naturality_apply p θ.op e, ← hy]; rfl) := by
  apply ext_simplex p
  · rw [NatTrans.naturality_apply, fst_pair2]
    exact (fst_pair2 p _ _ _).symm
  · rw [NatTrans.naturality_apply, snd_pair2]
    exact (snd_pair2 p _ _ _).symm

/-- Postcomposition `B/b → B/b'` on a pair. -/
lemma LBmap_pair2 {n : ℕ} {b b' : B} (g : b ⟶ b') (e : E _⦋n⦌) (y : ComposableArrows (Over b) n) (hy) :
    (LBmap p g).app _ (pair2 p e y hy) = pair2 p e (y ⋙ Over.map g) (by rw [← hy]; rfl) := by
  apply ext_simplex p
  · rw [← NatTrans.comp_app_apply, LBmap_fst, fst_pair2, fst_pair2]
  · rw [← NatTrans.comp_app_apply, LBmap_snd, NatTrans.comp_app_apply, snd_pair2, snd_pair2]
    rfl

lemma homOfLE_last (n : ℕ) : (homOfLE (Fin.le_last (Fin.last n)) : Fin.last n ⟶ Fin.last n) = 𝟙 _ := rfl

/-- Postcomposition on `overChain`. -/
lemma overChain_map {n : ℕ} {b b' : B} (g : b ⟶ b') (x : ComposableArrows B n) (β : x.obj (Fin.last n) ⟶ b) :
    overChain x β ⋙ Over.map g = overChain x (β ≫ g) := by
  rw [eq_overChain (overChain x β ⋙ Over.map g)]
  change overChain x ((x.map (homOfLE (Fin.le_last (Fin.last n))) ≫ β) ≫ g) = overChain x (β ≫ g)
  rw [homOfLE_last, x.map_id, Category.id_comp]

/-- Restriction of `overChain`. -/
lemma overChain_restr {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {b : B} (x : ComposableArrows B n) (β : x.obj (Fin.last n) ⟶ b) :
    (nerve (Over b)).map θ.op (overChain x β) =
      overChain ((nerve B).map θ.op x) (x.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))) ≫ β) := by
  rw [eq_overChain ((nerve (Over b)).map θ.op (overChain x β))]
  rfl

end CommaRect

end StableAdams.SectionedFibrationClassification
