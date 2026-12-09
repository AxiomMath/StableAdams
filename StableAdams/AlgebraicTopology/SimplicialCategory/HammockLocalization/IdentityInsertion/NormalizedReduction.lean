module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PositiveDiagram
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Proper
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PositiveInclusion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The one-positive-letter word and the diagram `E`

For an ordinary relative category (`C : Type u` with `Category.{u} C`, `W` multiplicative):

* `plus`, the word `+`; every all-positive word maps to it (`toPlus`), uniquely
  (`hom_plus_ext`), and `cW w : A w ⟶ +`;
* `isIso_Ed_incA`: the diagram `E` sends every positive-position inclusion `incA w` to an
  isomorphism.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

/-! ### The one-positive-letter word -/

/-- The word `+`. -/
abbrev plus : SWord := pp 1

/-- The map of an all-positive word to `+`. -/
def toPlus (u : SWordCat) (hu : ∀ k, u.s k = true) : u ⟶ (plus : SWordCat) where
  f _ := ⟨0, by change 0 < 1; omega⟩
  mono _ _ _ := le_rfl
  sign k := (hu k).symm

lemma hom_plus_ext {u : SWordCat} (f g : u ⟶ (plus : SWordCat)) : f = g := by
  apply SWord.Hom.ext; funext k; exact Subsingleton.elim (α := Fin 1) _ _

/-- `A w ⟶ +`. -/
def cW (w : SWordCat) : (Aw w : SWordCat) ⟶ (plus : SWordCat) := toPlus (Aw w) fun _ => rfl

lemma npos_Aw (w : SWord) : npos (Aw w) = npos w := by
  change (Finset.univ.filter fun _ : Fin (npos w) => true = true).card = npos w
  simp

lemma bijective_of_card {u w : SWordCat} (f : u ⟶ w) (hf : Function.Injective f.f)
    (h : u.n = w.n) : Function.Bijective f.f :=
  (Fintype.bijective_iff_injective_and_card f.f).2 ⟨hf, by simp [h]⟩

variable {C : Type u} [Category.{u} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)

/-! ### The colimit of `E` -/

lemma npos_plus : npos plus = 1 := by
  show (Finset.univ.filter fun _ : Fin 1 => true = true).card = 1
  simp

instance isIso_Ed_incA (w : SWordCat) : IsIso ((Ed W x y).map (incA w)) := by
  have h0 := isIso_of_bijective (Am (incA w))
    (bijective_of_card _ (Am_injective _ (incA_injective w)) (npos_Aw w))
  have h1 : IsIso (Bf.map (Am (incA w))) := Functor.map_isIso _ _
  exact Functor.map_isIso (A W x y) (Bf.map (Am (incA w)))

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
