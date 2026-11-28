module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredSuffixHom
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private Z H from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
variable {O : Type 1} [EnrichedCategory SSet.{0} O] {n : ℕ}

theorem mayCotensorPureSuffix_last (X : ComposableArrows (Lvl O n) n) (a b : Binerve.T.{0} n) (hab : a.as ≤ b.as) :
    mayCotensorPureSuffix X a b b.as.down hab le_rfl =
      toUnit (EnrichedCategory.Hom (V := SSet.{0}) a b) ≫ eId SSet.{0} (Z X b.as.down) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨p⟩⟩ := U
  let t := resR (((theta.{0} n).map a b).app (op ⦋p⦌) w) b.as.down hab le_rfl
  change (chain X t).map (homOfLE le_rfl) = lid p (Z X b.as.down)
  exact (chain X t).map_id b.as.down

theorem mayCotensorMixedSuffixHom_last (X : ComposableArrows (Lvl O n) n) {A : O}
    (a b : Binerve.T.{0} n) (hab : a.as ≤ b.as)
    (f : EnrichedCategory.Hom (V := SSet.{0}) a b ⟶ EnrichedCategory.Hom (V := SSet.{0}) A (Z X b.as.down)) :
    mayCotensorMixedSuffixHom X (A := A) a b b.as.down hab le_rfl f = f := by
  unfold mayCotensorMixedSuffixHom
  rw [mayCotensorPureSuffix_last]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨p⟩⟩ := U
  let v : (⟨A⟩ : Lvl O p) ⟶ ⟨Z X b.as.down⟩ := f.app _ w
  exact Category.comp_id v

end StableAdams.EvenPicardSpectrum.MayRectification
