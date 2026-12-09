module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctor
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctorEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
set_option backward.isDefEq.respectTransparency false
variable {O : Type 1} [EnrichedCategory SSet.{0} O] {n : ℕ}

private def suffixRestriction (i r j : Fin (n+1)) (hir : i ≤ r) (hrj : r ≤ j) :
    hom.{0} i j ⟶ hom.{0} r j where
  app _ := ↾fun t => resR t r hir hrj
  naturality _ _ _ := rfl

private abbrev H {n : ℕ} (a b : Binerve.T.{0} n) := EnrichedCategory.Hom (V := SSet.{0}) a b
private abbrev Z (X : ComposableArrows (Lvl O n) n) (k : Fin (n+1)) := (X.obj k).as

def mayCotensorPureSuffix (X : ComposableArrows (Lvl O n) n) (a b : Binerve.T.{0} n)
    (r : Fin (n+1)) (ha : a.as.down ≤ r) (hb : r ≤ b.as.down) :
    H a b ⟶ EnrichedCategory.Hom (V := SSet.{0}) (Z X r) (Z X b.as.down) :=
  (theta.{0} n).map a b ≫ suffixRestriction _ r _ ha hb ≫ (phi X).map ⟨r⟩ b.as

end StableAdams.EvenPicardSpectrum.MayRectification
