module

import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
public import Mathlib.Data.Nat.Notation
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
set_option backward.isDefEq.respectTransparency false
open private suffixRestriction H Z from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
variable {O : Type 1} [EnrichedCategory SSet.{0} O] {m n : ℕ}

private theorem map_heq {A B : Type*} [EnrichedCategory SSet.{0} A] [EnrichedCategory SSet.{0} B]
    {F G : EnrichedFunctor SSet.{0} A B} (e : F = G) (a b : A) : HEq (F.map a b) (G.map a b) := by
  subst G
  rfl

private abbrev thick (α : ⦋m⦌ ⟶ ⦋n⦌) :=
  SimplicialThickening.functor (α.toOrderHom.uliftMap : ULift.{0} (Fin (m+1)) →o ULift.{0} (Fin (n+1)))

private theorem phi_reindex (α : ⦋m⦌ ⟶ ⦋n⦌) (X : ComposableArrows (Lvl O n) n) (r j : Fin (m+1)) :
    (phi (pullChain α X)).map ⟨r⟩ ⟨j⟩ =
      opMap α r j ≫ (phi X).map ⟨α.toOrderHom r⟩ ⟨α.toOrderHom j⟩ :=
  eq_of_heq (map_heq (phi_natural α X) ⟨r⟩ ⟨j⟩)

end StableAdams.EvenPicardSpectrum.MayRectification
