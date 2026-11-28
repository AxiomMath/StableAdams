module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.ExtraDegeneracyContraction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Local extra degeneracies, and descent for the Čech nerve of a map with local sections
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial Set

namespace StableAdams.EtaleHomotopyType

namespace LocalExtra

open StableAdams.SimplicialSpaceRealization AugRealization ExtraContraction

/-- The restriction of an augmented simplicial space over a subset of its base. -/
def restrAugmented (X : SimplicialObject.Augmented TopCat.{u}) (U : Set X.right) :
    SimplicialObject.Augmented TopCat.{u} where
  left := restr X.hom U
  right := TopCat.of U
  hom := restrAug X.hom U

/-- **Local extra degeneracies give a weak equivalence.** -/
theorem isWeak_augQ_of_localExtra (X : SimplicialObject.Augmented TopCat.{u}) (𝒰 : Set (Set X.right))
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hint : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰) (hcov : ⋃₀ 𝒰 = univ)
    (hed : ∀ U ∈ 𝒰, Nonempty (SimplicialObject.Augmented.ExtraDegeneracy (restrAugmented X U))) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ (εc X)) :=
  isWeak_augQ_of_openCover 𝒰 hopen hint hcov fun U hU =>
    (hed U hU).elim fun ed => isWeak_augQ_of_extraDegeneracy ed

/-! ### The Čech nerve of a map with local sections -/

end LocalExtra

end StableAdams.EtaleHomotopyType
