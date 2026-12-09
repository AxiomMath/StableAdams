module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Special
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component map of the unit `A → G_A^s`

Since
`G_A^s` is special for every special `A` (`GAs_isSpecial`), the unit `unitG A : A → G_A^s` is a
map of special Γ-spaces (`unitGSpec`), and on components it is a monoid homomorphism
`π₀ A(𝟏) →* π₀ G_A^s(𝟏)` (`unitPi0Hom`) between the Γ-monoid structures of
`SegalSpectrification.CoherentGamma`. For special grouplike `A` (`GammaSpace.{0}`) it is bijective
(`unitPi0Hom_bijective_of_grouplike`, from `unitG_weak`).

Not claimed here: that `unitPi0Hom` is the universal homomorphism to an abelian group for
non-grouplike `A` (the group completion).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

/-- `A` as a special Γ-space. -/
def srcSp (A : GammaSpace.{u}) (hA : A.IsSpecial) : SpecialGamma.{u} := ⟨A, hA⟩

/-- `G_A^s` as a special Γ-space. -/
def gasSp (A : GammaSpace.{u}) (hA : A.IsSpecial) : SpecialGamma.{u} :=
  ⟨GAs A, GAs_isSpecial A hA⟩

/-- The unit `A → G_A^s` as a map of special Γ-spaces. -/
def unitGSpec (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    srcSp A hA ⟶ gasSp A hA :=
  ObjectProperty.homMk (unitG A)

/-- **The unit on components is a monoid homomorphism** `π₀ A(𝟏) →* π₀ G_A^s(𝟏)`. -/
def unitPi0Hom (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    (lev (srcSp A hA) 1).π₀ →* (lev (gasSp A hA) 1).π₀ where
  toFun := SSet.mapπ₀ (fLev (unitGSpec A hA) 1)
  map_one' := mapπ₀_fLev_one (unitGSpec A hA)
  map_mul' := mapπ₀_fLev_mul (unitGSpec A hA)

lemma unitPi0Hom_apply (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (a : (lev (srcSp A hA) 1).π₀) :
    unitPi0Hom A hA a =
      SSet.mapπ₀ (PtSSet.toSSet.map ((unitG A).hom.app (FinPt.of 1))) a := rfl

end StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
