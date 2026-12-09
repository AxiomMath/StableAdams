module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Restriction
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of homotopy limits along a thin adjunction is a weak equivalence

`HoLim.holimRestrict_isWeakEquivalence_unconditional`: for functors `G : J' ⥤ J` and `R : J ⥤ J'`
between thin categories with natural maps `𝟭 ⟶ G ⋙ R` and `R ⋙ G ⟶ 𝟭`, restriction of homotopy
limits along `G` is a weak equivalence, for every diagram `F : J ⥤ SSet`. The proof uses
`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences`.
-/

universe u

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

universe w v₁ u₁

/-- Restriction of homotopy limits along a left adjoint between thin categories is a weak
equivalence. -/
theorem holimRestrict_isWeakEquivalence_unconditional {J J' : Type u₁} [Category.{v₁} J]
    [Category.{v₁} J'] [Quiver.IsThin J] [Quiver.IsThin J'] (G : J' ⥤ J) (R : J ⥤ J')
    (η : 𝟭 J' ⟶ G ⋙ R) (ε : R ⋙ G ⟶ 𝟭 J) (F : J ⥤ SSet.{w}) :
    SSetW.IsWeakEquivalence (holimRestrict G F) :=
  holimRestrict_isWeakEquivalence G R η ε F
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences

end HoLim

variable {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

end StableAdams.EtaleHomotopyType
