module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLegNaturality
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.SimplicialZigzag
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.HomotopyInvariance
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.HomotopyInverse
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional homotopy invariance and cofinality from the Kan–Quillen structure

`StableAdams.GammaSpaceHomotopyTheory.KanQuillen` proves the three Kan–Quillen inputs used as explicit
hypotheses (`KQInputs`) in the conditional statements.
This file instantiates them (`kqInputs`) and states the resulting unconditional corollaries.
-/

noncomputable section

universe w v₁ u₁ u t

open CategoryTheory Limits AlgebraicGeometry SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

/-- **The Kan–Quillen inputs, proved** (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts`,
`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences`). -/
theorem kqInputs : KQInputs.{t} where
  trivialFibration_of_fibration := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration
  rlp_I_le_weakEquivalences := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences

/-- **Homotopy invariance of `holim`** (BK XI.5.6), unconditionally. -/
theorem holim_isWeakEquivalence' {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{w}}
    (f : F ⟶ G) [∀ a, KanComplex (F.obj a)] [∀ a, KanComplex (G.obj a)]
    (hf : ∀ a, SSetW.IsWeakEquivalence (f.app a)) :
    SSetW.IsWeakEquivalence ((holim J).map f) :=
  holim_isWeakEquivalence kqInputs.{w}
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences.{max u₁ v₁ w} f hf

/-- **Weak cofinality along a left adjoint**, unconditionally. -/
theorem holimRestrict_isWeakEquivalence' {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J']
    [Quiver.IsThin J] [Quiver.IsThin J'] (G : J' ⥤ J) (R : J ⥤ J') (η : 𝟭 J' ⟶ G ⋙ R)
    (ε : R ⋙ G ⟶ 𝟭 J) (F : J ⥤ SSet.{w}) :
    SSetW.IsWeakEquivalence (holimRestrict G F) :=
  holimRestrict_isWeakEquivalence G R η ε F
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences.{max u₁ v₁ w}

/-- A simplicial homotopy equivalence is a weak equivalence, unconditionally. -/
theorem isWeakEquivalence_of_homotopic' {X Y : SSet.{t}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : Homotopic (f ≫ g) (𝟙 X)) (h₂ : Homotopic (g ≫ f) (𝟙 Y)) :
    SSetW.IsWeakEquivalence f :=
  isWeakEquivalence_of_homotopic StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences.{t}
    f g h₁ h₂

end HoLim

/-- **The simplicial Čech leg is a weak equivalence**, unconditionally, for every `C`. -/
theorem SimplicialZigzag.cechToMid_isWeakEquivalence' (Ω : Type u) [Field Ω]
    (X : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian (X.obj n)]
    (C : SSet.{u} ⥤ SSet.{u}) :
    SSetW.IsWeakEquivalence (SimplicialZigzag.cechToMid Ω C X) :=
  SimplicialZigzag.cechToMid_isWeakEquivalence Ω X C
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences.{u + 1}

end StableAdams.EtaleHomotopyType
