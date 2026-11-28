module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.Bar
public import StableAdams.AlgebraicTopology.SimplicialSet.SubcomplexCollapse
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.EnrichedDiagram
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Weak contractibility of the range of an injective map

`contr_range`: if `f : A ⟶ B` is injective in every degree and `A` is weakly contractible
(`SignedWordHammockDiagram.ThmA.WContr`), then the range of `f`, a subcomplex of `B`, is weakly
contractible.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.SBar StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse FinPt PtSSet

variable (X : EDiagram.{u})

/-! ### Contractibility of ranges -/

variable {X}

lemma contr_range {A B : SSet.{u}} (f : A ⟶ B) (hf : ∀ r, Function.Injective (f.app r))
    (hA : SignedWordHammockDiagram.ThmA.WContr A) : SignedWordHammockDiagram.ThmA.WContr (SSet.Subcomplex.range f : SSet.{u}) := by
  have hiso : IsIso (SSet.Subcomplex.toRange f) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun r => (isIso_iff_bijective _).2 ⟨fun a b h => ?_,
      fun y => ?_⟩
    · exact hf r (congrArg Subtype.val h)
    · obtain ⟨a, ha⟩ := y.2
      exact ⟨a, Subtype.ext ha⟩
  unfold SignedWordHammockDiagram.ThmA.WContr at hA ⊢
  have e : SignedWordHammockDiagram.ThmA.toPt A = SSet.Subcomplex.toRange f ≫ SignedWordHammockDiagram.ThmA.toPt _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e] at hA
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) hA

end StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar
