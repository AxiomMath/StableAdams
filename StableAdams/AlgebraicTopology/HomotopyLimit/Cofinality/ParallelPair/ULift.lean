module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.CommaContractible
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.BarCofinality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

section Lift
variable {C D : Type} [SmallCategory C] [SmallCategory D] (v : C ⥤ D)

abbrev largeIndex : AsSmall.{1} C ⥤ AsSmall.{1} D :=
  AsSmall.down ⋙ v ⋙ AsSmall.up

private def lowerComma (i : AsSmall.{1} D) :
    StructuredArrow i (largeIndex v) ⥤ AsSmall.{1} (StructuredArrow (ULift.down i) v) where
  obj P := AsSmall.up.obj (StructuredArrow.mk (Y := (ULift.down P.right)) P.hom.down)
  map f := AsSmall.up.map (StructuredArrow.homMk f.right.down (congrArg ULift.down (StructuredArrow.w f)))
  map_id _ := rfl
  map_comp _ _ := rfl

private instance (i) : (lowerComma v i).Faithful where
  map_injective {P Q} f g h := by
    apply StructuredArrow.hom_ext
    exact ULift.ext (congrArg (fun k => (ULift.down k).right) h)

private instance (i) : (lowerComma v i).Full where
  map_surjective {_ _} g := ⟨StructuredArrow.homMk (ULift.up g.down.right)
    (congrArg ULift.up (StructuredArrow.w g.down)), rfl⟩

private instance (i) : (lowerComma v i).EssSurj where
  mem_essImage Y := ⟨StructuredArrow.mk (Y := AsSmall.up.obj (ULift.down Y).right)
    (ULift.up (ULift.down Y).hom : i ⟶ (largeIndex v).obj (AsSmall.up.obj (ULift.down Y).right)), ⟨Iso.refl _⟩⟩

private instance (i) : (lowerComma v i).IsEquivalence where

theorem largeIndexComma_contractible (hv : ∀ d, ThmA.WContr (nerve (StructuredArrow d v))) (i : AsSmall.{1} D) :
    ThmA.WContr (nerve (StructuredArrow i (largeIndex v))) :=
  ThmA.wcontr_of_equivalence (lowerComma v i).asEquivalence
    (MixedVarianceBarComparison.ResBar.wcontr_asSmall _ (hv (ULift.down i)))

end Lift

abbrev largePair := largeIndex parallelPairToIterates

theorem largePairComma_contractible (i : AsSmall.{1} Iterates) :
    ThmA.WContr (nerve (StructuredArrow i largePair)) :=
  largeIndexComma_contractible _ parallelPairComma_contractible i

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
