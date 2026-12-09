module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.Automorphisms
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.SuspensionAdjoint
import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.ClassifyingMapAdjoint
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.GroupoidalKan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.SectionedFibrationClassification.DiscreteHc StableAdams.SectionedFibrationClassification.Core

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The actual enriched unit category has a Kan coherent nerve when the
original mapping object is Kan. -/
instance endAutHcNerve_kan [KanComplex (Hm Y Y)] :
    KanComplex (hcNerve.{u, u} (EndAutObj Y)) := by
  refine CohEq.groupoidal_hcNerve_kan (fun a b => ?_) (fun a b f => ?_)
  · exact endAutSub_kan Y
  · exact endAut_grouplike Y f

variable [KanComplex (Hm Y Y)] [(hcNerve.{u, u} O).Quasicategory]

/-- The coherent nerve of the unit enrichment maps to the actual ambient core. -/
def endAutCoreMap : hcNerve.{u, u} (EndAutObj Y) ⟶ (core (hcNerve.{u, u} O) : SSet.{u}) :=
  kanToCore (hcMap (endAutIncl Y))

@[reassoc]
theorem endAutCoreMap_ι :
    endAutCoreMap Y ≫ (core (hcNerve.{u, u} O)).ι = hcMap (endAutIncl Y) := rfl

/-- The literal unit end bar in the ambient coherent core. -/
def endAutBarToCore : endBar (endAutObj Y) ⟶ (core (hcNerve.{u, u} O) : SSet.{u}) :=
  endBarMap (endAutObj Y) ≫ endAutCoreMap Y

@[reassoc]
theorem endAutBarToCore_ι :
    endAutBarToCore Y ≫ (core (hcNerve.{u, u} O)).ι =
      endBarFunctor (endAutObj Y) (endAutIncl Y) ≫ endBarMap Y := by
  rw [endAutBarToCore, Category.assoc, endAutCoreMap_ι, endBarMap_natural]
  rfl

/-- The vertex of the ambient coherent core given by the original object. -/
def endAutCoreVertex : ((core (hcNerve.{u, u} O) : SSet.{u})) _⦋0⦌ :=
  ⟨constSimplex Y 0, vertex_mem_core (X := hcNerve.{u, u} O)
    (show (hcNerve.{u, u} O) _⦋0⦌ from constSimplex Y 0)⟩

theorem endAutBarToCore_vertex :
    (endAutBarToCore Y).app (op ⦋0⦌) (endBarVertex (endAutObj Y)) = endAutCoreVertex Y := by
  apply Subtype.ext
  change (hcMap (endAutIncl Y)).app (op ⦋0⦌)
    ((endBarMap (endAutObj Y)).app (op ⦋0⦌) (endBarVertex (endAutObj Y))) = constSimplex Y 0
  rw [endBarMap_vertex (endAutObj Y)]
  change (constSimplex (endAutObj Y) 0).comp SSet.{u} (endAutIncl Y) = constSimplex Y 0
  refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) fun _ _ => ?_
  change (toUnit _ ≫ eId SSet.{u} (endAutObj Y)) ≫
    (endAutIncl Y).map (endAutObj Y) (endAutObj Y) = toUnit _ ≫ eId SSet.{u} Y
  rw [Category.assoc, (endAutIncl Y).map_id]
  rfl

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
