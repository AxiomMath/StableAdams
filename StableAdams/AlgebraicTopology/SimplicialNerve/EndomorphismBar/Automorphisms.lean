module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.ComponentSelection
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.Grouplike
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentCategory
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet HomotopicalAlgebra
open StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.CompSel
open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The union of the components of the actual endomorphism space with an inverse on components. -/
def endAutSub : (Hm Y Y).Subcomplex :=
  compSub (Set.ofPred fun (f : (toPi0 Y : Pi0 O) ⟶ toPi0 Y) => IsIso f)

theorem endAutSub_vertex (f : (Hm Y Y) _⦋0⦌) :
    f ∈ (endAutSub Y).obj (op ⦋0⦌) ↔ IsIso (mk0 f) := by
  change IsIso (mk0 (v0 f)) ↔ IsIso (mk0 f)
  rw [v0_zero]

/-- A simplicial family whose vertices are component isomorphisms factors through the unit union. -/
def endAutFactor {K : SSet.{u}} (g : K ⟶ Hm Y Y)
    (h : ∀ k : K _⦋0⦌, IsIso (mk0 (g.app (op ⦋0⦌) k))) : K ⟶ (endAutSub Y : SSet.{u}) :=
  Subcomplex.lift g (by
    rintro U _ ⟨s, rfl⟩
    change IsIso (mk0 (v0 (g.app U s)))
    rw [v0_map]
    exact h (v0 s))

@[reassoc]
theorem endAutFactor_ι {K : SSet.{u}} (g : K ⟶ Hm Y Y)
    (h : ∀ k : K _⦋0⦌, IsIso (mk0 (g.app (op ⦋0⦌) k))) :
    endAutFactor Y g h ≫ (endAutSub Y).ι = g := rfl

instance endAutSub_kan [KanComplex (Hm Y Y)] : KanComplex (endAutSub Y : SSet.{u}) := by
  let : Fibration (endAutSub Y).ι := compSub_fibration
  exact isFibrant_of_fibration (endAutSub Y).ι

private abbrev A := (endAutSub Y : SSet.{u})

private def endAutId : 𝟙_ SSet.{u} ⟶ A Y :=
  endAutFactor Y (eId SSet.{u} Y) fun _ => by
    change IsIso (mk0 (lid 0 Y))
    rw [mk0_id]
    infer_instance

private def endAutComp : A Y ⊗ A Y ⟶ A Y :=
  endAutFactor Y (((endAutSub Y).ι ⊗ₘ (endAutSub Y).ι) ≫ eComp SSet.{u} Y Y Y) fun z => by
    rcases z with ⟨f, g⟩
    change IsIso (mk0 (lcomp 0 f.1 g.1))
    rw [← mk0_comp]
    have := (endAutSub_vertex Y f.1).1 f.2
    have := (endAutSub_vertex Y g.1).1 g.2
    infer_instance

/-- The one-object simplicial category of component-invertible endomorphisms. -/
def EndAutObj (_ : O) := PUnit.{u + 1}

instance : EnrichedCategory SSet.{u} (EndAutObj Y) where
  Hom _ _ := A Y
  id _ := endAutId Y
  comp _ _ _ := endAutComp Y
  id_comp _ _ := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (congrArg (fun F => F.app U z.1) (e_id_comp SSet.{u} Y Y)))
  comp_id _ _ := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (congrArg (fun F => F.app U z.1) (e_comp_id SSet.{u} Y Y)))
  assoc _ _ _ _ := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (congrArg (fun F => F.app U (z.1.1, (z.2.1.1, z.2.2.1)))
      (e_assoc SSet.{u} Y Y Y Y)))

abbrev endAutObj : EndAutObj Y := PUnit.unit

/-- The inclusion remembers the original enriched unit and composition. -/
def endAutIncl : EnrichedFunctor SSet.{u} (EndAutObj Y) O where
  obj _ := Y
  map _ _ := (endAutSub Y).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The original unit components form a grouplike monoid. -/
theorem endAut_grouplike : EndHomGrouplike (endAutObj Y) := by
  intro f
  let a : toPi0 Y ⟶ toPi0 Y := mk0 f.1
  let : IsIso a := (endAutSub_vertex Y f.1).1 f.2
  obtain ⟨g, hg⟩ := mk0_surjective (inv a)
  have hi : IsIso (mk0 g) := by rw [hg]; infer_instance
  let t : (A Y) _⦋0⦌ := ⟨g, (endAutSub_vertex Y g).2 hi⟩
  refine ⟨t, ?_, ?_⟩
  · apply compSub_π₀_injective
    change mk0 (lcomp 0 f.1 g) = mk0 (lid 0 Y)
    rw [← mk0_comp, hg, mk0_id, IsIso.hom_inv_id]
  · apply compSub_π₀_injective
    change mk0 (lcomp 0 g f.1) = mk0 (lid 0 Y)
    rw [← mk0_comp, hg, mk0_id, IsIso.inv_hom_id]

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
