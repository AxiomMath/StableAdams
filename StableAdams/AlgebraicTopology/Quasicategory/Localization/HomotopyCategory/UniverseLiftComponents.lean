module

public import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HammockEnrichment
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the universe lift and of the singular-realization replacement

For a simplicial category `C` (generic):

* `ulUp`, `ulDown`, **`ulPi0 : π₀ C ⥤ π₀ (ULiftEnr C)`** (`[f] ↦ [ULift.up f]`), `ulPi0_faithful`,
  `ulPi0_full`: the component functor of the universe lift (UniverseGeneralHammockComparison
  `ULiftEnr`) is fully faithful;
* **`unitPi0_bij`**: the SimplicialIndexBarEvaluation unit `C ⟶ Q C` (hom components `η`,
  Kan–Quillen weak equivalences, `η_weak`) is bijective on the components of every hom.
-/

open CategoryTheory Simplicial Opposite

universe v u t

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SimpComp StableAdams.GammaSpaceHomotopyTheory

section UL

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

lemma ulUp_edge {a b : C} {x y : (SimplicialCategory.sHom a b) _⦋0⦌} (e : (SimplicialCategory.sHom a b).Edge x y) :
    SSet.π₀.mk (X := EnrichedCategory.Hom (V := SSet.{max u v}) (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from a)
      (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from b)) (ULift.up x) = SSet.π₀.mk (ULift.up y) :=
  SSet.π₀.sound (SSet.Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))

/-- The lifted class of a vertex. -/
def ulUp {a b : C} : SSet.π₀ (SimplicialCategory.sHom a b) →
    SSet.π₀ (EnrichedCategory.Hom (V := SSet.{max u v}) (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from a)
      (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from b)) :=
  SSet.π₀.lift (fun x => SSet.π₀.mk (ULift.up x)) fun _ _ e => ulUp_edge e

/-- The lowered class of a vertex. -/
def ulDown {a b : C} : SSet.π₀ (EnrichedCategory.Hom (V := SSet.{max u v}) (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from a)
      (show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from b)) → SSet.π₀ (SimplicialCategory.sHom a b) :=
  SSet.π₀.lift (fun x => SSet.π₀.mk x.down) fun _ _ e =>
    SSet.π₀.sound (SSet.Edge.mk (X := SimplicialCategory.sHom a b) e.edge.down (congrArg ULift.down e.src_eq)
      (congrArg ULift.down e.tgt_eq))

lemma ulDown_ulUp {a b : C} (f : SSet.π₀ (SimplicialCategory.sHom a b)) : ulDown (ulUp f) = f := by
  induction f using SSet.π₀.rec with
  | mk x => rfl

lemma ulUp_surj {a b : C} : Function.Surjective (ulUp (a := a) (b := b)) := by
  intro g
  induction g using SSet.π₀.rec with
  | mk x => exact ⟨SSet.π₀.mk x.down, rfl⟩

variable (C) in
/-- **The components of the universe lift.** -/
def ulPi0 : Pi0Cat C ⥤ Pi0Cat (UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C) where
  obj a := show UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C from (show C from a)
  map {a b} f := ulUp (a := show C from a) (b := show C from b) f
  map_id _ := rfl
  map_comp {a b c} f g := by
    induction f using SSet.π₀.rec with
    | mk f =>
      induction g using SSet.π₀.rec with
      | mk g => rfl

lemma ulPi0_faithful : (ulPi0 C).Faithful := by
  refine ⟨fun {a b} f g e => ?_⟩
  let f' : SSet.π₀ (SimplicialCategory.sHom (show C from a) (show C from b)) := f
  let g' : SSet.π₀ (SimplicialCategory.sHom (show C from a) (show C from b)) := g
  have h : ulDown (ulUp f') = ulDown (ulUp g') := congrArg ulDown e
  exact (ulDown_ulUp f').symm.trans (h.trans (ulDown_ulUp g'))

lemma ulPi0_full : (ulPi0 C).Full := ⟨fun {a b} g => ulUp_surj (a := show C from a) (b := show C from b) g⟩

end UL

section Unit

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- **The unit `C ⟶ Q C` is bijective on components of homs.** -/
theorem unitPi0_bij (a b : C) : Function.Bijective (SSet.mapπ₀ ((SimplicialIndexBarEvaluation.SCatQ.unit C).map a b)) :=
  (SimplicialIndexBarEvaluation.SCatQ.unit_weak a b).bijective_mapπ₀

end Unit

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
