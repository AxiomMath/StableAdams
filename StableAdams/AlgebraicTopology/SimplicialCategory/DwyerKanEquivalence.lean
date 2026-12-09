module

public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentCategory
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero

@[expose] public section

/-!
# Dwyer–Kan equivalences of simplicial categories

For an `SSet`-enriched functor `F : O ⥤ P` (`EnrichedFunctor SSet.{w} O P`):

* `pi0Map F : π₀ O ⥤ π₀ P` is the induced functor of component categories
  (`StandardLocalizationComparison.Pi0.Pi0`, arrows the components of the hom simplicial sets);
* `IsDKEquivalence F`: `F` is weak on every mapping simplicial set, and `π₀ F` is full, faithful
  and essentially surjective;
* `isDKEquivalence_of_weak`: a functor weak on every mapping simplicial set whose object map is
  surjective is a Dwyer–Kan equivalence (weak maps are bijective on components).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe w u₁ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK

open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.SectionedFibrationClassification.Binerve

variable {O : Type u₁} [EnrichedCategory SSet.{w} O] {P : Type u₂} [EnrichedCategory SSet.{w} P]
  (F : EnrichedFunctor SSet.{w} O P)

lemma map_lcomp (p : ℕ) {a b c : O} (f : (EnrichedCategory.Hom a b : SSet.{w}).obj (op ⦋p⦌))
    (g : (EnrichedCategory.Hom b c : SSet.{w}).obj (op ⦋p⦌)) :
    (F.map a c).app (op ⦋p⦌) (lcomp p f g) =
      lcomp p ((F.map a b).app (op ⦋p⦌) f) ((F.map b c).app (op ⦋p⦌) g) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) (op ⦋p⦌))
    (show ((EnrichedCategory.Hom a b : SSet.{w}) ⊗ (EnrichedCategory.Hom b c : SSet.{w})).obj
      (op ⦋p⦌) from (f, g))
  exact h

lemma map_lid (p : ℕ) (a : O) : (F.map a a).app (op ⦋p⦌) (lid p a) = lid p (F.obj a) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id a) (op ⦋p⦌)) PUnit.unit
  exact h

/-- **The functor of component categories** `π₀ F : π₀ O ⥤ π₀ P`. -/
def pi0Map : Pi0 O ⥤ Pi0 P where
  obj a := toPi0 (F.obj (show O from a))
  map {a b} φ := SSet.mapπ₀ (F.map (show O from a) (show O from b)) φ
  map_id a := congrArg SSet.π₀.mk (map_lid F 0 (show O from a))
  map_comp {a b c} f g := by
    induction f using SSet.π₀.rec with
    | mk f =>
      induction g using SSet.π₀.rec with
      | mk g => exact congrArg SSet.π₀.mk (map_lcomp F 0 f g)

lemma pi0Map_mk {a b : O} (f : (EnrichedCategory.Hom a b : SSet.{w}) _⦋0⦌) :
    (pi0Map F).map (mk0 f) = mk0 ((F.map a b).app _ f) := rfl

/-- **Dwyer–Kan equivalence**: weak on every mapping simplicial set, and the induced functor of
component categories is full, faithful and essentially surjective. -/
def IsDKEquivalence : Prop :=
  (∀ a b : O, SSetW.IsWeakEquivalence (F.map a b)) ∧
    (pi0Map F).Full ∧ (pi0Map F).Faithful ∧ (pi0Map F).EssSurj

variable {F}

theorem pi0Map_faithful (hw : ∀ a b : O, SSetW.IsWeakEquivalence (F.map a b)) :
    (pi0Map F).Faithful where
  map_injective {a b} := (hw (show O from a) (show O from b)).bijective_mapπ₀.1

theorem pi0Map_full (hw : ∀ a b : O, SSetW.IsWeakEquivalence (F.map a b)) :
    (pi0Map F).Full where
  map_surjective {a b} := (hw (show O from a) (show O from b)).bijective_mapπ₀.2

theorem pi0Map_essSurj (hs : Function.Surjective F.obj) : (pi0Map F).EssSurj where
  mem_essImage b := by
    obtain ⟨a, ha⟩ := hs (show P from b)
    exact ⟨toPi0 a, ⟨eqToIso (show toPi0 (F.obj a) = b from ha)⟩⟩

/-- **A homwise weak functor, surjective on objects, is a Dwyer–Kan equivalence.** -/
theorem isDKEquivalence_of_weak (hw : ∀ a b : O, SSetW.IsWeakEquivalence (F.map a b))
    (hs : Function.Surjective F.obj) : IsDKEquivalence F :=
  ⟨hw, pi0Map_full hw, pi0Map_faithful hw, pi0Map_essSurj hs⟩

end StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK
