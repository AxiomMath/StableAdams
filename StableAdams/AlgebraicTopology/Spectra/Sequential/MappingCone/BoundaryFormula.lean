module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.SuspensionIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.ExactSequence
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.DerivedCofiber

open Spectrum SequentialCone

def coneTargetArrow (f : Arrow Spectrum.{u}) : Arrow Spectrum.{u} :=
  Arrow.mk (f.hom ≫ inclusion f.right)

def firstComparison (f : Arrow Spectrum.{u}) : f ⟶ coneTargetArrow f :=
  Arrow.homMk (𝟙 f.left) (inclusion f.right) (by simp [coneTargetArrow])

def doubleComparison (f : Arrow Spectrum.{u}) :
    Arrow.mk (inclusion f.left) ⟶ coneTargetArrow f :=
  Arrow.homMk (𝟙 f.left) (coneFunctor.map f.hom) (by
    change 𝟙 f.left ≫ (f.hom ≫ inclusion f.right) = inclusion f.left ≫ coneFunctor.map f.hom
    rw [Category.id_comp, inclusion_natural])

theorem coneFunctor_stable_weak {A B : Spectrum.{u}} (f : A ⟶ B) :
    IsStableWeakEquivalence (coneFunctor.map f) := by
  apply IsStableWeakEquivalence.of_comp_left (RelativeCategoryHammocks.levelWeak_le_stableWeak (cone_level_weak B))
  rw [toZero_ext (coneFunctor.map f ≫ toZero (cone B))]
  exact RelativeCategoryHammocks.levelWeak_le_stableWeak (cone_level_weak A)

instance coneTargetArrow_underlying_mono (f : Arrow Spectrum.{u})
    [∀ n, Mono (PtSSet.toSSet.map (f.hom.f n))] (n : ℕ) :
    Mono (PtSSet.toSSet.map ((coneTargetArrow f).hom.f n)) := by
  change Mono (PtSSet.toSSet.map (f.hom.f n ≫ (inclusion f.right).f n))
  rw [Functor.map_comp]
  infer_instance

instance inclusionArrow_underlying_mono (E : Spectrum.{u}) (n : ℕ) :
    Mono (PtSSet.toSSet.map ((Arrow.mk (inclusion E)).hom.f n)) := by
  change Mono (PtSSet.toSSet.map ((inclusion E).f n))
  infer_instance

theorem doubleComparison_stable_weak (f : Arrow Spectrum.{u})
    [∀ n, Mono (PtSSet.toSSet.map (f.hom.f n))] :
    IsStableWeakEquivalence (coneMap (doubleComparison f)) :=
  coneMap_stable_weak _ (isStableWeakEquivalence_id _) (coneFunctor_stable_weak f.hom)

theorem firstComparison_collapse (f : Arrow Spectrum.{u}) :
    coneMap (firstComparison f) ≫ mappingConeCollapse (coneTargetArrow f).hom =
      mappingConeCollapse f.hom := by
  have h := coneCollapse_natural (firstComparison f)
  change _ = mappingConeCollapse f.hom ≫ suspensionFunctor.map (𝟙 f.left) at h
  erw [suspensionFunctor.map_id, Category.comp_id] at h
  exact h

theorem doubleComparison_collapse (f : Arrow Spectrum.{u}) :
    coneMap (doubleComparison f) ≫ mappingConeCollapse (coneTargetArrow f).hom =
      doubleConeCollapse f.left := by
  have h := coneCollapse_natural (doubleComparison f)
  change _ = doubleConeCollapse f.left ≫ suspensionFunctor.map (𝟙 f.left) at h
  erw [suspensionFunctor.map_id, Category.comp_id] at h
  exact h

theorem coneTarget_boundary_formula (f : Arrow Spectrum.{u})
    [∀ n, Mono (PtSSet.toSSet.map (f.hom.f n))] (q : ℤ) :
    boundary (coneTargetArrow f) q = stableHomotopyGroupMap (mappingConeCollapse (coneTargetArrow f).hom) q ≫
      (OrderedStableSuspension.Positive.sIso f.left q).inv := by
  haveI : IsIso (stableHomotopyGroupMap (coneMap (doubleComparison f)) q) := doubleComparison_stable_weak f q
  apply (cancel_epi (stableHomotopyGroupMap (coneMap (doubleComparison f)) q)).mp
  erw [boundary_natural, stableHomotopyGroupMap_id, Category.comp_id]
  rw [← Category.assoc, ← stableHomotopyGroupMap_comp, doubleComparison_collapse,
    OrderedStableSuspension.Positive.sIso_inv, IsIso.hom_inv_id_assoc]
  rfl

theorem boundary_quotient_formula (f : Arrow Spectrum.{u})
    [∀ n, Mono (PtSSet.toSSet.map (f.hom.f n))] (q : ℤ) :
    boundary f q = stableHomotopyGroupMap (mappingConeCollapse f.hom) q ≫
      (OrderedStableSuspension.Positive.sIso f.left q).inv := by
  have hn := boundary_natural (firstComparison f) q
  change _ = boundary f q ≫ stableHomotopyGroupMap (𝟙 f.left) (q - 1) at hn
  rw [stableHomotopyGroupMap_id, Category.comp_id] at hn
  rw [← hn, coneTarget_boundary_formula, ← Category.assoc,
    ← stableHomotopyGroupMap_comp, firstComparison_collapse]

end StableAdams.SequentialMappingCone.DerivedCofiber
