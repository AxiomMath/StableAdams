module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra
open SSet StableAdams.SectionedFibrationClassification Core SSet.modelCategoryQuillen

namespace StableAdams.PicardGammaSpace.CoreProducts

noncomputable section

universe u

theorem pi_quasicategory {I : Type} (F : I → SSet.{u}) [∀ i, (F i).Quasicategory] :
    (∏ᶜ F : SSet.{u}).Quasicategory where
  hornFilling' n i a h0 hn := by
    classical
    choose l hl using fun j => Quasicategory.hornFilling' (a ≫ Pi.π F j) h0 hn
    refine ⟨Pi.lift l, ?_⟩
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π]
    exact hl j

theorem pi_kan {I : Type} (F : I → SSet.{u}) [∀ i, KanComplex (F i)] :
    KanComplex (∏ᶜ F : SSet.{u}) := by
  rw [KanComplex, isFibrant_iff, fibration_iff]
  intro A C ι hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  constructor
  intro a b sq
  classical
  choose l hl using fun j : I => KanComplex.hornFilling (a ≫ Pi.π F j)
  refine ⟨⟨⟨Pi.lift l, ?_, terminal.hom_ext _ _⟩⟩⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Pi.lift_comp_π]
  exact (hl j).symm

attribute [local instance] pi_quasicategory pi_kan

variable {I : Type} (F : I → SSet.{u}) [∀ i, (F i).Quasicategory]

local instance core_kan (i : I) : KanComplex (Core.core (F i) : SSet.{u}) :=
  Core.core_kanComplex

def toProduct : (Core.core (∏ᶜ F : SSet.{u}) : SSet.{u}) ⟶
    ∏ᶜ fun i => (Core.core (F i) : SSet.{u}) :=
  Pi.lift fun i => Core.coreMap (Pi.π F i)

def fromProduct : (∏ᶜ fun i => (Core.core (F i) : SSet.{u})) ⟶
    (Core.core (∏ᶜ F : SSet.{u}) : SSet.{u}) :=
  Core.kanToCore (Limits.Pi.map fun i => (Core.core (F i)).ι)

@[reassoc (attr := simp)]
theorem fromProduct_ι :
    fromProduct F ≫ (Core.core (∏ᶜ F : SSet.{u})).ι =
      Limits.Pi.map fun i => (Core.core (F i)).ι := rfl

@[reassoc (attr := simp)]
theorem toProduct_π (i : I) :
    toProduct F ≫ Pi.π (fun j => (Core.core (F j) : SSet.{u})) i =
      Core.coreMap (Pi.π F i) := Pi.lift_comp_π _ _

def coreProductIso : (Core.core (∏ᶜ F : SSet.{u}) : SSet.{u}) ≅
    (∏ᶜ fun i => (Core.core (F i) : SSet.{u})) where
  hom := toProduct F
  inv := fromProduct F
  hom_inv_id := by
    rw [← cancel_mono (Core.core (∏ᶜ F : SSet.{u})).ι, Category.assoc,
      fromProduct_ι, Category.id_comp]
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, toProduct_π, Core.coreMap_ι]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, toProduct_π, Category.id_comp]
    rw [← cancel_mono (Core.core (F i)).ι, Category.assoc, Core.coreMap_ι,
      ← Category.assoc, fromProduct_ι, Limits.Pi.map_π]

end

end StableAdams.PicardGammaSpace.CoreProducts
