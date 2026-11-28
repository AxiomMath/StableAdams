module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProductBraiding
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The symmetry of the smash product of free symmetric spectra

* `GenFree.fU_nat` (generic): the free unit `fU X : X ⟶ R ⊗ X` is natural;
* `GenFree.fU_comp_hom` (generic): the comparison `cmpF X Y : R⊙X ∧_R R⊙Y ≅ R⊙(X ⊗ Y)`
  (`relFreeIso ≪≫ freeRtModIso`) sends `fU X ⊗ fU Y` to `fU (X ⊗ Y)`;
* **`GenFree.braid_cmpF`** (generic, any commutative monoid in a symmetric monoidal category):
  `β ≫ cmpF Y X = cmpF X Y ≫ R⊙β_{X,Y}` (`relπ_relBraidHom`, `freeRel_hom_ext`);
* **`braid_freeFreeIso`**: for free symmetric spectra,
  `β ≫ freeFreeIso b a K B = freeFreeIso a b B K ≫ 𝕊⊙(blockSwap a b B K)`: the symmetry is the free
  module map on the block swap (label swap and block permutation `β_{𝔪 b, 𝔪 a}`).
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The comparison `R⊙X ∧_R R⊙Y ≅ R⊙(X ⊗ Y)`. -/
abbrev cmpF (X Y : C) : freeModule R X ⊗ freeModule R Y ≅ freeModule R (X ⊗ Y) :=
  relFreeIso R (freeModule R X) Y ≪≫ freeRtModIso R X Y

omit [SymmetricCategory C] [IsCommMonObj R] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
lemma fU_nat {X Y : C} (φ : X ⟶ Y) :
    StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ≫ R ◁ φ = φ ≫ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y := by
  simp only [StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU, Category.assoc]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

lemma fU_comp_hom (X Y : C) :
    (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
        relπ R (freeModule R X) (freeModule R Y) ≫ (cmpF R X Y).hom.hom =
      StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X ⊗ Y) := by
  have e := StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU_comparison_inv R X Y
  have i1 : (relFreeIso R (freeModule R X) Y).inv.hom ≫ (relFreeIso R (freeModule R X) Y).hom.hom = 𝟙 _ := by
    rw [← Mod.comp_hom', Iso.inv_hom_id]; rfl
  have i2 : (freeRtModIso R X Y).inv.hom ≫ (freeRtModIso R X Y).hom.hom = 𝟙 _ := by
    rw [← Mod.comp_hom', Iso.inv_hom_id]; rfl
  have hc : (cmpF R X Y).hom.hom =
      (relFreeIso R (freeModule R X) Y).hom.hom ≫ (freeRtModIso R X Y).hom.hom := Mod.comp_hom' _ _
  rw [hc, ← Category.assoc, ← e]
  simp only [Category.assoc]
  rw [reassoc_of% i1, i2, Category.comp_id]

/-- **The symmetry of free modules through the comparison.** -/
theorem braid_cmpF (X Y : C) :
    (β_ (freeModule R X) (freeModule R Y)).hom ≫ (cmpF R Y X).hom =
      (cmpF R X Y).hom ≫ (freeModuleFunctor R).map (β_ X Y).hom := by
  apply StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.freeRel_hom_ext R X Y
  have hb : (β_ (freeModule R X) (freeModule R Y)).hom.hom =
      (relBraidHom R (freeModule R X) (freeModule R Y)).hom :=
    congrArg (fun f => Mod.Hom.hom f) (braiding_hom_eq R _ _)
  have hL : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        ((β_ (freeModule R X) (freeModule R Y)).hom ≫ (cmpF R Y X).hom).hom =
      (β_ X Y).hom ≫ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (Y ⊗ X) := by
    rw [Mod.comp_hom', hb, relπ_relBraidHom_assoc, ← Category.assoc,
      BraidedCategory.braiding_naturality, Category.assoc, fU_comp_hom]
  have hR : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        ((cmpF R X Y).hom ≫ (freeModuleFunctor R).map (β_ X Y).hom).hom =
      StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X ⊗ Y) ≫ R ◁ (β_ X Y).hom := by
    erw [Mod.comp_hom']
    rw [← Category.assoc (relπ R _ _), ← Category.assoc, fU_comp_hom]
    rfl
  exact hL.trans ((fU_nat R (β_ X Y).hom).symm.trans hR.symm)

end GenFree

local notation "𝕊" => SymmetricSequence.sphere

private lemma braid_aux {D : Type*} [Category D] {P Q M₁ M₂ N₁ N₂ V₁ V₂ : D} (β : P ⟶ Q)
    (r₁ : Q ≅ M₁) (t₁ : M₁ ≅ N₁) (c₁ : N₁ ≅ V₁) (r₂ : P ≅ M₂) (t₂ : M₂ ≅ N₂) (c₂ : N₂ ≅ V₂)
    (g : N₂ ⟶ N₁) (s : V₂ ⟶ V₁) (h1 : β ≫ (r₁ ≪≫ t₁).hom = (r₂ ≪≫ t₂).hom ≫ g)
    (h2 : g ≫ c₁.hom = c₂.hom ≫ s) :
    β ≫ (r₁ ≪≫ t₁ ≪≫ c₁).hom = (r₂ ≪≫ t₂ ≪≫ c₂).hom ≫ s := by
  simp only [Iso.trans_hom, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, h2]

/-- **The symmetry of free symmetric spectra is the free block swap.** -/
theorem braid_freeFreeIso (a b : ℕ) (B K : PointedSSet.{0}) :
    (β_ ((freeSpectrum a).obj B) ((freeSpectrum b).obj K)).hom ≫ (freeFreeIso b a K B).hom =
      (freeFreeIso a b B K).hom ≫ (freeModuleFunctor 𝕊).map (blockSwap a b B K) := by
  have h1 := GenFree.braid_cmpF 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)
  have h2 := congrArg (freeModuleFunctor 𝕊).map (braid_freeTensorIso a b B K)
  rw [Functor.map_comp, Functor.map_comp] at h2
  exact braid_aux _ _ _ ((freeModuleFunctor 𝕊).mapIso (freeTensorIso b a K B)) _ _
    ((freeModuleFunctor 𝕊).mapIso (freeTensorIso a b B K)) _ _ h1 h2

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp
