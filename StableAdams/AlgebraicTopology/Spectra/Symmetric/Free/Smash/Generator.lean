module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.RightUnitor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Module maps out of `R⊙X ∧_R R⊙Y` and the free generators

* `GenFree.freeRel_hom_ext` (generic, any commutative monoid `R` in a symmetric monoidal category
  with coequalizers preserved by tensoring): module maps out of `R⊙X ∧_R R⊙Y` are determined on
  `fU X ⊗ fU Y` followed by the relative-smash quotient (`fU X = (λ_X)⁻¹ ≫ η ▷ X`).
* `fgen k B : B ⟶ (F_k B)_k`: the free generator, the unit of `F_k ⊣ ev_k`; `fgen_eq`: it is the
  identity summand of `seqFree k B` followed by the free unit `fU`.
* `s1`: the unit element of `𝕊` in degree zero.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The free unit `X ⟶ R ⊗ X`. -/
noncomputable abbrev fU (X : C) : X ⟶ R ⊗ X := (λ_ X).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ X

omit [SymmetricCategory C] [IsCommMonObj R] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
lemma fU_tensor_coh (X Y : C) :
    fU R (X ⊗ Y) ≫ (α_ R X Y).inv ≫ (R ⊗ X) ◁ fU R Y = fU R X ⊗ₘ fU R Y := by
  have h1 : fU R (X ⊗ Y) ≫ (α_ R X Y).inv = fU R X ▷ Y := by
    simp only [fU]
    monoidal
  rw [← Category.assoc, h1, MonoidalCategory.tensorHom_def]

/-- The comparison `R⊙X ∧_R R⊙Y ≅ R ⊙ (X ⊙ Y)` on the free generators. -/
lemma fU_comparison_inv (X Y : C) :
    fU R (X ⊗ Y) ≫ (freeRtModIso R X Y).inv.hom ≫ (relFreeIso R (freeModule R X) Y).inv.hom =
      (fU R X ⊗ₘ fU R Y) ≫ relπ R (freeModule R X) (freeModule R Y) := by
  rw [relFreeIso_inv_hom_eq, ← fU_tensor_coh]
  simp only [Category.assoc]
  rfl

/-- Module maps out of `R⊙X ∧_R R⊙Y` are determined on `fU X ⊗ fU Y`. -/
theorem freeRel_hom_ext (X Y : C) {M : Mod C R}
    (f g : freeModule R X ⊗ freeModule R Y ⟶ M)
    (h : (fU R X ⊗ₘ fU R Y) ≫ relπ R (freeModule R X) (freeModule R Y) ≫ f.hom =
      (fU R X ⊗ₘ fU R Y) ≫ relπ R (freeModule R X) (freeModule R Y) ≫ g.hom) : f = g := by
  apply (cancel_epi ((freeRtModIso R X Y).inv ≫ (relFreeIso R (freeModule R X) Y).inv)).1
  rw [Category.assoc, Category.assoc]
  apply (freeModuleHomEquiv (X ⊗ Y) M).injective
  change (λ_ (X ⊗ Y)).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ (X ⊗ Y) ≫
      ((freeRtModIso R X Y).inv ≫ (relFreeIso R (freeModule R X) Y).inv ≫ f).hom =
    (λ_ (X ⊗ Y)).inv ≫ (MonObj.one : 𝟙_ C ⟶ R) ▷ (X ⊗ Y) ≫
      ((freeRtModIso R X Y).inv ≫ (relFreeIso R (freeModule R X) Y).inv ≫ g).hom
  rw [Mod.comp_hom', Mod.comp_hom', Mod.comp_hom', Mod.comp_hom']
  have e := fU_comparison_inv R X Y
  simp only [fU, Category.assoc] at e h ⊢
  rw [reassoc_of% e, reassoc_of% e]
  exact h

end GenFree

/-- The free generator `B ⟶ (F_k B)_k`. -/
noncomputable abbrev fgen (k : ℕ) (B : PointedSSet.{0}) :
    B ⟶ ((freeSpectrum k).obj B).X.functor.obj (𝔪 k) :=
  (freeSpectrumAdj k).unit.app B

lemma fgen_eq (k : ℕ) (B : PointedSSet.{0}) :
    fgen k B = Sigma.ι (fun _ : 𝔪 k ⟶ 𝔪 k => B) (𝟙 _) ≫
      (GenFree.fU 𝕊 ((seqFree k).obj B)).natTrans.app (𝔪 k) :=
  freeSpectrumAdj_unit_app k B

/-- The unit element of `𝕊` in degree zero. -/
noncomputable abbrev s1 : 𝟙_ PointedSSet.{0} ⟶ SymmetricSequence.sphere.functor.obj (𝟙_ FiniteBijection) :=
  DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
    (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊).natTrans.app (𝟙_ FiniteBijection)

end StableAdams.ConnectiveComplexKTheory.SymStab
