module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFreeGenerators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic Day-convolution calculus for `λ_n ∧ F_aS⁰`

* `fU_rtMod`: the module-level whiskering `f ⊙ Y` on the free unit of `R ⊙ (X ⊙ Y)` (generic `Mod`);
* `prefix_rho`: `(P ⊗ 1) ≫ α ≫ B ◁ ρ = ρ ≫ P` (any monoidal category);
* `core_whisker`, `core_assemble`: a first Day generator `P ≫ [s, ι] ≫ map o`, smashed with a second
  generator, through `α` and `S ◁ ψ` (generic Day functors `C ⊛⥤ V`);
* `gen_whiskerRight_app`: right whiskering along Day units on arbitrary generators.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor MonoidalCategory.ExternalProduct

section genMod
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The module-level whiskering `f ⊙ Y` on the free unit of `R ⊙ (X ⊙ Y)`. -/
lemma fU_rtMod {X X' : C} (f : freeModule R X ⟶ freeModule R X') (Y : C) :
    GenFree.fU R (X ⊗ Y) ≫ ((freeRtModIso R X Y).inv ≫ rtModMap R f (𝟙 Y) ≫
        (freeRtModIso R X' Y).hom).hom =
      (GenFree.fU R X ≫ f.hom) ▷ Y ≫ (α_ R X' Y).hom := by
  change GenFree.fU R (X ⊗ Y) ≫ (α_ R X Y).inv ≫ (rtModMap R f (𝟙 Y)).hom ≫ (α_ R X' Y).hom = _
  have h1 : GenFree.fU R (X ⊗ Y) ≫ (α_ R X Y).inv = GenFree.fU R X ▷ Y := by
    simp only [GenFree.fU]
    monoidal
  rw [rtModMap_hom, tensorHom_id, ← Category.assoc, h1]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (α_ R X' Y).hom) (comp_whiskerRight (GenFree.fU R X) f.hom Y).symm)

end genMod

/-- Prefix coherence: `(P ⊗ 1) ≫ α ≫ B ◁ ρ = ρ ≫ P`. -/
@[reassoc]
lemma prefix_rho {V : Type*} [Category V] [MonoidalCategory V] {A B : V} (P : A ⟶ B ⊗ 𝟙_ V) :
    (P ⊗ₘ 𝟙 (𝟙_ V)) ≫ (α_ B (𝟙_ V) (𝟙_ V)).hom ≫ B ◁ (ρ_ (𝟙_ V)).hom = (ρ_ A).hom ≫ P := by
  rw [tensorHom_id]
  monoidal


section GenDay

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {V : Type u₂} [Category.{v₂} V]
    [MonoidalCategory C] [MonoidalCategory V]
    [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
    [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorRight v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]



/-- The Day-level computation behind `λ_n ⊙ Y`: a first factor `P ≫ [s, ι] ≫ map o`, smashed with a
second generator `v`, through `α` and `S ◁ ψ`. -/
lemma core_whisker (S X' Y Z : C ⊛⥤ V) (ψ : X' ⊗ Y ⟶ Z) {x₁ xn w ya : C} (o : x₁ ⊗ xn ⟶ w)
    {A K L : V} (P : A ⟶ S.functor.obj x₁ ⊗ K) (ιn : K ⟶ X'.functor.obj xn)
    (v : L ⟶ Y.functor.obj ya) :
    ((P ≫ (S.functor.obj x₁ ◁ ιn ≫ MixedGen.ηd S X' x₁ xn) ≫ (S ⊗ X').functor.map o) ⊗ₘ v) ≫
        MixedGen.ηd (S ⊗ X') Y w ya ≫ (α_ S X' Y).hom.natTrans.app (w ⊗ ya) ≫
          (S ◁ ψ).natTrans.app (w ⊗ ya) =
      (P ⊗ₘ 𝟙 L) ≫ (α_ _ _ _).hom ≫
        S.functor.obj x₁ ◁ ((ιn ⊗ₘ v) ≫ MixedGen.ηd X' Y xn ya ≫ ψ.natTrans.app (xn ⊗ ya)) ≫
          MixedGen.ηd S Z x₁ (xn ⊗ ya) ≫ (S ⊗ Z).functor.map ((α_ x₁ xn ya).inv ≫ o ▷ ya) := by
  rw [tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc]
  rw [MixedGen.map_whiskerRight_ηd_assoc, (α_ S X' Y).hom.natTrans.naturality_assoc,
    (S ◁ ψ).natTrans.naturality, MixedGen.ηd_assoc_hom_assoc,
    (S ◁ ψ).natTrans.naturality_assoc, MixedGen.ηd_whiskerLeft_assoc,
    CategoryTheory.Functor.map_comp]
  rw [whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def']
  monoidal

/-- `core_whisker` with unit generators, a first-generator identity `h5` and a reindexing `ho`. -/
lemma core_assemble (S X' Y Z : C ⊛⥤ V) (ψ : X' ⊗ Y ⟶ Z) {x₁ xn w ya w' : C} (o : x₁ ⊗ xn ⟶ w)
    (o' : x₁ ⊗ (xn ⊗ ya) ⟶ w') (c : w' ⟶ w ⊗ ya) (ho : (α_ x₁ xn ya).inv ≫ o ▷ ya = o' ≫ c)
    {A : V} (P : A ⟶ S.functor.obj x₁ ⊗ 𝟙_ V) (ιn : 𝟙_ V ⟶ X'.functor.obj xn)
    (v : 𝟙_ V ⟶ Y.functor.obj ya) (ι' : 𝟙_ V ⟶ Z.functor.obj (xn ⊗ ya))
    (h5 : (ιn ⊗ₘ v) ≫ MixedGen.ηd X' Y xn ya ≫ ψ.natTrans.app (xn ⊗ ya) = (ρ_ (𝟙_ V)).hom ≫ ι') :
    ((P ≫ (S.functor.obj x₁ ◁ ιn ≫ MixedGen.ηd S X' x₁ xn) ≫ (S ⊗ X').functor.map o) ⊗ₘ v) ≫
        MixedGen.ηd (S ⊗ X') Y w ya ≫ (α_ S X' Y).hom.natTrans.app (w ⊗ ya) ≫
          (S ◁ ψ).natTrans.app (w ⊗ ya) =
      (ρ_ A).hom ≫ (P ≫ (S.functor.obj x₁ ◁ ι' ≫ MixedGen.ηd S Z x₁ (xn ⊗ ya)) ≫
        (S ⊗ Z).functor.map o') ≫ (S ⊗ Z).functor.map c := by
  rw [core_whisker, h5, MonoidalCategory.whiskerLeft_comp, Category.assoc, prefix_rho_assoc, ho,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]

/-- Whiskering on the right along Day units, with an arbitrary pair of generators. -/
lemma gen_whiskerRight_app (X X'' Y W : C ⊛⥤ V) (φ : X ⟶ X'') (χ : X'' ⊗ Y ⟶ W) {x y : C}
    {A L : V} (u : A ⟶ X.functor.obj x) (v : L ⟶ Y.functor.obj y) :
    (u ⊗ₘ v) ≫ MixedGen.ηd X Y x y ≫ (φ ▷ Y ≫ χ).natTrans.app (x ⊗ y) =
      ((u ≫ φ.natTrans.app x) ⊗ₘ v) ≫ MixedGen.ηd X'' Y x y ≫ χ.natTrans.app (x ⊗ y) := by
  rw [DayFunctor.comp_natTrans, NatTrans.comp_app, MixedGen.ηd_whiskerRight_assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end GenDay

end StableAdams.ConnectiveComplexKTheory.SymStab
