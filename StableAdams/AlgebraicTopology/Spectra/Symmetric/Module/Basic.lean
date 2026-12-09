module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Modules over an arbitrary monoid in symmetric spectra: transferred classes and the small object argument

For an arbitrary monoid object `K : SymmetricSpectrum` (`MonObj K`; no cofibrancy or flatness hypothesis),
`Mod SymmetricSpectrum K` with the free/forgetful adjunction `freeModuleAdjunction K`:

* `hasColimits`, `hasLimits`: the forgetful functor creates all limits and (since `SymmetricSpectrum` is
  monoidal closed, so every `X ⊗ -` preserves colimits) all colimits (`ModLim.createsColimitsOfShape`);
* `WK`, `FK`: weak maps `WOmega f.hom` and fibrations `J.rlp f.hom` (`J` the stable generating trivial
  cofibrations); `IK = genI.strictMap free`, `JK = J.strictMap free`;
* **`rlp_IK_iff`**, **`rlp_JK_iff`**: `IK.rlp f ↔ genI.rlp f.hom`, `JK.rlp f ↔ J.rlp f.hom`
  (lifting transposes along the adjunction);
* `isSmall_strictMap`, **`forget_isCardinalAccessible`**, **`free_isFinitelyPresentable`**, and
  **`hasSmallObjectArgument_IK`**, **`hasSmallObjectArgument_JK`** (at `ℵ₀`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

universe w

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

variable (K : SymmetricSpectrum) [MonObj K]

/-- Modules over `K`. -/
abbrev ModK := Mod SymmetricSpectrum K

/-- The free module functor `X ↦ K ⊗ X`. -/
abbrev frK : SymmetricSpectrum ⥤ ModK K := freeModuleFunctor K

/-- The forgetful functor. -/
abbrev fgK : ModK K ⥤ SymmetricSpectrum := Mod.forget (D := SymmetricSpectrum) K

/-- The free/forgetful adjunction. -/
abbrev adjK : frK K ⊣ fgK K := freeModuleAdjunction K

instance tensorLeft_preservesColimitsOfShape (J : Type*) [Category J] (X : SymmetricSpectrum) :
    PreservesColimitsOfShape J (tensorLeft X) := by
  have : (tensorLeft X).IsLeftAdjoint := ⟨_, ⟨ihom.adjunction X⟩⟩
  infer_instance

instance hasColimitsOfShape (J : Type) [SmallCategory J] : HasColimitsOfShape J (ModK K) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (fgK K)

instance hasLimitsOfShape (J : Type) [SmallCategory J] : HasLimitsOfShape J (ModK K) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (fgK K)

instance : HasLimitsOfSize.{0, 0} (ModK K) := ⟨fun _ _ => inferInstance⟩
instance : HasColimitsOfSize.{0, 0} (ModK K) := ⟨fun _ _ => inferInstance⟩

instance : HasPushouts (ModK K) := inferInstance
instance : HasCoproducts.{0} (ModK K) := ⟨fun _ => inferInstance⟩
instance : HasFiniteLimits (ModK K) := hasFiniteLimits_of_hasLimitsOfSize.{0, 0} _
instance : HasFiniteColimits (ModK K) := hasFiniteColimits_of_hasColimitsOfSize.{0, 0} _

instance fgK_preservesColimitsOfShape (J : Type) [SmallCategory J] :
    PreservesColimitsOfShape J (fgK K) := inferInstance

/-- Weak maps of `K`-modules: underlying stable equivalences. -/
def WK : MorphismProperty (ModK K) := WOmega.inverseImage (fgK K)

/-- Fibrations of `K`-modules: underlying `J`-fibrations. -/
def FK : MorphismProperty (ModK K) := J.rlp.inverseImage (fgK K)

/-- Generating cofibrations of `K`-modules. -/
def IK : MorphismProperty (ModK K) := genI.strictMap (frK K)

/-- Generating trivial cofibrations of `K`-modules. -/
def JK : MorphismProperty (ModK K) := J.strictMap (frK K)

variable {K}

theorem rlp_strictMap_free_iff (P : MorphismProperty SymmetricSpectrum) {M N : ModK K} (f : M ⟶ N) :
    (P.strictMap (frK K)).rlp f ↔ P.rlp ((fgK K).map f) := by
  constructor
  · intro h A B i hi
    exact ((adjK K).hasLiftingProperty_iff i f).1 (h _ ⟨hi⟩)
  · rintro h _ _ _ ⟨hi⟩
    exact ((adjK K).hasLiftingProperty_iff _ f).2 (h _ hi)

theorem rlp_IK_iff {M N : ModK K} (f : M ⟶ N) : (IK K).rlp f ↔ genI.rlp ((fgK K).map f) :=
  rlp_strictMap_free_iff genI f

theorem rlp_JK_iff {M N : ModK K} (f : M ⟶ N) : (JK K).rlp f ↔ J.rlp ((fgK K).map f) :=
  rlp_strictMap_free_iff J f

/-- The strict image of a small class is small. -/
theorem isSmall_strictMap {C D : Type*} [Category C] [Category D] (P : MorphismProperty C) [IsSmall.{w} P]
    (F : C ⥤ D) : IsSmall.{w} (P.strictMap F) := by
  refine ⟨?_⟩
  let g : P.toSet → (P.strictMap F).toSet := fun x => ⟨F.mapArrow.obj x.1, ⟨x.2⟩⟩
  refine small_of_surjective (f := g) ?_
  rintro ⟨⟨l, r, h⟩, ha⟩
  change P.strictMap F h at ha
  cases ha with
  | map hf => exact ⟨⟨Arrow.mk _, hf⟩, rfl⟩

instance isSmall_IK : IsSmall.{0} (IK K) := isSmall_strictMap genI _
instance isSmall_JK : IsSmall.{0} (JK K) := isSmall_strictMap J _

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance forget_isCardinalAccessible : (fgK K).IsCardinalAccessible.{0} Cardinal.aleph0.{0} where
  preservesColimitOfShape J _ _ := inferInstance

theorem free_isFinitelyPresentable (X : SymmetricSpectrum) [IsFinitelyPresentable.{0} X] :
    IsFinitelyPresentable.{0} ((frK K).obj X) :=
  (adjK K).isCardinalPresentable_leftAdjoint_obj _ X

theorem isCardinalForSmallObjectArgument_strictMap_free (P : MorphismProperty SymmetricSpectrum)
    [IsSmall.{0} P] (hP : ∀ {X Y : SymmetricSpectrum} {f : X ⟶ Y}, P f → IsFinitelyPresentable.{0} X) :
    (P.strictMap (frK K)).IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} where
  isSmall := isSmall_strictMap P _
  preservesColimit {A B X Y} i hi f hf := by
    cases hi with
    | @map X' Y' g hg =>
      have := hP hg
      have := free_isFinitelyPresentable (K := K) X'
      infer_instance

instance hasSmallObjectArgument_IK : HasSmallObjectArgument.{0} (IK K) :=
  ⟨.aleph0, inferInstance, inferInstance,
    isCardinalForSmallObjectArgument_strictMap_free genI fun hf => (genI_isFinitelyPresentable hf).1⟩

instance hasSmallObjectArgument_JK : HasSmallObjectArgument.{0} (JK K) :=
  ⟨.aleph0, inferInstance, inferInstance,
    isCardinalForSmallObjectArgument_strictMap_free J fun hf => (genJ_isFinitelyPresentable hf).1⟩

end StableAdams.ConnectiveComplexKTheory.ModStab
