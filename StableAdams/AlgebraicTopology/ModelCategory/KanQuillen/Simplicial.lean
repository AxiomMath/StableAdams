module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial sets as a simplicial model category

Instance of the convention `simplicial-model-function-complex-data` for `SSet` with the
Kan–Quillen model structure `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory`: mapping complexes are the
internal homs (Mathlib's `SimplicialCategory SSet`), tensors are products, cotensors are internal
homs, and SM7 is the pullback-power property of monomorphisms and Kan fibrations (Mathlib's
`SSet.fibration_pullbackObjObjπ`), with its trivial halves deduced from the pushout-product of
anodyne extensions and from base change of trivial fibrations.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

open SSet SSet.modelCategoryQuillen

attribute [local instance] KanQuillen.modelCategory

/-- The enriched precomposition of `SSet` is the internal-hom precomposition. -/
lemma sHomFunctor_map_app {K K' : SSet.{u}} (i : K ⟶ K') (L : SSet.{u}) :
    ((sHomFunctor SSet.{u}).map i.op).app L = (pre i).app L := by
  ext n f
  apply Functor.functorHom_ext
  intro Y g
  ext x
  simp [pre, eHomWhiskerRight, conjugateEquiv]
  with_unfolding_all rfl

/-- The enriched postcomposition of `SSet` is the internal-hom postcomposition. -/
lemma sHomFunctor_obj_map (K : SSet.{u}) {L L' : SSet.{u}} (p : L ⟶ L') :
    ((sHomFunctor SSet.{u}).obj (op K)).map p = (ihom K).map p := by
  ext n f
  rfl

/-- The SM7 square of `SSet`, as a pullback-power square of the internal hom. -/
noncomputable def toInternalHomSq {A A' B B' : SSet.{u}} {i : A ⟶ A'} {p : B ⟶ B'}
    (sq : (sHomFunctor SSet.{u}).PullbackObjObj i p) :
    MonoidalClosed.internalHom.PullbackObjObj i p where
  pt := sq.pt
  fst := sq.fst
  snd := sq.snd
  isPullback := by
    have h := sq.isPullback
    rw [sHomFunctor_obj_map, sHomFunctor_map_app] at h
    exact h
  π := sq.π
  π_fst := by
    have h := sq.π_fst
    rw [sHomFunctor_map_app] at h
    exact h
  π_snd := by
    have h := sq.π_snd
    rw [sHomFunctor_obj_map] at h
    exact h

lemma mono_whiskerLeft (A : SSet.{u}) {X Y : SSet.{u}} (j : X ⟶ Y) [hj : Mono j] :
    Mono (A ◁ j) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have hj' : Function.Injective (j.app n) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 hj n)
  rintro ⟨a, x⟩ ⟨a', x'⟩ h
  have h1 : a = a' := congrArg Prod.fst h
  have h2 : j.app n x = j.app n x' := congrArg Prod.snd h
  rw [h1, hj' h2]

/-- A Kan fibration whose image lifts against monomorphisms is a trivial fibration. -/
lemma weak_of_rlp_I {X Y : SSet.{u}} {f : X ⟶ Y} (h : I.rlp f) : SSetW.IsWeakEquivalence f :=
  (KanQuillen.rlp_I_le_trivialFibrations _ h).2

/-- **SM7 for simplicial sets.** -/
theorem sm7_sSet {A A' B B' : SSet.{u}} (i : A ⟶ A') (p : B ⟶ B') [Cofibration i] [Fibration p]
    (sq : (sHomFunctor SSet.{u}).PullbackObjObj i p) :
    IsKanFibration sq.π ∧ (WeakEquivalence i ∨ WeakEquivalence p → SSetW.IsWeakEquivalence sq.π) := by
  have hi : Mono i := (modelCategoryQuillen.cofibration_iff i).1 inferInstance
  let sq' := toInternalHomSq sq
  have hfib : Fibration sq'.π := fibration_pullbackObjObjπ sq'
  refine ⟨(modelCategoryQuillen.fibration_iff _).1 hfib, ?_⟩
  have hpJ : J.rlp p := (modelCategoryQuillen.fibration_iff p).1 inferInstance
  rintro (hw | hw)
  · have ha : anodyneExtensions i := KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _
      ⟨(HomotopicalAlgebra.cofibration_iff i).1 inferInstance,
        (HomotopicalAlgebra.weakEquivalence_iff i).1 hw⟩
    have hI : I.rlp sq'.π := by
      rw [← rlp_monomorphisms]
      intro X Y j hj
      have : Mono j := hj
      let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
      rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
      exact anodyneExtensions_pushoutObjObjι' sq₁₂ ha p
        ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
    exact weak_of_rlp_I hI
  · have hpI : I.rlp p := KanQuillen.trivialFibrations_le_rlp_I KanQuillen.keyFacts _
      ⟨hpJ, (HomotopicalAlgebra.weakEquivalence_iff p).1 hw⟩
    have hpost : ∀ K : SSet.{u}, I.rlp ((ihom K).map p) := by
      intro K
      rw [← rlp_monomorphisms]
      intro X Y j hj
      have : Mono j := hj
      have : Mono ((tensorLeft K).map j) := mono_whiskerLeft K j
      rw [← (ihom.adjunction K).hasLiftingProperty_iff]
      rw [← rlp_monomorphisms] at hpI
      exact hpI _ (monomorphisms.infer_property _)
    have hsnd : I.rlp sq'.snd :=
      IsStableUnderBaseChange.of_isPullback sq'.isPullback (hpost A)
    have hcomp : sq'.π ≫ sq'.snd = (ihom A').map p := sq'.π_snd
    have h2 : SSetW.IsWeakEquivalence (sq'.π ≫ sq'.snd) := by
      rw [hcomp]; exact weak_of_rlp_I (hpost A')
    exact SSetW.IsWeakEquivalence.of_comp_left (weak_of_rlp_I hsnd) h2

/-- The cotensor adjunction of `SSet`: `(A ⟶ B^K) ≃ (K ⊗ A ⟶ B) ≃ (A ⊗ K ⟶ B) ≃ (K ⟶ Map(A, B))`. -/
noncomputable def sSetCotensorEquiv (A B K : SSet.{u}) :
    (A ⟶ (ihom K).obj B) ≃ (K ⟶ (ihom A).obj B) :=
  (((ihom.adjunction K).homEquiv A B).symm.trans ((β_ A K).homCongr (Iso.refl B)).symm).trans
    ((ihom.adjunction A).homEquiv K B)

lemma sSetCotensorEquiv_apply (A B K : SSet.{u}) (f : A ⟶ (ihom K).obj B) :
    sSetCotensorEquiv A B K f = curry ((β_ A K).hom ≫ uncurry f) := by
  simp [sSetCotensorEquiv, curry, uncurry, Iso.homCongr]

lemma sSetCotensorEquiv_naturality_K (A B : SSet.{u}) {K K' : SSet.{u}} (k : K' ⟶ K)
    (f : A ⟶ (ihom K).obj B) :
    sSetCotensorEquiv A B K' (f ≫ (pre k).app B) = k ≫ sSetCotensorEquiv A B K f := by
  rw [sSetCotensorEquiv_apply, sSetCotensorEquiv_apply, ← curry_natural_left, uncurry_pre_app]
  congr 1

lemma sSetCotensorEquiv_naturality_B (A : SSet.{u}) {B B' : SSet.{u}} (K : SSet.{u}) (g : B ⟶ B')
    (f : A ⟶ (ihom K).obj B) :
    sSetCotensorEquiv A B' K (f ≫ (ihom K).map g) = sSetCotensorEquiv A B K f ≫ (ihom A).map g := by
  rw [sSetCotensorEquiv_apply, sSetCotensorEquiv_apply, ← curry_natural_right, uncurry_natural_right,
    Category.assoc]

lemma sSetCotensorEquiv_naturality_A {A A' : SSet.{u}} (B K : SSet.{u}) (a : A' ⟶ A)
    (f : A ⟶ (ihom K).obj B) :
    sSetCotensorEquiv A' B K (a ≫ f) = sSetCotensorEquiv A B K f ≫ (pre a).app B := by
  rw [sSetCotensorEquiv_apply, sSetCotensorEquiv_apply, curry_pre_app, uncurry_natural_left]
  congr 1

/-- **`SSet` with the Kan–Quillen structure is a simplicial model category** in the sense of the
convention `SimplicialModelData`. -/
noncomputable def sSetSimplicialModelData : SimplicialModelData SSet.{u} where
  factCof := KanQuillen.hasFunctorialFactorization_cofibrations_trivialFibrations
    |>.nonempty_functorialFactorizationData.some
  factTrivCof := KanQuillen.hasFunctorialFactorization_trivialCofibrations_fibrations
    |>.nonempty_functorialFactorizationData.some
  tensor := curriedTensor SSet.{u}
  cotensor := MonoidalClosed.internalHom
  tensorEquiv A B K := (ihom.adjunction A).homEquiv K B
  tensorEquiv_naturality_K A B K K' k f := (ihom.adjunction A).homEquiv_naturality_left k f
  tensorEquiv_naturality_B A B B' K g f := by
    rw [sHomFunctor_obj_map]
    exact (ihom.adjunction A).homEquiv_naturality_right f g
  tensorEquiv_naturality_A B K a f := by
    rw [sHomFunctor_map_app]
    exact (curry_pre_app a f).symm
  cotensorEquiv A B K := sSetCotensorEquiv A B K
  cotensorEquiv_naturality_K A B K K' k f := sSetCotensorEquiv_naturality_K A B k f
  cotensorEquiv_naturality_B A B B' K g f := by
    rw [sHomFunctor_obj_map]
    exact sSetCotensorEquiv_naturality_B A K g f
  cotensorEquiv_naturality_A B K a f := by
    rw [sHomFunctor_map_app]
    exact sSetCotensorEquiv_naturality_A B K a f
  tensorAssoc A K L := (α_ A K L).symm
  tensorUnit A := ρ_ A
  tensorAssoc_naturality a K L := by
    simp
  tensorUnit_naturality a := by
    simp
  sm7 i p _ _ sq := sm7_sSet i p sq

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
