module

public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Section
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeletal simplicial sets are the local objects for truncation isomorphisms

Call `f : A ⟶ B` an `N`-truncation isomorphism (`TrIso N f`) if `tr N f` is an isomorphism.

* **`isCoskeletal_iff_local`**: `Y` is `N`-coskeletal iff for every `N`-truncation isomorphism
  `f`, precomposition `(B ⟶ Y) → (A ⟶ Y)` is bijective.
* **`isCoskeletal_ihom`**: if `Y` is `N`-coskeletal, so is the internal hom `ihom A Y`, for every
  simplicial set `A`. This holds because `A ◁ f` is an `N`-truncation isomorphism with `f`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace CoskTest

variable {N : ℕ}

variable (N) in
/-- An `N`-truncation isomorphism. -/
def TrIso {A B : SSet.{u}} (f : A ⟶ B) : Prop := IsIso ((SimplicialObject.truncation N).map f)

/-- `N`-local objects: precomposition with every `N`-truncation isomorphism is bijective. -/
def IsLocalN (N : ℕ) (Y : SSet.{u}) : Prop :=
  ∀ {A B : SSet.{u}} (f : A ⟶ B), TrIso N f → Function.Bijective (fun g : B ⟶ Y => f ≫ g)

/-- Coskeleta are local. -/
lemma isLocalN_cosk (V : SSet.Truncated.{u} N) : IsLocalN N ((coskT N).obj V) := by
  intro A B f hf
  haveI : IsIso ((SimplicialObject.truncation N).map f) := hf
  have hc : (fun g : B ⟶ (coskT N).obj V => f ≫ g) =
      (adj N).homEquiv A V ∘ (fun h => (SimplicialObject.truncation N).map f ≫ h) ∘
        ((adj N).homEquiv B V).symm := by
    funext g
    simp [Adjunction.homEquiv_naturality_left]
  rw [hc]
  refine ((adj N).homEquiv A V).bijective.comp (Function.Bijective.comp ?_
    ((adj N).homEquiv B V).symm.bijective)
  exact Function.bijective_iff_has_inverse.2
    ⟨fun h => inv ((SimplicialObject.truncation N).map f) ≫ h, fun h => by simp, fun h => by simp⟩

lemma isLocalN_of_iso {Y Y' : SSet.{u}} (e : Y ≅ Y') (h : IsLocalN N Y) : IsLocalN N Y' := by
  intro A B f hf
  have hc : (fun g : B ⟶ Y' => f ≫ g) =
      (fun g => g ≫ e.hom) ∘ (fun g : B ⟶ Y => f ≫ g) ∘ (fun g => g ≫ e.inv) := by
    funext g; simp
  rw [hc]
  refine Function.Bijective.comp ?_ ((h f hf).comp ?_)
  · exact Function.bijective_iff_has_inverse.2 ⟨fun g => g ≫ e.inv, fun g => by simp, fun g => by simp⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨fun g => g ≫ e.hom, fun g => by simp, fun g => by simp⟩

/-- The unit `Y ⟶ cosk N (tr N Y)` is an `N`-truncation isomorphism. -/
lemma trIso_unit (Y : SSet.{u}) : TrIso N ((adj N).unit.app Y) := isIso_tr_unitC (n := N) Y

/-- **Coskeletal ⟺ local for truncation isomorphisms.** -/
theorem isCoskeletal_iff_local (Y : SSet.{u}) :
    SimplicialObject.IsCoskeletal Y N ↔ IsLocalN N Y := by
  constructor
  · intro h
    exact isLocalN_of_iso (SimplicialObject.isoCoskOfIsCoskeletal Y N).symm (isLocalN_cosk _)
  · intro h
    rw [SimplicialObject.isCoskeletal_iff_isIso]
    let η := (adj N).unit.app Y
    obtain ⟨r, hr⟩ := (h η (trIso_unit Y)).2 (𝟙 Y)
    replace hr : η ≫ r = 𝟙 Y := hr
    have hC := isLocalN_cosk (N := N) ((SimplicialObject.truncation N).obj Y) η (trIso_unit Y)
    have h2 : r ≫ η = 𝟙 _ := hC.1 (by
      show η ≫ (r ≫ η) = η ≫ 𝟙 _
      rw [← Category.assoc, hr]
      simp)
    exact ⟨⟨r, hr, h2⟩⟩

/-- Whiskering preserves truncation isomorphisms. -/
lemma trIso_whiskerLeft (A : SSet.{u}) {B C : SSet.{u}} (f : B ⟶ C) (hf : TrIso N f) :
    TrIso N (A ◁ f) := by
  unfold TrIso at hf ⊢
  suffices h : ∀ c, IsIso (((SimplicialObject.truncation N).map (A ◁ f)).app c) from
    NatIso.isIso_of_isIso_app _
  intro c
  have hc : IsIso (((SimplicialObject.truncation N).map f).app c) := inferInstance
  rw [isIso_iff_bijective] at hc ⊢
  obtain ⟨hi, hs⟩ := hc
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h12 := Prod.ext_iff.1 hxy
    exact Prod.ext h12.1 (hi h12.2)
  · obtain ⟨b, hb⟩ := hs y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

/-- **Internal homs into coskeletal simplicial sets are coskeletal.** -/
theorem isCoskeletal_ihom (A Y : SSet.{u}) [SimplicialObject.IsCoskeletal Y N] :
    SimplicialObject.IsCoskeletal ((ihom A).obj Y) N := by
  rw [isCoskeletal_iff_local]
  have hY : IsLocalN N Y := (isCoskeletal_iff_local Y).1 inferInstance
  intro B C f hf
  have hc : (fun g : C ⟶ (ihom A).obj Y => f ≫ g) =
      (ihom.adjunction A).homEquiv B Y ∘ (fun g => (A ◁ f) ≫ g) ∘
        ((ihom.adjunction A).homEquiv C Y).symm := by
    funext g
    simp only [Function.comp_apply]
    rw [show A ◁ f = (tensorLeft A).map f from rfl, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply]
  rw [hc]
  exact ((ihom.adjunction A).homEquiv B Y).bijective.comp
    ((hY _ (trIso_whiskerLeft A f hf)).comp ((ihom.adjunction A).homEquiv C Y).symm.bijective)

end CoskTest

end StableAdams.EtaleHomotopyType
