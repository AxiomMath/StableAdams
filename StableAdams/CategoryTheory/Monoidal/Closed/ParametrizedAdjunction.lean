module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Parametrized adjunctions from a closed monoidal structure (generic support)

For a closed monoidal category `C` and an adjunction `L ⊣ R` with `L : D ⥤ C`:

* `tensorMapAdj₂ adj : (A, K) ↦ A ⊗ L K  ⊣₂  (A, X) ↦ R [A, X]`;
* `tensorCotAdj₂ L : (K, A) ↦ L K ⊗ A  ⊣₂  (K, X) ↦ [L K, X]`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.ParamAdj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
  {D : Type u₂} [Category.{v₂} D]

/-- `(A, K) ↦ A ⊗ L K`. -/
abbrev tensL (L : D ⥤ C) : C ⥤ D ⥤ C :=
  curriedTensor C ⋙ (Functor.whiskeringLeft D C C).obj L

/-- `(A, X) ↦ R [A, X]`. -/
abbrev mapR (R : C ⥤ D) : Cᵒᵖ ⥤ C ⥤ D :=
  internalHom ⋙ (Functor.whiskeringRight C C D).obj R

/-- **Tensor/mapping parametrized adjunction.** -/
def tensorMapAdj₂ {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) : tensL L ⊣₂ mapR R :=
  ParametrizedAdjunction.mk' (fun A => adj.comp (internalHomAdjunction₂.adj A))
    (fun {A A'} f {K X} g => by
      simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
      have h := internalHomAdjunction₂.homEquiv_naturality_one (C₂ := C) f (X₂ := L.obj K) g
      rw [ParametrizedAdjunction.homEquiv_eq, ParametrizedAdjunction.homEquiv_eq] at h
      erw [h, Adjunction.homEquiv_naturality_right]
      rfl)

/-- `(K, A) ↦ L K ⊗ A`. -/
abbrev tensLc (L : D ⥤ C) : D ⥤ C ⥤ C := L ⋙ curriedTensor C

/-- `(K, X) ↦ [L K, X]`. -/
abbrev cotR (L : D ⥤ C) : Dᵒᵖ ⥤ C ⥤ C := L.op ⋙ internalHom

/-- **Tensor/cotensor parametrized adjunction.** -/
def tensorCotAdj₂ (L : D ⥤ C) : tensLc L ⊣₂ cotR L :=
  ParametrizedAdjunction.mk' (fun K => ihom.adjunction (L.obj K))
    (fun {_ _} k {_ _} g => internalHomAdjunction₂.homEquiv_naturality_one (C₂ := C) (L.map k) g)

section braided

variable [BraidedCategory C] (L : D ⥤ C)

/-- The braiding `A ⊗ L K ≅ L K ⊗ A` as an isomorphism of bifunctors. -/
def braidIso : (tensL L).flip ≅ tensLc L :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun A => β_ A (L.obj K))
    (fun {A A'} f => BraidedCategory.braiding_naturality_left f _))
    (fun {K K'} k => by
      ext A : 2
      exact BraidedCategory.braiding_naturality_right A (L.map k))

open Limits in
/-- **Lifting `i □ j` against `p` is lifting `i` against the cotensor corner of `(j, p)`.** -/
lemma lift_cot_iff [Limits.HasPushouts C] [Limits.HasPullbacks C] {A A' X Y : C} (i : A ⟶ A')
    {K K' : D} (j : K ⟶ K') (p : X ⟶ Y) (sqC : (cotR L).PullbackObjObj j p) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (tensL L) i j).ι p ↔
      HasLiftingProperty i sqC.π := by
  let sqT := Functor.PushoutObjObj.ofHasPushout (tensL L) i j
  let sqL : (tensLc L).PushoutObjObj j i := sqT.flip.ofNatIso (braidIso L)
  rw [← (tensorCotAdj₂ L).hasLiftingProperty_iff sqL sqC]
  exact HasLiftingProperty.iff_of_arrow_iso_left
    (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sqT.ι)
      (g := CategoryTheory.Arrow.mk sqL.ι) (Iso.refl _) (((braidIso L).app K').app A')
      (Category.id_comp _)) p

end braided

end StableAdams.SectionedFibrationClassification.SymSp.ParamAdj
