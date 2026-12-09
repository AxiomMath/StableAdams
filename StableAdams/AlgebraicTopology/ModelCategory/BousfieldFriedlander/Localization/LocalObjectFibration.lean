module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ArrowCategory
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Old fibrations between `Q`-local objects are `Q`-fibrations

In the
setting `PuncturedCellRetraction.QLocalData` (a left and right proper model
category with chosen factorizations, `Q`, `η`):

`fibQ_of_fibration_of_local`: assuming (A4), an old fibration `f : X ⟶ Y` with `η_X`, `η_Y`
old weak equivalences is a `Q`-fibration.  No (A5) or (A6) is used.

Proof: in the proper arrow model (`PointedSimplicialSetModel.ArrowModel.modelCategory`)
the square `d : i ⟶ f` factors in the homotopy category through `Q i`
(`L d = L η_i ≫ L (Q d) ≫ (L η_f)⁻¹`); the rectification theorem `ProperModelDerivedPullback.exists_rectification`
gives `i ⟶ h ⟶ f` (arrow cofibration, arrow fibration) and a zigzag of componentwise weak squares
from `Q i` to `h`; `h` is old weak (`weak_of_zigzag`) and an old cofibration, so it lifts against
`f`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An old weak arrow stays old weak across a componentwise weak square, in either direction. -/
lemma hom_weak_iff_of_square {x y : Arrow C} (w : x ⟶ y) (h0 : weakEquivalences C w.left)
    (h1 : weakEquivalences C w.right) : weakEquivalences C x.hom ↔ weakEquivalences C y.hom := by
  have hw : w.left ≫ y.hom = x.hom ≫ w.right := w.w
  constructor
  · intro hx
    have : weakEquivalences C (w.left ≫ y.hom) := hw ▸ (weakEquivalences C).comp_mem _ _ hx h1
    exact (weakEquivalences C).of_precomp _ _ h0 this
  · intro hy
    have : weakEquivalences C (x.hom ≫ w.right) := hw ▸ (weakEquivalences C).comp_mem _ _ h0 hy
    exact (weakEquivalences C).of_postcomp _ _ h1 this

section

attribute [local instance] ArrowModel.modelCategory

/-- Old weakness of the arrow is transported along a zigzag of componentwise weak squares. -/
lemma weak_of_zigzag : ∀ {x z : FiniteArrow C}, WeakZigzag x z →
    weakEquivalences C (Arrow.hom x) → weakEquivalences C (Arrow.hom z)
  | _, _, WeakZigzag.refl _, h => h
  | _, _, WeakZigzag.fwd w hw z, h =>
    weak_of_zigzag z ((hom_weak_iff_of_square (C := C) w hw.1 hw.2).1 h)
  | _, _, WeakZigzag.bwd w hw z, h =>
    weak_of_zigzag z ((hom_weak_iff_of_square (C := C) w hw.1 hw.2).2 h)

end

variable [IsLeftProper C] [IsRightProper C]

/-- **Old fibrations between `Q`-local objects are `Q`-fibrations** (assuming (A4); no (A5) or
(A6)). -/
theorem fibQ_of_fibration_of_local (D : QLocalData C) (_h4 : D.A4) {X Y : C} (f : X ⟶ Y)
    (hf : fibrations C f) (hX : weakEquivalences C (D.η.app X))
    (hY : weakEquivalences C (D.η.app Y)) : D.FibQ f := by
  intro A B i hi
  obtain ⟨hic, hiQ⟩ := hi
  refine ⟨fun {d₀ d₁} sq => ?_⟩
  let _ : ModelCategory (FiniteArrow C) := ArrowModel.modelCategory
  have : IsLeftProper (FiniteArrow C) := ArrowModel.isLeftProper
  have : IsRightProper (FiniteArrow C) := ArrowModel.isRightProper
  let L := (weakEquivalences (FiniteArrow C)).Q
  let ai : FiniteArrow C := Arrow.mk i
  let af : FiniteArrow C := Arrow.mk f
  let aQi : FiniteArrow C := Arrow.mk (D.Q.map i)
  let aQf : FiniteArrow C := Arrow.mk (D.Q.map f)
  let d : ai ⟶ af := Arrow.homMk d₀ d₁ sq.w
  let ηi : ai ⟶ aQi := Arrow.homMk (D.η.app A) (D.η.app B) (D.η.naturality i).symm
  let ηf : af ⟶ aQf := Arrow.homMk (D.η.app X) (D.η.app Y) (D.η.naturality f).symm
  let Qd : aQi ⟶ aQf := Arrow.homMk (D.Q.map d₀) (D.Q.map d₁) (by
    change D.Q.map d₀ ≫ D.Q.map f = D.Q.map i ≫ D.Q.map d₁
    rw [← D.Q.map_comp, ← D.Q.map_comp, sq.w])
  have hηf : weakEquivalences (FiniteArrow C) ηf := ⟨hX, hY⟩
  have : IsIso (L.map ηf) := Localization.inverts L (weakEquivalences (FiniteArrow C)) ηf hηf
  have hnat : ηi ≫ Qd = d ≫ ηf :=
    Arrow.hom_ext _ _ (D.η.naturality d₀).symm (D.η.naturality d₁).symm
  obtain ⟨Z, a, b, hab, ha, hb, z, -, -⟩ := ProperModelDerivedPullback.exists_rectification L d (L.map ηi)
    (L.map Qd ≫ inv (L.map ηf)) (by
      rw [← L.map_comp_assoc, hnat, L.map_comp, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id])
  -- the middle arrow `h = Z.hom` is old weak
  have hZw : weakEquivalences C (Arrow.hom Z) := weak_of_zigzag z hiQ
  -- and an old cofibration
  have hac : ArrowModel.cofA a := (HomotopicalAlgebra.cofibration_iff a).1 ha
  have hZc : cofibrations C (Arrow.hom Z) := by
    have := ArrowModel.cofibrations_cobaseChange (C := C)
    have hinr : cofibrations C (pushout.inr (Arrow.hom ai) a.left) :=
      MorphismProperty.of_isPushout (ArrowModel.isPushout_inl a).flip hic
    rw [← ArrowModel.inr_latch a]
    exact (cofibrations C).comp_mem _ _ hinr hac.2
  have : Cofibration (Arrow.hom Z) := (HomotopicalAlgebra.cofibration_iff _).2 hZc
  have : WeakEquivalence (Arrow.hom Z) := (HomotopicalAlgebra.weakEquivalence_iff _).2 hZw
  have : Fibration f := (HomotopicalAlgebra.fibration_iff _).2 hf
  have sq2 : CommSq b.left (Arrow.hom Z) f b.right := ⟨b.w⟩
  have hl : a.left ≫ b.left = d₀ := congrArg CommaMorphism.left hab
  have hr : a.right ≫ b.right = d₁ := congrArg CommaMorphism.right hab
  have haw : a.left ≫ Arrow.hom Z = i ≫ a.right := a.w
  exact ⟨⟨{ l := a.right ≫ sq2.lift
            fac_left := by
              rw [← Category.assoc, ← haw, Category.assoc, sq2.fac_left, hl]
            fac_right := by
              rw [Category.assoc, sq2.fac_right, hr] }⟩⟩

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
