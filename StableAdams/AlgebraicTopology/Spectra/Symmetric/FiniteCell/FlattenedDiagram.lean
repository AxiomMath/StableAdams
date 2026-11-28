module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Flatten
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {J : Type} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ SymmetricSpectrum) (c : Cocone D)
  (K : J → Type) [∀ j, SmallCategory (K j)] [∀ j, IsFiltered (K j)]
  (V : ∀ j, K j ⥤ SymmetricSpectrum)
  (ι : ∀ j, V j ⟶ (Functor.const (K j)).obj (D.obj j))

abbrev innerCocone (j : J) : Cocone (V j) := ⟨D.obj j, ι j⟩

structure Obj (D : J ⥤ SymmetricSpectrum) (c : Cocone D) (K : J → Type)
    [∀ j, SmallCategory (K j)] (V : ∀ j, K j ⥤ SymmetricSpectrum)
    (ι : ∀ j, V j ⟶ (Functor.const (K j)).obj (D.obj j)) where
  outer : J
  inner : K outer

abbrev value (X : Obj D c K V ι) : SymmetricSpectrum := (V X.outer).obj X.inner
abbrev toBase (X : Obj D c K V ι) : value D c K V ι X ⟶ D.obj X.outer := (ι X.outer).app X.inner
abbrev toTarget (X : Obj D c K V ι) : value D c K V ι X ⟶ c.pt := toBase D c K V ι X ≫ c.ι.app X.outer
abbrev over (X : Obj D c K V ι) : Over c.pt := Over.mk (toTarget D c K V ι X)

instance : Category (Obj D c K V ι) where
  Hom X Y := over D c K V ι X ⟶ over D c K V ι Y
  id X := 𝟙 (over D c K V ι X)
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

def diagram : Obj D c K V ι ⥤ SymmetricSpectrum where
  obj := value D c K V ι
  map f := f.left

def cocone : Cocone (diagram D c K V ι) where
  pt := c.pt
  ι :=
    { app := toTarget D c K V ι
      naturality := fun _ _ f => by
        change f.left ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact Over.w f }

def innerMap (j : J) {k l : K j} (u : k ⟶ l) :
    (⟨j, k⟩ : Obj D c K V ι) ⟶ ⟨j, l⟩ :=
  Over.homMk ((V j).map u) (by
    change (V j).map u ≫ (ι j).app l ≫ c.ι.app j = (ι j).app k ≫ c.ι.app j
    rw [← Category.assoc, (innerCocone D K V ι j).w])

variable (hc : IsColimit c) (hι : ∀ j, IsColimit (innerCocone D K V ι j))
  (hV : ∀ j k, Nonempty (FiniteStage ((V j).obj k)))

omit [IsFiltered J] [∀ j, IsFiltered (K j)] in
include hV in
theorem value_fp (X : Obj D c K V ι) : IsFinitelyPresentable.{0} (value D c K V ι X) :=
  (Classical.choice (hV X.outer X.inner)).isFinitelyPresentable

omit [IsFiltered J] in
include hι hV in
theorem lift_to_inner (X : Obj D c K V ι) (j : J) (f : value D c K V ι X ⟶ D.obj j) :
    ∃ (k : K j) (g : value D c K V ι X ⟶ (V j).obj k), g ≫ (ι j).app k = f :=
  (Classical.choice (hV X.outer X.inner)).factor (hι j) f

include hc hι hV in
theorem isFiltered : @IsFiltered (Obj D c K V ι) (inferInstance : Category (Obj D c K V ι)) where
  nonempty := by
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    obtain ⟨k⟩ := IsFiltered.nonempty (C := K j)
    exact ⟨⟨j, k⟩⟩
  cocone_objs X Y := by
    let j := IsFiltered.max X.outer Y.outer
    let u := IsFiltered.leftToMax X.outer Y.outer
    let v := IsFiltered.rightToMax X.outer Y.outer
    obtain ⟨k, f, hf⟩ := lift_to_inner D c K V ι hι hV X j (toBase D c K V ι X ≫ D.map u)
    obtain ⟨l, g, hg⟩ := lift_to_inner D c K V ι hι hV Y j (toBase D c K V ι Y ≫ D.map v)
    let m := IsFiltered.max k l
    let b := IsFiltered.leftToMax k l
    let d := IsFiltered.rightToMax k l
    refine ⟨⟨j, m⟩, Over.homMk (f ≫ (V j).map b) ?_,
      Over.homMk (g ≫ (V j).map d) ?_, trivial⟩
    · change (f ≫ (V j).map b) ≫ (ι j).app m ≫ c.ι.app j = _
      rw [Category.assoc, ← Category.assoc ((V j).map b),
        (innerCocone D K V ι j).w, ← Category.assoc, hf, Category.assoc, c.w]
      rfl
    · change (g ≫ (V j).map d) ≫ (ι j).app m ≫ c.ι.app j = _
      rw [Category.assoc, ← Category.assoc ((V j).map d),
        (innerCocone D K V ι j).w, ← Category.assoc, hg, Category.assoc, c.w]
      rfl
  cocone_maps X Y f g := by
    have : IsFinitelyPresentable.{0} (over D c K V ι X).left := value_fp D c K V ι hV X
    let : IsCardinalFiltered J Cardinal.aleph0.{0} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    have he : (f.left ≫ toBase D c K V ι Y) ≫ c.ι.app Y.outer =
        (g.left ≫ toBase D c K V ι Y) ≫ c.ι.app Y.outer := by
      have H := (Over.w f).trans (Over.w g).symm
      change f.left ≫ toBase D c K V ι Y ≫ c.ι.app Y.outer =
        g.left ≫ toBase D c K V ι Y ≫ c.ι.app Y.outer at H
      simpa only [Category.assoc] using H
    obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
      Cardinal.aleph0 hc (f.left ≫ toBase D c K V ι Y) (g.left ≫ toBase D c K V ι Y) he
    obtain ⟨k, b, hb⟩ := lift_to_inner D c K V ι hι hV Y j
      (toBase D c K V ι Y ≫ D.map u)
    have he' : (f.left ≫ b) ≫ (ι j).app k = (g.left ≫ b) ≫ (ι j).app k := by
      simpa only [Category.assoc, hb] using hu
    let : IsCardinalFiltered (K j) Cardinal.aleph0.{0} :=
      (isCardinalFiltered_aleph0_iff (K j)).2 inferInstance
    obtain ⟨l, v, hv⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
      Cardinal.aleph0 (hι j) (f.left ≫ b) (g.left ≫ b) he'
    refine ⟨⟨j, l⟩, Over.homMk (b ≫ (V j).map v) ?_, ?_⟩
    · change (b ≫ (V j).map v) ≫ (ι j).app l ≫ c.ι.app j = _
      rw [Category.assoc, ← Category.assoc ((V j).map v),
        (innerCocone D K V ι j).w, ← Category.assoc, hb, Category.assoc, c.w]
      rfl
    · apply Over.OverMorphism.ext
      exact hv

end
end Flatten
end StableAdams.FiniteCellSpectra
