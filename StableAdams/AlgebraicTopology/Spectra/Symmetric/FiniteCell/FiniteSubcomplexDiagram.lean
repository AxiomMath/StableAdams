module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FiniteSubcomplex
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Layer
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.SerialAttachment

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Support
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J I : Type} [SmallCategory J]
  (D : J ⥤ SymmetricSpectrum) (c : Cocone D) (p : I → ℕ × ℕ)
  (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ c.pt)

abbrev realize (X : Obj D c p a) :=
  Layer.obj (D.obj X.base) (fun i : X.cells => p i) X.attach

abbrev baseIn (X : Obj D c p a) : D.obj X.base ⟶ realize D c p a X :=
  pushout.inr _ _

def cellIn (X : Obj D c p a) (i : X.cells) :
    (Arrow.mk (arrI (p i))).right ⟶ realize D c p a X :=
  Sigma.ι (fun i : X.cells => Layer.target p i) i ≫ pushout.inl _ _

theorem cell_condition (X : Obj D c p a) (i : X.cells) :
    arrI (p i) ≫ cellIn D c p a X i = X.attach i ≫ baseIn D c p a X := by
  have h := congrArg (fun f => Sigma.ι (fun i : X.cells => Layer.source p i) i ≫ f)
    (pushout.condition (f := Layer.sumArrow (fun i : X.cells => p i))
      (g := Layer.sumAttach (D.obj X.base) (fun i : X.cells => p i) X.attach))
  simp only [Layer.sumArrow, Layer.sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc_assoc] at h
  exact h

theorem realize_hom_ext {X : Obj D c p a} {Z : SymmetricSpectrum}
    {f g : realize D c p a X ⟶ Z}
    (hb : baseIn D c p a X ≫ f = baseIn D c p a X ≫ g)
    (hi : ∀ i, cellIn D c p a X i ≫ f = cellIn D c p a X i ≫ g) : f = g := by
  apply pushout.hom_ext
  · apply Sigma.hom_ext
    intro i
    exact (Category.assoc _ _ _).symm.trans ((hi i).trans (Category.assoc _ _ _))
  · exact hb

def realizeMap {X Y : Obj D c p a} (f : X ⟶ Y) :
    realize D c p a X ⟶ realize D c p a Y :=
  pushout.desc
    (Sigma.desc (fun i : X.cells => cellIn D c p a Y ⟨i, f.cells i.property⟩))
    (D.map f.base ≫ baseIn D c p a Y) (by
      apply Sigma.hom_ext
      intro i
      simp only [Layer.sumArrow, Layer.sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc,
        Sigma.ι_desc_assoc]
      rw [cell_condition D c p a Y ⟨i, f.cells i.property⟩,
        ← Category.assoc, f.comm])

@[simp, reassoc] theorem baseIn_map {X Y : Obj D c p a} (f : X ⟶ Y) :
    baseIn D c p a X ≫ realizeMap D c p a f = D.map f.base ≫ baseIn D c p a Y :=
  pushout.inr_desc _ _ _

@[simp, reassoc] theorem cellIn_map {X Y : Obj D c p a} (f : X ⟶ Y) (i : X.cells) :
    cellIn D c p a X i ≫ realizeMap D c p a f =
      cellIn D c p a Y ⟨i, f.cells i.property⟩ := by
  simp only [cellIn, realizeMap, Category.assoc, pushout.inl_desc, Sigma.ι_desc]

def diagram : Obj D c p a ⥤ SymmetricSpectrum where
  obj := realize D c p a
  map := realizeMap D c p a
  map_id X := by
    apply realize_hom_ext D c p a
    · simp only [baseIn_map, Category.comp_id]
      change D.map (𝟙 X.base) ≫ _ = _
      simp
    · intro i
      simp only [cellIn_map, Category.comp_id]
  map_comp f g := by
    apply realize_hom_ext D c p a
    · simp only [baseIn_map, baseIn_map_assoc]
      change D.map (f.base ≫ g.base) ≫ _ = _
      simp only [D.map_comp, Category.assoc]
    · intro i
      rw [cellIn_map D c p a (f ≫ g) i, cellIn_map_assoc D c p a f i,
        cellIn_map D c p a g ⟨i, f.cells i.property⟩]

abbrev fullBase : c.pt ⟶ Layer.obj c.pt p a := pushout.inr _ _
def fullCell (i : I) : (Arrow.mk (arrI (p i))).right ⟶ Layer.obj c.pt p a :=
  Sigma.ι (Layer.target p) i ≫ pushout.inl _ _

theorem full_condition (i : I) :
    arrI (p i) ≫ fullCell D c p a i = a i ≫ fullBase D c p a := by
  have h := congrArg (fun f => Sigma.ι (Layer.source p) i ≫ f)
    (pushout.condition (f := Layer.sumArrow p) (g := Layer.sumAttach c.pt p a))
  simp only [Layer.sumArrow, Layer.sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc_assoc] at h
  exact h

def toFull (X : Obj D c p a) : realize D c p a X ⟶ Layer.obj c.pt p a :=
  pushout.desc (Sigma.desc (fun i : X.cells => fullCell D c p a i))
    (c.ι.app X.base ≫ fullBase D c p a) (by
      apply Sigma.hom_ext
      intro i
      simp only [Layer.sumArrow, Layer.sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc,
        Sigma.ι_desc_assoc]
      rw [full_condition, ← Category.assoc, X.over])

@[simp, reassoc] theorem baseIn_toFull (X : Obj D c p a) :
    baseIn D c p a X ≫ toFull D c p a X = c.ι.app X.base ≫ fullBase D c p a :=
  pushout.inr_desc _ _ _

@[simp, reassoc] theorem cellIn_toFull (X : Obj D c p a) (i : X.cells) :
    cellIn D c p a X i ≫ toFull D c p a X = fullCell D c p a i := by
  simp only [cellIn, toFull, Category.assoc, pushout.inl_desc, Sigma.ι_desc]

def cocone : Cocone (diagram D c p a) where
  pt := Layer.obj c.pt p a
  ι :=
    { app := toFull D c p a
      naturality := fun X Y f => by
        change realizeMap D c p a f ≫ toFull D c p a Y = toFull D c p a X ≫ 𝟙 _
        rw [Category.comp_id]
        apply realize_hom_ext D c p a
        · simp only [baseIn_map_assoc, baseIn_toFull, c.w_assoc]
        · intro i
          rw [cellIn_map_assoc D c p a f i, cellIn_toFull, cellIn_toFull] }

theorem diagram_finite (hD : ∀ j, Nonempty (FiniteStage (D.obj j))) (X : Obj D c p a) :
    Nonempty (FiniteStage ((diagram D c p a).obj X)) :=
  Serial.layer_finite _ _ _ (Classical.choice (hD X.base))

end
end Support
end StableAdams.FiniteCellSpectra
