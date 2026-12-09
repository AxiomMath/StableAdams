module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FlattenedColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FiniteSubcomplexColimit
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
noncomputable section
set_option backward.isDefEq.respectTransparency false

structure Presentation (E : SymmetricSpectrum) where
  index : Type
  category : SmallCategory index
  filtered : IsFiltered index
  diagram : index ⥤ SymmetricSpectrum
  incl : diagram ⟶ (Functor.const index).obj E
  isColimit : IsColimit (Cocone.mk E incl)
  finite : ∀ j, Nonempty (FiniteStage (diagram.obj j))

attribute [instance] Presentation.category Presentation.filtered

namespace Presentation

def ofFinite {E : SymmetricSpectrum} (hE : FiniteStage E) : Presentation E where
  index := Discrete PUnit
  category := inferInstance
  filtered := inferInstance
  diagram := (Functor.const (Discrete PUnit)).obj E
  incl := 𝟙 _
  isColimit :=
    { desc := fun s => s.ι.app ⟨PUnit.unit⟩
      fac := fun s j => by cases j; simp
      uniq := fun s m hm => by simpa using hm ⟨PUnit.unit⟩ }
  finite := fun _ => ⟨hE⟩

abbrev cocone {E : SymmetricSpectrum} (h : Presentation E) : Cocone h.diagram :=
  Cocone.mk E h.incl

def ofIso {E F : SymmetricSpectrum} (h : Presentation E) (e : E ≅ F) : Presentation F where
  index := h.index
  category := h.category
  filtered := h.filtered
  diagram := h.diagram
  incl := h.incl ≫ (Functor.const _).map e.hom
  isColimit := IsColimit.ofIsoColimit h.isColimit (Cocone.extendIso h.cocone e)
  finite := h.finite

def attach {E : SymmetricSpectrum} (h : Presentation E) {I : Type} (p : I → ℕ × ℕ)
    (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E) :
    Presentation (Layer.obj E p a) where
  index := Support.Obj h.diagram h.cocone p a
  category := inferInstance
  filtered := Support.isFiltered h.diagram h.cocone p a h.isColimit
  diagram := Support.diagram h.diagram h.cocone p a
  incl := (Support.cocone h.diagram h.cocone p a).ι
  isColimit := Support.isColimit h.diagram h.cocone p a h.isColimit
  finite := Support.diagram_finite h.diagram h.cocone p a h.finite

def filteredColimit {J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ SymmetricSpectrum) (c : Cocone D) (hc : IsColimit c)
    (h : ∀ j, Presentation (D.obj j)) : Presentation c.pt where
  index := Flatten.Obj D c (fun j => (h j).index) (fun j => (h j).diagram)
    (fun j => (h j).incl)
  category := inferInstance
  filtered := Flatten.isFiltered D c _ _ _ hc (fun j => (h j).isColimit)
    (fun j => (h j).finite)
  diagram := Flatten.diagram D c (fun j => (h j).index) (fun j => (h j).diagram)
    (fun j => (h j).incl)
  incl := (Flatten.cocone D c (fun j => (h j).index) (fun j => (h j).diagram)
    (fun j => (h j).incl)).ι
  isColimit := Flatten.isColimit D c _ _ _ hc (fun j => (h j).isColimit)
    (fun j => (h j).finite)
  finite := fun X => (h X.outer).finite X.inner

end Presentation
end
end StableAdams.FiniteCellSpectra
