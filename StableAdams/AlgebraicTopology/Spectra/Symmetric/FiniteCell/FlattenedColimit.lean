module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FlattenedDiagram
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

variable {J : Type} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ SymmetricSpectrum) (c : Cocone D)
  (K : J → Type) [∀ j, SmallCategory (K j)] [∀ j, IsFiltered (K j)]
  (V : ∀ j, K j ⥤ SymmetricSpectrum)
  (ι : ∀ j, V j ⟶ (Functor.const (K j)).obj (D.obj j))
  (hc : IsColimit c) (hι : ∀ j, IsColimit (innerCocone D K V ι j))
  (hV : ∀ j k, Nonempty (FiniteStage ((V j).obj k)))
  (s : Cocone (diagram D c K V ι))

def stageCocone (j : J) : Cocone (V j) where
  pt := s.pt
  ι :=
    { app := fun k => s.ι.app ⟨j, k⟩
      naturality := fun k l u => by
        change (V j).map u ≫ s.ι.app ⟨j, l⟩ = s.ι.app ⟨j, k⟩ ≫ 𝟙 _
        rw [Category.comp_id]
        exact s.w (innerMap D c K V ι j u) }

def stageDesc (j : J) : D.obj j ⟶ s.pt := (hι j).desc (stageCocone D c K V ι s j)

omit [IsFiltered J] [∀ j, IsFiltered (K j)] in
theorem stageDesc_fac (j : J) (k : K j) :
    (ι j).app k ≫ stageDesc D c K V ι hι s j = s.ι.app ⟨j, k⟩ :=
  (hι j).fac _ k

def baseCocone : Cocone D where
  pt := s.pt
  ι :=
    { app := stageDesc D c K V ι hι s
      naturality := fun j l u => by
        change D.map u ≫ stageDesc D c K V ι hι s l =
          stageDesc D c K V ι hι s j ≫ 𝟙 _
        rw [Category.comp_id]
        apply (hι j).hom_ext
        intro k
        obtain ⟨m, b, hb⟩ := lift_to_inner D c K V ι hι hV ⟨j, k⟩ l
          ((ι j).app k ≫ D.map u)
        let f : (⟨j, k⟩ : Obj D c K V ι) ⟶ ⟨l, m⟩ :=
          Over.homMk b (by
            change b ≫ (ι l).app m ≫ c.ι.app l = (ι j).app k ≫ c.ι.app j
            rw [← Category.assoc, hb, Category.assoc, c.w])
        change (ι j).app k ≫ D.map u ≫ stageDesc D c K V ι hι s l =
          (ι j).app k ≫ stageDesc D c K V ι hι s j
        calc
          _ = b ≫ (ι l).app m ≫ stageDesc D c K V ι hι s l := by rw [← Category.assoc, ← hb, Category.assoc]
          _ = b ≫ s.ι.app ⟨l, m⟩ := by rw [stageDesc_fac]
          _ = s.ι.app ⟨j, k⟩ := s.w f
          _ = _ := (stageDesc_fac D c K V ι hι s j k).symm }

def desc : c.pt ⟶ s.pt := hc.desc (baseCocone D c K V ι hι hV s)

omit [IsFiltered J] in
theorem desc_fac (X : Obj D c K V ι) :
    toTarget D c K V ι X ≫ desc D c K V ι hc hι hV s = s.ι.app X := by
  change ((ι X.outer).app X.inner ≫ c.ι.app X.outer) ≫
    hc.desc (baseCocone D c K V ι hι hV s) = _
  rw [Category.assoc, hc.fac]
  exact stageDesc_fac D c K V ι hι s X.outer X.inner

def isColimit : IsColimit (cocone D c K V ι) where
  desc := desc D c K V ι hc hι hV
  fac s X := desc_fac D c K V ι hc hι hV s X
  uniq s m hm := by
    apply hc.hom_ext
    intro j
    apply (hι j).hom_ext
    intro k
    change (ι j).app k ≫ c.ι.app j ≫ m =
      (ι j).app k ≫ c.ι.app j ≫ desc D c K V ι hc hι hV s
    rw [← Category.assoc, ← Category.assoc]
    exact (hm ⟨j, k⟩).trans (desc_fac D c K V ι hc hι hV s ⟨j, k⟩).symm

end
end Flatten
end StableAdams.FiniteCellSpectra
