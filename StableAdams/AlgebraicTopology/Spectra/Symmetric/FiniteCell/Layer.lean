module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Layer
noncomputable section

variable {I : Type} (E : SymmetricSpectrum) (p : I → ℕ × ℕ)
  (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E)

abbrev source (i : I) : SymmetricSpectrum := (Arrow.mk (arrI (p i))).left
abbrev target (i : I) : SymmetricSpectrum := (Arrow.mk (arrI (p i))).right

def sumArrow : (∐ source p) ⟶ ∐ target p := Limits.Sigma.map (fun i => arrI (p i))
def sumAttach : (∐ source p) ⟶ E := Sigma.desc a

abbrev obj : SymmetricSpectrum := pushout (sumArrow p) (sumAttach E p a)
abbrev under : Under E := Under.mk (pushout.inr (sumArrow p) (sumAttach E p a))

abbrev cell (i : I) : Under E := Under.mk (pushout.inr (arrI (p i)) (a i))

def cellMap (i : I) : cell E p a i ⟶ under E p a :=
  Under.homMk
    (pushout.desc (Sigma.ι (target p) i ≫ pushout.inl (sumArrow p) (sumAttach E p a))
      (pushout.inr (sumArrow p) (sumAttach E p a)) (by
        have h := congrArg (fun f => Sigma.ι (source p) i ≫ f)
          (pushout.condition (f := sumArrow p) (g := sumAttach E p a))
        simp only [sumArrow, sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc_assoc] at h
        exact h))
    (by exact pushout.inr_desc _ _ _)

def cofan : Cofan (cell E p a) := Cofan.mk (under E p a) (cellMap E p a)

def desc (s : Cofan (cell E p a)) : under E p a ⟶ s.pt :=
  Under.homMk
    (pushout.desc
      (Sigma.desc (fun i => pushout.inl (arrI (p i)) (a i) ≫ (s.ι.app ⟨i⟩).right))
      s.pt.hom (by
        apply Sigma.hom_ext
        intro i
        simp only [sumArrow, sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc_assoc,
          Sigma.ι_desc]
        erw [← Category.assoc, pushout.condition, Category.assoc]
        exact congrArg (fun f => a i ≫ f) (Under.w (s.ι.app ⟨i⟩))))
    (by exact pushout.inr_desc _ _ _)

set_option backward.isDefEq.respectTransparency false in
theorem cellMap_desc (s : Cofan (cell E p a)) (i : I) :
    cellMap E p a i ≫ desc E p a s = s.ι.app ⟨i⟩ := by
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · simp only [Under.comp_right, cellMap, desc, Under.homMk_right, pushout.inl_desc_assoc,
      pushout.inl_desc, Sigma.ι_desc, Category.assoc]
  · simp only [Under.comp_right, cellMap, desc, Under.homMk_right, pushout.inr_desc_assoc,
      pushout.inr_desc]
    exact (Under.w (s.ι.app ⟨i⟩)).symm

set_option backward.isDefEq.respectTransparency false in
def isColimit : IsColimit (cofan E p a) where
  desc := desc E p a
  fac s i := cellMap_desc E p a s i.as
  uniq s m hm := by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext
    · apply Sigma.hom_ext
      intro i
      have h := congrArg (fun f => pushout.inl (arrI (p i)) (a i) ≫ f.right) (hm ⟨i⟩)
      simp only [cofan, Cofan.mk_ι_app, Under.comp_right, cellMap, desc, Under.homMk_right,
        pushout.inl_desc_assoc, pushout.inl_desc, Sigma.ι_desc, Category.assoc] at h ⊢
      exact h
    · exact (Under.w m).trans (by simp only [desc, Under.homMk_right, pushout.inr_desc])

end
end Layer
end StableAdams.FiniteCellSpectra
