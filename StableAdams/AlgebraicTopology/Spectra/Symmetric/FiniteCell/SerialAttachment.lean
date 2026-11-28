module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Layer
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Serial
noncomputable section

variable (E : SymmetricSpectrum) (u : Under E) (p : ℕ × ℕ)
  (a : (Arrow.mk (arrI p)).left ⟶ E)

abbrev next : Under E := Under.mk (u.hom ≫ pushout.inr (arrI p) (a ≫ u.hom))
abbrev cell : Under E := Under.mk (pushout.inr (arrI p) a)

def right : u ⟶ next E u p a :=
  Under.homMk (pushout.inr (arrI p) (a ≫ u.hom)) rfl

def left : cell E p a ⟶ next E u p a :=
  Under.homMk (pushout.desc (pushout.inl (arrI p) (a ≫ u.hom))
    (u.hom ≫ pushout.inr (arrI p) (a ≫ u.hom))
    (by simp only [← Category.assoc]; exact pushout.condition))
    (pushout.inr_desc _ _ _)

def binary : BinaryCofan (cell E p a) u :=
  BinaryCofan.mk (left E u p a) (right E u p a)

def binaryDesc (s : BinaryCofan (cell E p a) u) : next E u p a ⟶ s.pt :=
  Under.homMk (pushout.desc
    (pushout.inl (arrI p) a ≫ s.inl.right) s.inr.right (by
      erw [Category.assoc, Under.w, ← Category.assoc, pushout.condition, Category.assoc]
      exact congrArg (fun f => a ≫ f) (Under.w s.inl)))
    (by
      change (u.hom ≫ pushout.inr (arrI p) (a ≫ u.hom)) ≫ _ = _
      erw [Category.assoc, pushout.inr_desc]
      exact Under.w s.inr)

theorem left_desc (s : BinaryCofan (cell E p a) u) :
    left E u p a ≫ binaryDesc E u p a s = s.inl := by
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · simp only [Under.comp_right, left, binaryDesc, Under.homMk_right,
      pushout.inl_desc_assoc, pushout.inl_desc]
  · simp only [Under.comp_right, left, binaryDesc, Under.homMk_right,
      pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
    exact (Under.w s.inr).trans (Under.w s.inl).symm

theorem right_desc (s : BinaryCofan (cell E p a) u) :
    right E u p a ≫ binaryDesc E u p a s = s.inr := by
  apply Under.UnderMorphism.ext
  exact pushout.inr_desc _ _ _

def binaryIsColimit : IsColimit (binary E u p a) :=
  BinaryCofan.isColimitMk (binaryDesc E u p a) (left_desc E u p a) (right_desc E u p a)
    (fun s m hl hr => by
      apply Under.UnderMorphism.ext
      apply pushout.hom_ext
      · have h := congrArg (fun f => pushout.inl (arrI p) a ≫ f.right) hl
        simpa only [binary, BinaryCofan.mk_inl, Under.comp_right, left,
          Under.homMk_right, pushout.inl_desc_assoc, binaryDesc, pushout.inl_desc] using h
      · have h := congrArg Under.Hom.right hr
        simpa only [binary, BinaryCofan.mk_inr, Under.comp_right, right,
          Under.homMk_right, binaryDesc, pushout.inr_desc] using h)

structure FiniteCofan {I : Type} (p : I → ℕ × ℕ)
    (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E) where
  cocone : Cofan (Layer.cell E p a)
  isColimit : IsColimit cocone
  stage : FiniteStage cocone.pt.right

def finiteCofan (sE : FiniteStage E) :
    ∀ (n : ℕ) (p : Fin n → ℕ × ℕ) (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E),
      FiniteCofan E p a
| 0, p, a =>
    { cocone := Cofan.mk (Under.mk (𝟙 E)) (fun i => Fin.elim0 i)
      isColimit :=
        { desc := fun s => Under.homMk s.pt.hom (by simp)
          fac := fun s i => Fin.elim0 i.as
          uniq := fun s m hm => by
            apply Under.UnderMorphism.ext
            simpa using Under.w m }
      stage := sE }
| n + 1, p, a =>
    let t := finiteCofan sE n (fun i => p i.succ) (fun i => a i.succ)
    { cocone := extendCofan t.cocone (binary E t.cocone.pt (p 0) (a 0))
      isColimit := extendCofanIsColimit (Layer.cell E p a) t.isColimit
        (binaryIsColimit E t.cocone.pt (p 0) (a 0))
      stage := FiniteStage.cell t.stage (p 0) (a 0 ≫ t.cocone.pt.hom) }

theorem cofan_cast {I : Type} (F : I → Under E) (c : Cofan F) {i j : I} (h : i = j) :
    eqToHom (congrArg F h) ≫ c.ι.app ⟨j⟩ = c.ι.app ⟨i⟩ := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
theorem finiteStage_of_reindex {I J : Type}
    (p : I → ℕ × ℕ) (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E)
    (e : J ≃ I) (t : FiniteCofan E (fun j => p (e j)) (fun j => a (e j)))
    (c : Cofan (Layer.cell E p a)) (hc : IsColimit c) :
    Nonempty (FiniteStage c.pt.right) := by
  let l : Cofan (Layer.cell E (fun j => p (e j)) (fun j => a (e j))) :=
    Cofan.mk c.pt (fun j => c.ι.app ⟨e j⟩)
  let r : Cofan (Layer.cell E p a) :=
    Cofan.mk t.cocone.pt (fun i =>
      eqToHom (congrArg (Layer.cell E p a) (e.apply_symm_apply i).symm) ≫ t.cocone.ι.app ⟨e.symm i⟩)
  let k : t.cocone.pt ≅ c.pt :=
    { hom := t.isColimit.desc l
      inv := hc.desc r
      hom_inv_id := by
        apply t.isColimit.hom_ext
        intro j
        simp only [t.isColimit.fac_assoc, Category.comp_id,
          l, Cofan.mk_ι_app, hc.fac, r]
        cases j with
        | mk j =>
          exact cofan_cast E _ t.cocone (e.symm_apply_apply j).symm
      inv_hom_id := by
        apply hc.hom_ext
        intro i
        simp only [hc.fac_assoc, Category.comp_id, r, Cofan.mk_ι_app]
        rw [Category.assoc, t.isColimit.fac]
        simp only [l, Cofan.mk_ι_app]
        exact cofan_cast E _ c (e.apply_symm_apply i.as).symm }
  exact ⟨FiniteStage.iso t.stage ((Under.forget E).mapIso k)⟩

theorem finiteStage_of_isColimit {I : Type} [Finite I]
    (p : I → ℕ × ℕ) (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E)
    (sE : FiniteStage E) (c : Cofan (Layer.cell E p a)) (hc : IsColimit c) :
    Nonempty (FiniteStage c.pt.right) := by
  let := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let t := finiteCofan E sE (Fintype.card I) (fun i => p (e i)) (fun i => a (e i))
  exact finiteStage_of_reindex E p a e t c hc

theorem layer_finite {I : Type} [Finite I]
    (p : I → ℕ × ℕ) (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ E)
    (sE : FiniteStage E) : Nonempty (FiniteStage (Layer.obj E p a)) :=
  finiteStage_of_isColimit E p a sE (Layer.cofan E p a) (Layer.isColimit E p a)

end
end Serial
end StableAdams.FiniteCellSpectra
