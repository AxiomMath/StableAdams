module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.AttachingMapEventuallyEq

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Support
noncomputable section

variable {J I : Type} [SmallCategory J]
  (D : J ⥤ SymmetricSpectrum) (c : Cocone D) (p : I → ℕ × ℕ)
  (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ c.pt)

structure Obj where
  base : J
  cells : Finset I
  attach : ∀ i : cells, (Arrow.mk (arrI (p i))).left ⟶ D.obj base
  over : ∀ i : cells, attach i ≫ c.ι.app base = a i

structure Hom (X Y : Obj D c p a) where
  base : X.base ⟶ Y.base
  cells : X.cells ⊆ Y.cells
  comm : ∀ i : X.cells, X.attach i ≫ D.map base = Y.attach ⟨i, cells i.property⟩

@[ext] theorem Hom.ext {X Y : Obj D c p a} (f g : Hom D c p a X Y)
    (h : f.base = g.base) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (Obj D c p a) where
  Hom := Hom D c p a
  id X :=
    { base := 𝟙 X.base
      cells := Finset.Subset.refl _
      comm := fun i => by simp }
  comp f g :=
    { base := f.base ≫ g.base
      cells := f.cells.trans g.cells
      comm := fun i => by rw [D.map_comp, ← Category.assoc, f.comm, g.comm] }
  id_comp f := Hom.ext _ _ _ _ _ _ (Category.id_comp _)
  comp_id f := Hom.ext _ _ _ _ _ _ (Category.comp_id _)
  assoc f g h := Hom.ext _ _ _ _ _ _ (Category.assoc _ _ _)

abbrev along (X : Obj D c p a) {k : J} (u : X.base ⟶ k) : Obj D c p a :=
  { base := k
    cells := X.cells
    attach := fun i => X.attach i ≫ D.map u
    over := fun i => by rw [Category.assoc, c.w]; exact X.over i }

def toAlong (X : Obj D c p a) {k : J} (u : X.base ⟶ k) : X ⟶ along D c p a X u :=
  { base := u
    cells := Finset.Subset.refl _
    comm := fun _ => rfl }

abbrev empty (j : J) : Obj D c p a :=
  { base := j
    cells := ∅
    attach := fun i => False.elim (Finset.notMem_empty _ i.property)
    over := fun i => False.elim (Finset.notMem_empty _ i.property) }

variable [IsFiltered J] (hc : IsColimit c)

include hc in
theorem cocone_same_base (X Y : Obj D c p a) (h : X.base = Y.base) :
    ∃ (Z : Obj D c p a) (_ : X ⟶ Z) (_ : Y ⟶ Z), True := by
  classical
  cases X with
  | mk j S x hx =>
    cases Y with
    | mk k T y hy =>
      dsimp at h
      subst k
      let l (i : ↥(S ∩ T)) := x ⟨i, (Finset.mem_inter.mp i.property).1⟩
      let r (i : ↥(S ∩ T)) := y ⟨i, (Finset.mem_inter.mp i.property).2⟩
      have he (i : ↥(S ∩ T)) : l i ≫ c.ι.app j = r i ≫ c.ι.app j :=
        (hx ⟨i, (Finset.mem_inter.mp i.property).1⟩).trans
          (hy ⟨i, (Finset.mem_inter.mp i.property).2⟩).symm
      obtain ⟨k, u, hu⟩ := FiniteLifts.attaching_equal_later hc
        (fun i : ↥(S ∩ T) => p i) l r he
      let z (i : ↥(S ∪ T)) : (Arrow.mk (arrI (p i))).left ⟶ D.obj k :=
        if hi : i.val ∈ S then x ⟨i, hi⟩ ≫ D.map u
        else y ⟨i, (Finset.mem_union.mp i.property).resolve_left hi⟩ ≫ D.map u
      have hz i : z i ≫ c.ι.app k = a i := by
        dsimp [z]
        split <;> rw [Category.assoc, c.w]
        · exact hx _
        · exact hy _
      let Z : Obj D c p a := ⟨k, S ∪ T, z, hz⟩
      refine ⟨Z, ?_, ?_, trivial⟩
      · refine ⟨u, Finset.subset_union_left, fun i => ?_⟩
        dsimp [Z, z]
        rw [dite_eq_left i.property]
      · refine ⟨u, Finset.subset_union_right, fun i => ?_⟩
        dsimp [Z, z]
        split
        · exact (hu ⟨i, Finset.mem_inter.mpr ⟨by assumption, i.property⟩⟩).symm
        · rfl

include hc in
theorem isFiltered : IsFiltered (Obj D c p a) where
  nonempty := by
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    exact ⟨empty D c p a j⟩
  cocone_objs X Y := by
    let k := IsFiltered.max X.base Y.base
    let u := IsFiltered.leftToMax X.base Y.base
    let v := IsFiltered.rightToMax X.base Y.base
    obtain ⟨Z, f, g, h⟩ := cocone_same_base D c p a hc
      (along D c p a X u) (along D c p a Y v) rfl
    exact ⟨Z, toAlong D c p a X u ≫ f, toAlong D c p a Y v ≫ g, trivial⟩
  cocone_maps X Y f g := by
    let u := IsFiltered.coeqHom f.base g.base
    refine ⟨along D c p a _ u, toAlong D c p a _ u, ?_⟩
    exact Hom.ext D c p a _ _ (IsFiltered.coeq_condition f.base g.base)

end
end Support
end StableAdams.FiniteCellSpectra
