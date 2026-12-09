module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

universe v u

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]

def unaryFibreArrow {A B : SObj C 1} (f : (fib1 (C := C)).obj A ⟶ (fib1 (C := C)).obj B) :
    A ⟶ B := by
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact f

@[simp]
theorem unaryFibreArrow_read {A B : SObj C 1}
    (f : (fib1 (C := C)).obj A ⟶ (fib1 (C := C)).obj B) :
    (fib1 (C := C)).map (unaryFibreArrow f) = f := rfl

theorem unaryFibreArrow_injective {A B : SObj C 1} {g h : A ⟶ B}
    (e : (fib1 (C := C)).map g = (fib1 (C := C)).map h) : g = h := by
  apply SObj.hom_ext
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact e

def unaryFibreIso {A B : SObj C 1}
    (i : (fib1 (C := C)).obj A ≅ (fib1 (C := C)).obj B) : A ≅ B where
  hom := unaryFibreArrow i.hom
  inv := unaryFibreArrow i.inv
  hom_inv_id := unaryFibreArrow_injective i.hom_inv_id
  inv_hom_id := unaryFibreArrow_injective i.inv_hom_id

theorem unaryFibreIso_square {A B A' B' : SObj C 1}
    (i : (fib1 (C := C)).obj A ≅ (fib1 (C := C)).obj A')
    (j : (fib1 (C := C)).obj B ≅ (fib1 (C := C)).obj B')
    (f : A ⟶ B) (g : A' ⟶ B')
    (h : (fib1 (C := C)).map f ≫ j.hom = i.hom ≫ (fib1 (C := C)).map g) :
    f ≫ (unaryFibreIso j).hom = (unaryFibreIso i).hom ≫ g := by
  apply unaryFibreArrow_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact h

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
