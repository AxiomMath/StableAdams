module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.Basic
import all TauCeti.Algebra.Homology.Kronecker
import all TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.Algebra.Homology.Monoidal.Homology.Cross
import all TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import all TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.Basic
import all TauCeti.AlgebraicTopology.Singular.CrossProduct
import all TauCeti.Topology.PathSpace.Moore
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.Cohomology.Cup.SingularKroneckerCross
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

abbrev QObj : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)

def coefficientIso (X : TopCat.{0}) :
    (TopCat.toSSet.obj X).chainComplex (QObj ⊗ QObj) ≅
      (TopCat.toSSet.obj X).chainComplex QObj :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso (λ_ QObj)).app _

def cross {X Y : TopCat.{0}} {p q : ℕ} (a : H X p) (b : H Y q) : H (X ⊗ Y) (p + q) :=
  homologyMap ((ChainComplex.linearYonedaFunctor ℚ QObj).map
    (coefficientIso (X ⊗ Y)).inv.op) (p + q)
      (singularCross ℚ X Y (λ_ QObj).hom p q (p + q) rfl a b)

def homologyCross (X Y : TopCat.{0}) (p q : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex QObj).homology p ⊗
      ((TopCat.toSSet.obj Y).chainComplex QObj).homology q ⟶
      ((TopCat.toSSet.obj (X ⊗ Y)).chainComplex QObj).homology (p + q) :=
  TopCat.singularHomologyCross X Y QObj QObj p q (p + q) rfl ≫
    homologyMap (coefficientIso (X ⊗ Y)).hom (p + q)

theorem cross_eq_cup {X Y : TopCat.{0}} {p q : ℕ}
    (a : H X p) (b : H Y q) :
    cross a b = cup (pullback (CartesianMonoidalCategory.fst X Y) p a)
      (pullback (CartesianMonoidalCategory.snd X Y) q b) := by
  have h := ChainComplex.cup_precomp
    ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (QObj ⊗ QObj))) (λ_ QObj).hom
    (coefficientIso (X ⊗ Y)).inv p q (p + q) rfl
    (pullback (CartesianMonoidalCategory.fst X Y) p a)
    (pullback (CartesianMonoidalCategory.snd X Y) q b)
  have hD : (coefficientIso (X ⊗ Y)).inv ≫
      (X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (QObj ⊗ QObj)) =
      (X ⊗ Y).alexanderWhitneyDiagonal (λ_ QObj).inv := by
    simp [coefficientIso, TopCat.alexanderWhitneyDiagonal]
  rw [hD] at h
  unfold cross
  rw [singularCross_eq_singularCup]
  exact h.symm

theorem homologyCross_kronecker {X Y : TopCat.{0}} {p q : ℕ}
    (a : H X p) (b : H Y q) :
    homologyCross X Y p q ≫ (X ⊗ Y).singularKronecker ℚ (p + q) (cross a b) =
      (X.singularKronecker ℚ p a ⊗ₘ Y.singularKronecker ℚ q b) ≫ (λ_ QObj).hom := by
  let e := coefficientIso (X ⊗ Y)
  let c := singularCross ℚ X Y (λ_ QObj).hom p q (p + q) rfl a b
  have hK := ChainComplex.kronecker_naturality (k := ℚ) (Y := QObj)
    e.inv (p + q) c
  have hcomp : homologyMap e.hom (p + q) ≫ homologyMap e.inv (p + q) = 𝟙 _ := by
    rw [← homologyMap_comp, e.hom_inv_id, homologyMap_id]
  change (TopCat.singularHomologyCross X Y QObj QObj p q (p + q) rfl ≫
    homologyMap e.hom (p + q)) ≫ ChainComplex.kronecker ℚ _ QObj (p + q)
      (homologyMap ((ChainComplex.linearYonedaFunctor ℚ QObj).map e.inv.op) (p + q) c) = _
  erw [hK, Category.assoc, ← Category.assoc (homologyMap e.hom (p + q)),
    hcomp, Category.id_comp]
  exact singularHomologyCross_kronecker_cross X Y QObj QObj (λ_ QObj).hom
    p q (p + q) rfl a b

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
