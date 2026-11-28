module

public import Mathlib.CategoryTheory.Monad.Algebra
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.UniverseZero.CoendIso
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Power diagrams of algebras over the reduced free `ℰ`-algebra monad

The models are `T = Tmonad`
(the reduced free Barratt–Eccles algebra monad on pointed simplicial sets), `D = Dmonad` (the
coend monad on reduced `Π`-diagrams), the power functor `R` (`(R B)(𝐧) = Bⁿ`), its left adjoint
`L` (`L X = X(𝟏)`), and the natural isomorphism `DRiso : D R ≅ R T` compatible with units
and multiplications.

* Generic part: for monads `T`, `D` and a functor `R` with an isomorphism `λ : R D ≅ T R`
  compatible with units and multiplications (`Compat`), `liftAlg : T-Alg ⥤ D-Alg`,
  `B ↦ (R B, λ ≫ R a)` lifts `R` (`liftAlg_forget`).
* `powerDiagram : Tmonad.Algebra ⥤ Dmonad.Algebra`, the power diagram `R B` of an algebra, whose
  action applies the algebra operation to each fiber (`powerDiagram_act_mk`).
* `powOneIso`: the first power `Z¹` is `Z` on underlying simplicial sets; `segalδ X : X → R L X`,
  the Segal map (the unit of `L ⊣ R`).
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag

/-! ### Lifting a functor to algebras along a compatible isomorphism -/

section Generic

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']

/-- An isomorphism `λ : R D ≅ T R` compatible with the units and multiplications. -/
structure Compat (T : Monad C) (D : Monad C') (R : C ⥤ C') where
  /-- the isomorphism -/
  lam : R ⋙ (D : C' ⥤ C') ≅ (T : C ⥤ C) ⋙ R
  /-- compatibility with the units -/
  unit : ∀ Z, D.η.app (R.obj Z) ≫ lam.hom.app Z = R.map (T.η.app Z)
  /-- compatibility with the multiplications -/
  mul : ∀ Z, D.μ.app (R.obj Z) ≫ lam.hom.app Z =
    (D : C' ⥤ C').map (lam.hom.app Z) ≫ lam.hom.app ((T : C ⥤ C).obj Z) ≫ R.map (T.μ.app Z)

variable {T : Monad C} {D : Monad C'} {R : C ⥤ C'} (K : Compat T D R)

/-- The algebra axioms for a structure map. -/
def IsAlg (M : Monad C) (B : C) (a : (M : C ⥤ C).obj B ⟶ B) : Prop :=
  M.η.app B ≫ a = 𝟙 B ∧ M.μ.app B ≫ a = (M : C ⥤ C).map a ≫ a

lemma lam_nat {A B : C} (f : A ⟶ B) :
    (D : C' ⥤ C').map (R.map f) ≫ K.lam.hom.app B = K.lam.hom.app A ≫ R.map ((T : C ⥤ C).map f) :=
  K.lam.hom.naturality f

/-- The lifted structure map `λ ≫ R a`. -/
abbrev liftStr {B : C} (a : (T : C ⥤ C).obj B ⟶ B) : (D : C' ⥤ C').obj (R.obj B) ⟶ R.obj B :=
  K.lam.hom.app B ≫ R.map a

theorem isAlg_liftStr {B : C} {a : (T : C ⥤ C).obj B ⟶ B} (h : IsAlg T B a) :
    IsAlg D (R.obj B) (liftStr K a) := by
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc, K.unit, ← CategoryTheory.Functor.map_comp, h.1]
    exact R.map_id B
  · rw [← Category.assoc, K.mul, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, h.2, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc, lam_nat K a]

/-- **The lift of `R` to algebras**: `B ↦ (R B, λ ≫ R a)`. -/
def liftAlg : T.Algebra ⥤ D.Algebra where
  obj B :=
    { A := R.obj B.A
      a := liftStr K B.a
      unit := (isAlg_liftStr K ⟨B.unit, B.assoc⟩).1
      assoc := (isAlg_liftStr K ⟨B.unit, B.assoc⟩).2 }
  map {A B} f :=
    { f := R.map f.f
      h := by
        change (D : C' ⥤ C').map (R.map f.f) ≫ K.lam.hom.app B.A ≫ R.map B.a =
          (K.lam.hom.app A.A ≫ R.map A.a) ≫ R.map f.f
        rw [← Category.assoc, lam_nat K f.f, Category.assoc, ← CategoryTheory.Functor.map_comp, f.h, CategoryTheory.Functor.map_comp,
          Category.assoc] }
  map_id B := Monad.Algebra.Hom.ext (R.map_id B.A)
  map_comp f g := Monad.Algebra.Hom.ext (R.map_comp f.f g.f)

theorem liftAlg_forget : liftAlg K ⋙ D.forget = T.forget ⋙ R := rfl

variable (hR : R.FullyFaithful)

end Generic

/-! ### The power diagram of a `T`-algebra -/

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE StableAdams.GammaSpaceHomotopyTheory.PtSSet
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

/-- The compatible isomorphism `D R ≅ R T`. -/
def compatDR : Compat Tmonad Dmonad R where
  lam := DRiso
  unit := DRiso_unit
  mul := DRiso_mul

instance : IsIso segalAdj.counit := by
  have := fun X => isIso_counit X
  exact NatIso.isIso_of_isIso_app _

/-- **The power diagram** `R B` of an algebra, as a reduced `𝒟`-diagram (a `D`-algebra). -/
def powerDiagram : Tmonad.Algebra ⥤ Dmonad.Algebra := liftAlg compatDR

theorem powerDiagram_forget : powerDiagram ⋙ Dmonad.forget = Tmonad.forget ⋙ R := rfl

/-- **The action on the powers applies the algebra operation to each fiber.** -/
theorem powerDiagram_act_mk (B : Tmonad.Algebra) {n m : PiCat} {k : SimplexCategoryᵒᵖ}
    (d : DHom k.unop.len m.obj n.obj) (z : Fin m.obj.n → B.A.obj k) :
    ((((powerDiagram.obj B).a.hom.app n).app k).toFun (DSet.mk (X := Rfun B.A) d z)) =
      fun j => (B.a.app k).toFun (mk (fibRep d z j)) := rfl

/-! ### The first power and the Segal map -/

variable {Z Z' : PtSSet.{0}}

/-- `toSSet (Z¹) ≅ toSSet Z`. -/
def powOneIso (Z : PtSSet.{0}) : toSSet.obj (pow Z 1) ≅ toSSet.obj Z :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun p => p 0
      invFun := fun z _ => z
      left_inv := fun p => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }) (fun _ => rfl)

/-- The Segal map `δ : X → R L X` (the unit of `L ⊣ R`). -/
abbrev segalδ (X : RedPi) : X ⟶ R.obj (L.obj X) := segalAdj.unit.app X

instance (Z : PtSSet.{0}) : IsIso (segalδ (R.obj Z)) := by
  have h := segalAdj.right_triangle_components Z
  have h' : IsIso (segalδ (R.obj Z) ≫ R.map (segalAdj.counit.app Z)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (R.map (segalAdj.counit.app Z))

end StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag

end
