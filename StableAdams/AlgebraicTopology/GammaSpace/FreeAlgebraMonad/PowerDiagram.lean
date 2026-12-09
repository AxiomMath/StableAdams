module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.CoendIso
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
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
* `powerDiagram : Tmonad.{u}.Algebra ⥤ Dmonad.{u}.Algebra`, the power diagram `R B` of an algebra, whose
  action applies the algebra operation to each fiber (`powerDiagram_act_mk`).
* Weak equivalences: `R` preserves and reflects levelwise weak equivalences
  (`R_weak_iff`, using finite-product invariance and the `r = 1` level); every power diagram is
  special: its Segal map `δ : R B → R L R B` is an isomorphism, so levelwise weak (`R_isSpecial`).

Universe-general version of
`StableAdams/AlgebraicTopology/GammaSpace/FreeAlgebraMonad/UniverseZero/PowerDiagram.lean`: the label universe is `u`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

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

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-- The compatible isomorphism `D R ≅ R T`. -/
def compatDR : Compat Tmonad Dmonad R where
  lam := DRiso
  unit := DRiso_unit
  mul := DRiso_mul

instance : IsIso segalAdj.counit := by
  have := fun X => isIso_counit X
  exact NatIso.isIso_of_isIso_app _

/-- **The power diagram** `R B` of an algebra, as a reduced `𝒟`-diagram (a `D`-algebra). -/
def powerDiagram : Tmonad.{u}.Algebra ⥤ Dmonad.{u}.Algebra := liftAlg compatDR

theorem powerDiagram_forget : powerDiagram ⋙ Dmonad.forget = Tmonad.forget ⋙ R := rfl

/-- **The action on the powers applies the algebra operation to each fiber.** -/
theorem powerDiagram_act_mk (B : Tmonad.{u}.Algebra) {n m : PiCat} {k : SimplexCategoryᵒᵖ}
    (d : DHom k.unop.len m.obj n.obj) (z : Fin m.obj.n → B.A.obj k) :
    ((((powerDiagram.obj B).a.hom.app n).app k).toFun (DSet.mk (X := Rfun B.A) d z)) =
      fun j => (B.a.app k).toFun (mk (fibRep d z j)) := rfl

/-! ### Weak equivalences and specialness -/

/-- A levelwise weak equivalence of reduced `Π`-diagrams. -/
def DiagWeak {X Y : RedPi} (g : X ⟶ Y) : Prop :=
  ∀ n : PiCat, SSetW.IsWeakEquivalence (toSSet.map (g.hom.app n))

lemma isIso_toSSet_of_bijective {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (h : ∀ k, Function.Bijective (f.app k).toFun) : IsIso (toSSet.map f) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (toSSet.map f) fun k => ?_
  exact (isIso_iff_bijective _).2 (h k)

lemma weak_of_bijective {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (h : ∀ k, Function.Bijective (f.app k).toFun) : SSetW.IsWeakEquivalence (toSSet.map f) := by
  have := isIso_toSSet_of_bijective f h
  exact SSetW.isWeakEquivalence_of_isIso _

variable {Z Z' : PtSSet.{u}}

/-- `toSSet (Z^{n+1}) ≅ toSSet (Zⁿ) ⊗ toSSet Z`, `p ↦ (init p, p last)`. -/
def powSuccIso (Z : PtSSet.{u}) (n : ℕ) :
    toSSet.obj (pow Z (n + 1)) ≅ toSSet.obj (pow Z n) ⊗ toSSet.obj Z :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun (p : Fin (n + 1) → (Z.obj k).X) =>
        (show (toSSet.obj (pow Z n) ⊗ toSSet.obj Z).obj k from
          ((Fin.init p : Fin n → (Z.obj k).X), p (Fin.last n)))
      invFun := fun q => Fin.snoc (α := fun _ => (Z.obj k).X)
        (show Fin n → (Z.obj k).X from q.1) (show (Z.obj k).X from q.2)
      left_inv := fun p => Fin.snoc_init_self (α := fun _ => (Z.obj k).X) p
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        exact Prod.ext (Fin.init_snoc (α := fun _ => (Z.obj k).X) (show (Z.obj k).X from b)
            (show Fin n → (Z.obj k).X from a))
          (Fin.snoc_last (α := fun _ => (Z.obj k).X) (show (Z.obj k).X from b)
            (show Fin n → (Z.obj k).X from a)) }) (fun _ => rfl)

lemma powSuccIso_nat (f : Z ⟶ Z') (n : ℕ) :
    toSSet.map (powMapZ f (n + 1)) ≫ (powSuccIso Z' n).hom =
      (powSuccIso Z n).hom ≫ (toSSet.map (powMapZ f n) ⊗ₘ toSSet.map f) := rfl

theorem powMapZ_weak (f : Z ⟶ Z') (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    ∀ n, SSetW.IsWeakEquivalence (toSSet.map (powMapZ f n)) := by
  intro n
  induction n with
  | zero => exact weak_of_bijective _ fun k =>
      ⟨fun a b _ => funext fun i => i.elim0, fun b => ⟨fun i => i.elim0, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    have h := SSetW.isWeakEquivalence_tensorHom ih hf
    have e : toSSet.map (powMapZ f (n + 1)) = (powSuccIso Z n).hom ≫
        (toSSet.map (powMapZ f n) ⊗ₘ toSSet.map f) ≫ (powSuccIso Z' n).inv := by
      rw [← Category.assoc, ← powSuccIso_nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp
      (h.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- `toSSet (Z¹) ≅ toSSet Z`. -/
def powOneIso (Z : PtSSet.{u}) : toSSet.obj (pow Z 1) ≅ toSSet.obj Z :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun p => p 0
      invFun := fun z _ => z
      left_inv := fun p => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }) (fun _ => rfl)

/-- **`R` preserves and reflects weak equivalences** (levelwise on the power diagram; reflection
uses the level `𝟏`). -/
theorem R_weak_iff (f : Z ⟶ Z') :
    DiagWeak (R.map f) ↔ SSetW.IsWeakEquivalence (toSSet.map f) := by
  constructor
  · intro h
    have h1 := h (P 1)
    have e : toSSet.map f = (powOneIso Z).inv ≫ toSSet.map ((R.map f).hom.app (P 1)) ≫
        (powOneIso Z').hom := by
      ext k z
      rfl
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso (powOneIso Z).inv).comp
      (h1.comp (SSetW.isWeakEquivalence_of_isIso (powOneIso Z').hom))
  · intro hf n
    exact powMapZ_weak f hf n.obj.n

/-- The Segal map `δ : X → R L X` (the unit of `L ⊣ R`). -/
abbrev segalδ (X : RedPi) : X ⟶ R.obj (L.obj X) := segalAdj.unit.app X

/-- Special reduced `Π`-diagrams: the Segal map is a levelwise weak equivalence. -/
def IsSpecialPi (X : RedPi) : Prop := DiagWeak (segalδ X)

instance (Z : PtSSet.{u}) : IsIso (segalδ (R.obj Z)) := by
  have h := segalAdj.right_triangle_components Z
  have h' : IsIso (segalδ (R.obj Z) ≫ R.map (segalAdj.counit.app Z)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (R.map (segalAdj.counit.app Z))

/-- **Power diagrams are special**: the Segal map of `R Z` is an isomorphism. -/
theorem R_isSpecial (Z : PtSSet.{u}) : IsSpecialPi (R.obj Z) := by
  intro n
  have : IsIso (segalδ (R.obj Z)) := inferInstance
  have h1 : IsIso ((segalδ (R.obj Z)).hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map (segalδ (R.obj Z))))
  have h2 : IsIso ((segalδ (R.obj Z)).hom.app n) := inferInstance
  exact SSetW.isWeakEquivalence_of_isIso _

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

end
