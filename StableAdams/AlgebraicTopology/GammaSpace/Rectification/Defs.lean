module

public import StableAdams.AlgebraicTopology.BarConstruction.Monad.ExtraDegeneracy
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.DiagonalAlgebra
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.MonadMorphism
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rectification functor `Ψ` and the comparison bar

The constructions:

* `TLmod`: `T L = L ⋙ free_T`, a right `D`-module in `T`-algebras through the right action
  `T L D → T T L → T L` (`UniverseGeneralGammaRectification.FreeE.rightAct`), all structure maps `T`-algebra maps;
* `BTL X = B(TL, D, X)`, the simplicial `T`-algebra with `B_q = T L D^q X` (free rows);
* **`Psi : D-Alg ⥤ T-Alg`, `Ψ X = diag B(TL, D, X)`**, an actual `T`-algebra (`diagAlgT`);
* `BDD X = B(D, D, X)` (simplicial `D`-algebra, rows `D^{q+1} X` free) and
  `Bdiag : D-Alg ⥤ D-Alg`, `X ↦ diag B(D, D, X)`;
* `epsD : Bdiag ⟶ 𝟭`, the augmentation `diag B(D, D, X) → X`, a natural map of `D`-algebras.

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.DiagAlg StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

/-! ### The right module `T L` -/

/-- **`T L` as a right `D`-module in `T`-algebras.** -/
def TLmod : RMod Dmonad Tmonad.{u}.Algebra where
  F := L ⋙ Tmonad.free
  ρ X :=
    { f := rightAct.app X
      h := by
        change Tfun.map (Tfun.map (kappa X) ≫ muT (L.obj X)) ≫ muT _ =
          muT _ ≫ Tfun.map (kappa X) ≫ muT (L.obj X)
        rw [Tfun.map_comp, Category.assoc, T_assoc, ← Category.assoc, muT_nat, Category.assoc] }
  nat f := Monad.Algebra.Hom.ext (rightActApp_naturality f)
  unit X := Monad.Algebra.Hom.ext (rightAct_unit X)
  assoc X := Monad.Algebra.Hom.ext (rightAct_assoc X)

lemma TLmod_F_obj_A (X : RedPi) : ((TLmod.F.obj X).A) = Tfun.obj (L.obj X) := rfl
lemma TLmod_ρ_f (X : RedPi) : (TLmod.ρ X).f = rightAct.app X := rfl

/-- `B(TL, D, X)`, a simplicial `T`-algebra with `B_q = T L D^q X`. -/
abbrev BTL (X : Dmonad.{u}.Algebra) : SimplicialObject Tmonad.{u}.Algebra := bar X TLmod

lemma BTL_obj (X : Dmonad.{u}.Algebra) (q : ℕ) :
    (BTL X).obj (op (SimplexCategory.mk q)) = Tmonad.free.obj (L.obj (pw Dmonad q X.A)) := rfl

/-- **The rectification `Ψ X = diag B(TL, D, X)`**, an actual `T`-algebra. -/
def Psi : Dmonad.{u}.Algebra ⥤ Tmonad.{u}.Algebra :=
  barFun TLmod ⋙ toPW SimplexCategoryᵒᵖ Tmonad ⋙ diagAlgT

lemma Psi_obj_A (X : Dmonad.{u}.Algebra) :
    (Psi.obj X).A = diagT.obj (BTL X ⋙ Tmonad.forget) := rfl

/-! ### The comparison bar `B(D, D, X)` -/

/-- `B(D, D, X)`, a simplicial `D`-algebra with free rows `D^{q+1} X`. -/
abbrev BDD (X : Dmonad.{u}.Algebra) : SimplicialObject Dmonad.{u}.Algebra := bar X (freeMod Dmonad)

/-- `X ↦ diag B(D, D, X)`, a `D`-algebra. -/
def Bdiag : Dmonad.{u}.Algebra ⥤ Dmonad.{u}.Algebra :=
  barFun (freeMod Dmonad) ⋙ toPW SimplexCategoryᵒᵖ Dmonad ⋙ diagAlgD

lemma Bdiag_obj_A (X : Dmonad.{u}.Algebra) :
    (Bdiag.obj X).A = diagRP.obj (BDD X ⋙ Dmonad.forget) := rfl

/-- The augmentation rows as maps of free algebras. -/
def augAlgApp (X : Dmonad.{u}.Algebra) (q : ℕ) :
    (freeMod Dmonad).F.obj (pw Dmonad q X.A) ⟶ X where
  f := augApp X q
  h := by
    change Dmonad.map (Dmonad.map (M X q 0 (fun _ => 0)) ≫ X.a) ≫ X.a =
      mu Dmonad _ ≫ Dmonad.map (M X q 0 (fun _ => 0)) ≫ X.a
    rw [Functor.map_comp, Category.assoc, ← mu_alg, mu_nat_assoc]

lemma Act_free_f (X : Dmonad.{u}.Algebra) (q p : ℕ) (g : Fin q → Fin (p + 2)) :
    (Act X (freeMod Dmonad) q p g).f = Act X (selfMod Dmonad) q p g :=
  (Act_comp_functor X (freeMod Dmonad) Dmonad.forget q p g).symm

/-- **The augmentation `B(D, D, X) → X`**, a map of simplicial `D`-algebras. -/
def augAlg (X : Dmonad.{u}.Algebra) : BDD X ⟶ (SimplicialObject.const Dmonad.{u}.Algebra).obj X where
  app n := augAlgApp X n.unop.len
  naturality n n' θ := Monad.Algebra.Hom.ext <| by
    change ((bar X (freeMod Dmonad)).map θ).f ≫ augApp X _ = augApp X _ ≫ 𝟙 _
    rw [Category.comp_id]
    change (Act X (freeMod Dmonad) _ _ _).f ≫ _ = _
    rw [Act_free_f]
    exact augApp_nat X (p := n'.unop.len) (q := n.unop.len) θ.unop

/-- The diagonal of a constant simplicial `D`-algebra is that algebra. -/
def constIsoD (X : Dmonad.{u}.Algebra) :
    diagAlgD.obj ((toPW SimplexCategoryᵒᵖ Dmonad).obj ((SimplicialObject.const _).obj X)) ≅ X :=
  Monad.Algebra.isoMk
    (redProp.isoMk (NatIso.ofComponents
      (fun n => NatIso.ofComponents (fun k => Iso.refl _) fun θ => by
        change (𝟙 _ ≫ (X.A.obj.obj n).map θ) ≫ 𝟙 _ = 𝟙 _ ≫ (X.A.obj.obj n).map θ
        simp)
      fun v => NatTrans.ext <| funext fun _ => Pointed.Hom.ext rfl))
    (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ =>
      Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl)

/-- **The augmentation `ε : diag B(D, D, X) → X`**, a map of `D`-algebras. -/
def epsDApp (X : Dmonad.{u}.Algebra) : Bdiag.obj X ⟶ X :=
  diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (augAlg X)) ≫ (constIsoD X).hom

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect
