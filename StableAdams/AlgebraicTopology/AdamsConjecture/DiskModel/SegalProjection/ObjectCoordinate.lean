module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMap
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.MayMapFactorization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.StrictPermCat

/-!
# The May maps at a singleton fibre

* `muI_singleton`, **`objPt_singleton`**, `objPt_of_eq`: the fibre object of a singleton block is the singleton
  coordinate (cast along `I u = μ_I{u}`);
* **`yOf_Fd_single`**: when `d⁻¹{v} = {u}`, the `v`-th singleton coordinate of `F_d(o)` is the `u`-th singleton
  coordinate of `o` (`Fd_sing`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m : ℕ}
  {I : Fin m → ℕ}

theorem muI_singleton (u : Fin m) : I u = muI I {u} := by simp [muI]

/-- **The fibre object of a singleton block is the singleton coordinate.** -/
theorem objPt_singleton (o : T ⟶ P.OI I s) (u : Fin m) :
    objPt o {u} = yOf o u ≫ eqToHom (congrArg (fun r => P.Xs s r) (muI_singleton (I := I) u)) := by
  have key : ∀ (L : List (Fin m)) (hL : L = [u]) (c : T ⟶ P.G (lr I L)) (_hc : c = 1)
      (h : lr I L = muI I {u}),
      (lift (rkW (yOf o) L) c ≫ (P.act (lr I L) s).act) ≫ eqToHom (congrArg (fun r => P.Xs s r) h) =
        yOf o u ≫ eqToHom (congrArg (fun r => P.Xs s r) (muI_singleton (I := I) u)) := by
    rintro L rfl c rfl h
    rw [(P.act _ s).act_one]
    show (lift (yOf o u) (toUnit T ≫ P.pt 0 s) ≫ P.tX (I u) 0 s) ≫ _ = _
    rw [tX_zero_right rfl]
    exact (Category.assoc _ _ _).trans (congrArg (yOf o u ≫ ·) (eqToHom_trans _ _))
  exact key (sl {u}) (sl_singleton u) (cFull o {u}) (by rw [cFull, dite_eq_right_iff.2 (fun h => absurd h (by simp))]) (lr_sl I {u})

theorem objPt_of_eq (o : T ⟶ P.OI I s) {A : Finset (Fin m)} {u : Fin m} (hA : A = {u}) :
    objPt o A = yOf o u ≫ eqToHom (congrArg (fun r => P.Xs s r)
      (show I u = muI I A by rw [hA]; exact muI_singleton u)) := by
  subst hA
  exact objPt_singleton o u

/-- **`F_d` at a singleton fibre**: when `d⁻¹{v} = {u}`, the `v`-th singleton coordinate of `F_d(o)` is the `u`-th
singleton coordinate of `o` (`Fd_sing`). -/
theorem yOf_Fd_single {n : ℕ} (d : PtMap m n) (o : T ⟶ P.OI I s) (v : Fin n) (u : Fin m) (hd : d.pre {v} = {u}) :
    yOf (o ≫ Fd P s I d) v = yOf o u ≫ eqToHom (congrArg (fun r => P.Xs s r)
      (show I u = imgGrading I d v by rw [imgGrading, hd]; exact muI_singleton u)) := by
  rw [Fd_sing, objPt_of_eq o hd]
  rfl

end StableAdams.ArithmeticFractureSquare.FdCoord
