module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.TelescopeBasepoint
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.GroupCompletionLevelZero
public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_{n+2}(kuGeom) ≅ π_{n+2}(T, telPt frBase)` for every `n`

In every degree `q = n + 2 ≥ 2`:

* `piDegCast`, `piLevelCast`: homotopy groups along equalities of the cube dimension and of the spectrum level;
* `stableN0_add_two`, `stableS0_add_two`: the stable diagram of degree `n + 2` starts at level `0`, degree `n + 2`;
* **`kuPiLevelEquiv n : π_{n+2}(kuGeom) ≃+ π_{n+2}(|sku₀|, ∗)`** (`kuStableIso`);
* **`kuPiTel n : π_{n+2}(kuGeom) ≃+ π_{n+2}(T, telPt frBase)`** (`nablaZeroIso`, the level-one zigzag,
  the counit and the basepoint identity).
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- Homotopy groups along an equality of cube dimensions. -/
def piDegCast {X : Type*} [TopologicalSpace X] (x : X) {a b : ℕ} (h : a = b) :
    HomotopyGroup (Fin (a + 1)) X x ≃* HomotopyGroup (Fin (b + 1)) X x := by
  subst h; exact MulEquiv.refl _

/-- Homotopy groups along an equality of levels of a spectrum. -/
def piLevelCast (E : Spectrum.{0}) (r : ℕ) {m m' : ℕ} (h : m = m') :
    HomotopyGroup (Fin (r + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E m))) (E.rb m) ≃*
      HomotopyGroup (Fin (r + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E m'))) (E.rb m') := by
  subst h; exact MulEquiv.refl _

theorem stableN0_add_two (n : ℕ) : stableN0 ((n : ℤ) + 2) + 0 = 0 := by unfold stableN0; omega

theorem stableS0_add_two (n : ℕ) : stableS0 ((n : ℤ) + 2) + 0 + 1 = n + 1 := by
  unfold stableS0 stableN0; omega

/-- **`π_{n+2}(kuGeom) ≃+ π_{n+2}(|sku₀|, ∗)`.** -/
def kuPiLevelEquiv (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃+
    Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (sku.E 0))) (sku.rb 0)) :=
  let q : ℤ := (n : ℤ) + 2
  let e0 : Additive (HomotopyGroup (Fin (stableS0 q + 0 + 1 + 1))
        (SSet.toTop.obj (PtSSet.toSSet.obj (sku.E (stableN0 q + 0)))) (sku.rb (stableN0 q + 0))) ≃+
      Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (sku.E 0))) (sku.rb 0)) :=
    MulEquiv.toAdditive ((piLevelCast sku (stableS0 q + 0 + 1) (stableN0_add_two n)).trans
      (piDegCast (sku.rb 0) (stableS0_add_two n)))
  (kuStableIso q).addCommGroupIsoToAddEquiv.trans e0

/-- **`π_{n+2}(kuGeom) ≃+ π_{n+2}(T, telPt frBase)`.** -/
def kuPiTel (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃+
    Additive (HomotopyGroup (Fin (n + 2)) Tel (telPt (show FrOb from frBase))) :=
  (kuPiLevelEquiv n).trans (MulEquiv.toAdditive
    ((realIsoMulEquiv sGamma.nablaZeroIso (n + 1)).trans ((levelOneTelEquiv (n + 1)).trans
      ((counitMulEquiv (TopCat.of Tel) (n + 1) telBase).trans
        (castMulEquiv (X := Tel) telTopBase_eq (n + 1))))))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
