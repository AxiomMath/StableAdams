module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointProduct
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

abbrev nativeTotalValue := Σ n, nativePowerValue Y n

def nativeTotalProduct (a b : nativeTotalValue Y) : nativeTotalValue Y :=
  ⟨a.1 + b.1, nativePowerProduct Y a.2 b.2⟩

def nativeTotalUnit : nativeTotalValue Y := ⟨0, true⟩

private theorem nativeValue_cast {i j : ℕ} (e : i = j) (a : nativePowerValue Y i) :
    (⟨j, e ▸ a⟩ : nativeTotalValue Y) = ⟨i, a⟩ := by
  subst j
  rfl

theorem nativeTotalProduct_unit_left (a : nativeTotalValue Y) :
    nativeTotalProduct Y (nativeTotalUnit Y) a = a := by
  rcases a with ⟨i, a⟩
  change (⟨0 + i, (Nat.zero_add i).symm ▸ a⟩ : nativeTotalValue Y) = ⟨i, a⟩
  exact nativeValue_cast Y (Nat.zero_add i).symm a

theorem nativeTotalProduct_unit_right (a : nativeTotalValue Y) :
    nativeTotalProduct Y a (nativeTotalUnit Y) = a := by
  rcases a with ⟨i, a⟩
  cases i with
  | zero => cases (show Bool from a) <;> rfl
  | succ i => rfl

def nativeTotalValueMonoid : Monoid (nativeTotalValue Y) where
  mul := nativeTotalProduct Y
  one := nativeTotalUnit Y
  mul_assoc a b c := nativePowerProduct_assoc Y a.1 b.1 c.1 a.2 b.2 c.2
  one_mul := nativeTotalProduct_unit_left Y
  mul_one := nativeTotalProduct_unit_right Y

theorem nativeTotalFold_append (a b : List (nativeTotalValue Y)) :
    letI := nativeTotalValueMonoid Y
    (a ++ b).prod = nativeTotalProduct Y a.prod b.prod := by
  letI := nativeTotalValueMonoid Y
  exact List.prod_append

end StableAdams.EvenPicardSpectrum.MayRectification
