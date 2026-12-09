module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Point
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedData
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def mayValueToNative : ∀ {n}, RV Y n → nativePowerValue Y n
  | 0, _ => true
  | Nat.succ _, a => a

private def nativeValuePair : GV Y → Σ n, nativePowerValue Y n :=
  fun ⟨n, a⟩ ↦ ⟨n, mayValueToNative Y a⟩

theorem nativePowerValue_cases (n : ℕ) (a : nativePowerValue Y n) :
    a = nativePowerBase Y n ∨ ∃ x : RV Y n, mayValueToNative Y x = a := by
  cases n with
  | zero =>
    cases (show Bool from a) with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨rpt Y 0, rfl⟩
  | succ n => exact Or.inr ⟨a, rfl⟩

theorem mayValueToNative_mul (i j : ℕ) (a : RV Y i) (b : RV Y j) :
    nativePowerProduct Y (mayValueToNative Y a) (mayValueToNative Y b) =
      mayValueToNative Y (tV Y a b) := by
  cases i with
  | zero =>
    have h := congrArg (nativeValuePair Y) (tV_unit_left j a b)
    exact castN_of_sig h.symm (Nat.zero_add j).symm
  | succ i =>
    cases j with
    | zero =>
      have h := congrArg (nativeValuePair Y) (tV_unit_right (i + 1) a b)
      exact castN_of_sig h.symm (Nat.add_zero (i + 1)).symm
    | succ j => rfl

private theorem nativePowerBase_cast {i j : ℕ} (e : i = j) :
    e ▸ nativePowerBase Y i = nativePowerBase Y j := by
  subst j
  rfl

theorem nativePowerProduct_base_left (i j : ℕ) (b : nativePowerValue Y j) :
    nativePowerProduct Y (nativePowerBase Y i) b = nativePowerBase Y (i + j) := by
  cases i with
  | zero => exact nativePowerBase_cast Y (Nat.zero_add j).symm
  | succ i =>
    cases j with
    | zero =>
      rcases Bool.eq_false_or_eq_true b with h | h <;> simp [nativePowerProduct, h]
    | succ j => exact (nativePowerProduct_base_pos Y (nativePowerBase Y (i + 1)) b).1

theorem nativePowerProduct_base_right (i j : ℕ) (a : nativePowerValue Y i) :
    nativePowerProduct Y a (nativePowerBase Y j) = nativePowerBase Y (i + j) := by
  cases i with
  | zero =>
    cases (show Bool from a) <;> exact nativePowerBase_cast Y (Nat.zero_add j).symm
  | succ i =>
    cases j with
    | zero => rfl
    | succ j => exact (nativePowerProduct_base_pos Y a (nativePowerBase Y (j + 1))).2

theorem nativePowerProduct_assoc (i j k : ℕ) (a : nativePowerValue Y i)
    (b : nativePowerValue Y j) (c : nativePowerValue Y k) :
    (⟨i + j + k, nativePowerProduct Y (nativePowerProduct Y a b) c⟩ :
      Σ n, nativePowerValue Y n) =
    ⟨i + (j + k), nativePowerProduct Y a (nativePowerProduct Y b c)⟩ := by
  have hbase : (⟨i + j + k, nativePowerBase Y (i + j + k)⟩ :
      Σ n, nativePowerValue Y n) = ⟨i + (j + k), nativePowerBase Y (i + (j + k))⟩ :=
    congrArg (fun n ↦ (⟨n, nativePowerBase Y n⟩ : Σ a, nativePowerValue Y a)) (Nat.add_assoc i j k)
  rcases nativePowerValue_cases Y i a with ha | ⟨a', rfl⟩
  · rw [ha, nativePowerProduct_base_left, nativePowerProduct_base_left, nativePowerProduct_base_left]
    exact hbase
  rcases nativePowerValue_cases Y j b with hb | ⟨b', rfl⟩
  · rw [hb, nativePowerProduct_base_right, nativePowerProduct_base_left,
      nativePowerProduct_base_left, nativePowerProduct_base_right]
    exact hbase
  rcases nativePowerValue_cases Y k c with hc | ⟨c', rfl⟩
  · rw [hc, nativePowerProduct_base_right, nativePowerProduct_base_right, nativePowerProduct_base_right]
    exact hbase
  simp only [mayValueToNative_mul]
  exact congrArg (nativeValuePair Y) (tV_assoc i j k a' b' c')

end StableAdams.EvenPicardSpectrum.MayRectification
