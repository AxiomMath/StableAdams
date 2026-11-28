module

public import StableAdams.RingTheory.Localization.Int.AtPrime
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.PLocal

variable (p : ℕ) [Fact p.Prime]

theorem localAddHom_ext (f g : R p →+ R p)
    (h : ∀ z : ℤ, f (algebraMap ℤ (R p) z) = g (algebraMap ℤ (R p) z)) : f = g := by
  ext x
  obtain ⟨⟨z, s⟩, hx⟩ := IsLocalization.surj (P p).primeCompl x
  apply (IsLocalization.map_units (R p) s).mul_left_cancel
  have hz (n : ℤ) : algebraMap ℤ (R p) n = (n : R p) := map_intCast _ _
  have hs : (s : ℤ) • x = algebraMap ℤ (R p) z := by
    simpa only [zsmul_eq_mul, hz, mul_comm] using hx
  rw [hz, ← zsmul_eq_mul, ← zsmul_eq_mul]
  rw [← map_zsmul, ← map_zsmul, hs, h]

end StableAdams.EilenbergMacLaneRingSpectrum
