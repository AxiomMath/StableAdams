module

public import StableAdams.RingTheory.Localization.Int.AtPrime
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

def originalMayIntegralUnit (s : (PLocal.P p).primeCompl) : (PLocal.R p)ˣ :=
  (IsLocalization.map_units (PLocal.R p) s).unit

theorem originalMayUnit_exists_integral_fraction (u : (PLocal.R p)ˣ) :
    ∃ a b : (PLocal.P p).primeCompl,
      u = originalMayIntegralUnit p a / originalMayIntegralUnit p b := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (PLocal.P p).primeCompl (u : PLocal.R p)
  have hb := IsLocalization.map_units (PLocal.R p) b
  have ha : IsUnit (algebraMap ℤ (PLocal.R p) a) := e ▸ (u.isUnit.mul hb)
  let a' : (PLocal.P p).primeCompl := ⟨a,(IsLocalization.AtPrime.isUnit_to_map_iff (PLocal.R p) (PLocal.P p) a).mp ha⟩
  refine ⟨a', b, (eq_div_iff_mul_eq').mpr (Units.ext ?_)⟩
  simpa only [Units.val_mul, originalMayIntegralUnit, IsUnit.unit_spec] using e

end StableAdams.EvenPicardSpectrum.MayRectification
