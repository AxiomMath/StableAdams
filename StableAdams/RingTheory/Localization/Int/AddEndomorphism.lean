module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup

@[expose] public section

/-!
# Additive endomorphisms of `S⁻¹ℤ`
-/

namespace StableAdams.ArithmeticFractureSquare.LocalizationCalculus

/-- `localized-ring-additive-endomorphism`: every additive endomorphism of `S⁻¹ℤ` is
multiplication by its value at `1`. -/
theorem localized_ring_additive_endomorphism (S : Submonoid ℤ)
    (f : Localization S →+ Localization S) (a : Localization S) : f a = a * f 1 := by
  simpa using map_smul_of_addMonoidHom S f a 1

end StableAdams.ArithmeticFractureSquare.LocalizationCalculus
