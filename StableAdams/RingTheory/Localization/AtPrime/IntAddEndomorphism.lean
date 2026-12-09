module

public import StableAdams.RingTheory.Localization.Int.AtPrime
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.LocalSphereUnitEndomorphism
open StableAdams.ArithmeticFractureSquare.PLocal StableAdams.PLocalPicardGroup.LocalSphere

theorem plocalAddHom_eq_mul (p : ℕ) [Fact p.Prime]
    (h : R p →+ R p) (x : R p) : h x = x * h 1 := by
  let k : R p →+ R p :=
    { toFun := fun y => y * h 1
      map_zero' := zero_mul _
      map_add' := fun a b => add_mul a b _ }
  let := isLocalizedModule_R p
  have hh : h.toIntLinearMap = k.toIntLinearMap := by
    apply IsLocalizedModule.linearMap_ext (P p).primeCompl
      (algHom p).toIntLinearMap (algHom p).toIntLinearMap
    apply LinearMap.ext
    intro n
    change h (algebraMap ℤ (R p) n) = algebraMap ℤ (R p) n * h 1
    have hn : algebraMap ℤ (R p) n = (n : R p) := map_intCast (algebraMap ℤ (R p)) n
    rw [hn]
    simpa only [zsmul_eq_mul, mul_one] using h.map_zsmul n (1 : R p)
  exact congrArg (fun f : R p →ₗ[ℤ] R p => f x) hh

end StableAdams.LocalSphereUnitEndomorphism
