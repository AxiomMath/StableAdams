module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-- A group generated uniquely by the integer powers of one element is infinite cyclic. -/
theorem nonempty_mulEquiv_multiplicative_int_of_zpow_bijective
    {G : Type*} [Group G] (g : G)
    (hg : Function.Bijective fun z : ℤ ↦ g ^ z) :
    Nonempty (G ≃* Multiplicative ℤ) := by
  let f : Multiplicative ℤ →* G := (zpowersHom G) g
  have hf : Function.Bijective f := by
    have hfun : (f : Multiplicative ℤ → G) =
        (fun z : ℤ ↦ g ^ z) ∘ Multiplicative.toAdd := by
      funext z
      simp only [f, zpowersHom_apply, Function.comp_apply]
    rw [hfun]
    exact hg.comp (Multiplicative.toAdd : Multiplicative ℤ ≃ ℤ).bijective
  exact ⟨(MulEquiv.ofBijective f hf).symm⟩

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
