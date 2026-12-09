module

public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
public import StableAdams.RingTheory.Localization.Int.AtPrime
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The two prescribed localizations of `ℤ`, local groups as modules, and `A ⊗ R`

`S` is the positive integers prime to `p` (identified with `ℤ_{(p)}`) or all positive integers
(identified with `ℚ`). A group on which every `s ∈ S` acts bijectively is a module over `S⁻¹ℤ`,
compatibly with its `ℤ`-action. The unit `a ↦ a ⊗ 1` of `A ⊗ R` corresponds to `a ↦ 1 ⊗ a` under
the tensor commutor.
-/

open TensorProduct

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.LocalizationCalculus

section Specializations

variable (p : ℕ) [hp : Fact p.Prime]

/-- The positive integers prime to `p`. -/
def Spos : Submonoid ℤ where
  carrier := {s | 0 < s ∧ ¬ (p : ℤ) ∣ s}
  one_mem' := ⟨one_pos, fun h => (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one h⟩
  mul_mem' {_ _} ha hb := ⟨mul_pos ha.1 hb.1, fun h =>
    ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h).elim ha.2 hb.2⟩

theorem mem_Spos (s : ℤ) : s ∈ Spos p ↔ 0 < s ∧ ¬ (p : ℤ) ∣ s := Iff.rfl

/-- All positive integers. -/
def Spositive : Submonoid ℤ where
  carrier := {s | 0 < s}
  one_mem' := show (0 : ℤ) < 1 from one_pos
  mul_mem' {a b} (ha : 0 < a) (hb : 0 < b) := show 0 < a * b from mul_pos ha hb

theorem Spos_le_primeCompl : Spos p ≤ (PLocal.P p).primeCompl := fun _ hs h =>
  hs.2 (Ideal.mem_span_singleton.mp h)

instance isLocalization_Spos_primeCompl :
    IsLocalization (PLocal.P p).primeCompl (Localization (Spos p)) :=
  IsLocalization.of_le_of_exists_dvd (Spos p) _ (Spos_le_primeCompl p) fun n hn => by
    have hn0 : n ≠ 0 := fun h => hn (h ▸ Ideal.zero_mem _)
    refine ⟨|n|, ⟨abs_pos.mpr hn0, fun h => hn ?_⟩, self_dvd_abs n⟩
    exact Ideal.mem_span_singleton.mpr ((dvd_abs _ _).mp h)

/-- `S⁻¹ℤ ≃ ℤ_{(p)}` for `S` the positive integers prime to `p`. -/
def equivPLocal : Localization (Spos p) ≃ₐ[ℤ] PLocal.R p :=
  IsLocalization.algEquiv (PLocal.P p).primeCompl _ _

instance isLocalization_Spositive_nonZeroDivisors :
    IsLocalization (nonZeroDivisors ℤ) (Localization Spositive) :=
  IsLocalization.of_le_of_exists_dvd Spositive _
    (fun s (hs : 0 < s) => mem_nonZeroDivisors_of_ne_zero (ne_of_gt hs)) fun n hn => by
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    exact ⟨|n|, show 0 < |n| from abs_pos.mpr hn0, self_dvd_abs n⟩

/-- `S⁻¹ℤ ≃ ℚ` for `S` all positive integers. -/
def equivRat : Localization Spositive ≃ₐ[ℤ] ℚ :=
  IsLocalization.algEquiv (nonZeroDivisors ℤ) _ _

end Specializations

/-! ### Local groups are modules over `S⁻¹𝕜` -/

section LocalModule

variable {𝕜 : Type*} [CommRing 𝕜] {S : Submonoid 𝕜} {B : Type*} [AddCommGroup B] [Module 𝕜 B]

theorem bijective_mkLinearMap (hB : IsLocal S B) :
    Function.Bijective (LocalizedModule.mkLinearMap S B) := by
  constructor
  · intro x y h
    obtain ⟨u, hu⟩ := (LocalizedModule.mk_eq (M := B)).mp h
    simp only [one_smul] at hu
    exact (hB u u.2).1 hu
  · intro z
    induction z using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨b', hb'⟩ := (hB s s.2).2 b
      refine ⟨b', ?_⟩
      change LocalizedModule.mk b' 1 = LocalizedModule.mk b s
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def] at hb' ⊢
      exact hb'

/-- The comparison `B ≃ S⁻¹B` for an `S`-local `B`. -/
def localEquiv (hB : IsLocal S B) : B ≃+ LocalizedModule S B :=
  AddEquiv.ofBijective (LocalizedModule.mkLinearMap S B).toAddMonoidHom (bijective_mkLinearMap hB)

/-- An `S`-local group is a module over `S⁻¹𝕜`. -/
abbrev localModule (hB : IsLocal S B) : Module (Localization S) B :=
  (localEquiv hB).module (Localization S)

end LocalModule

/-! ### The tensor commutor -/

end StableAdams.ArithmeticFractureSquare.LocalizationCalculus

end
