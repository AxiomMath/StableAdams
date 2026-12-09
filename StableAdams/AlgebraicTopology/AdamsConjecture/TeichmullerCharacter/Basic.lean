module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.WittComplexEmbedding
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import StableAdams.FieldTheory.IsAlgClosed.AlgebraicClosureUnitOrder
import StableAdams.RingTheory.WittVector.FrobeniusTeichmuller
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller character `\overline{𝔽}_q^× → ℂ^×`
-/

namespace StableAdams.ArithmeticFractureSquare

variable {q : ℕ} [Fact q.Prime]

/-- The prime-to-`q` roots of unity `μ_{q'} ⊂ ℂ^×`. -/
def primeToRootsOfUnity (q : ℕ) [Fact q.Prime] : Subgroup ℂˣ where
  carrier := {z | ∃ m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ z ^ m = 1}
  one_mem' := ⟨1, one_pos, fun h => (Fact.out : q.Prime).one_lt.ne' (Nat.dvd_one.mp h), one_pow _⟩
  mul_mem' := by
    rintro a b ⟨m, hm, hqm, ha⟩ ⟨n, hn, hqn, hb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, fun h => ?_, ?_⟩
    · rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
      exacts [hqm h, hqn h]
    · rw [mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm, pow_mul, hb, one_pow]
  inv_mem' := by
    rintro a ⟨m, hm, hqm, ha⟩
    exact ⟨m, hm, hqm, by rw [inv_pow, ha, inv_one]⟩

theorem mem_primeToRootsOfUnity (q : ℕ) [Fact q.Prime] (z : ℂˣ) :
    z ∈ primeToRootsOfUnity q ↔ ∃ m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ z ^ m = 1 := Iff.rfl

namespace ComplexEmbedding

variable (E : ComplexEmbedding q)

/-- The multiplicative map `a ↦ ι([a])`, `\overline{𝔽}_q → ℂ`. -/
noncomputable def teichmullerMonoidHom : Fqbar q →* ℂ :=
  E.ι.toMonoidHom.comp (WittVector.teichmuller q)

/-- The Teichmüller character `j : \overline{𝔽}_q^× → ℂ^×`, `j(a) = ι([a])`. -/
noncomputable def teich : (Fqbar q)ˣ →* ℂˣ := Units.map E.teichmullerMonoidHom

@[simp] theorem teich_val (a : (Fqbar q)ˣ) :
    (E.teich a : ℂ) = E.ι (WittVector.teichmuller q (a : Fqbar q)) := rfl

theorem teich_injective : Function.Injective E.teich := by
  intro a b h
  have h' := congrArg Units.val h
  simp only [teich_val] at h'
  have := congrArg (fun w => WittVector.coeff w 0) (E.injective h')
  simp only [WittVector.teichmuller_coeff_zero] at this
  exact Units.ext this

theorem teich_pow_eq_one_prime_to_q (a : (Fqbar q)ˣ) :
    ∃ m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ E.teich a ^ m = 1 := by
  obtain ⟨d, -, hpos, hpow, hnd, -⟩ := StableAdams.algebraicClosure_finiteField_unit_exponent q a
  exact ⟨q ^ d - 1, hpos, hnd, by rw [← map_pow, hpow, map_one]⟩

theorem ψ_teich (a : (Fqbar q)ˣ) :
    E.ψ (E.teich a : ℂ) = (E.teich (a ^ q) : ℂ) ∧
      (E.teich (a ^ q) : ℂ) = (E.teich a : ℂ) ^ q := by
  refine ⟨?_, by rw [map_pow, Units.val_pow_eq_pow_val]⟩
  rw [teich_val, ψ_ι, wittFrobenius_apply, StableAdams.WittFrobeniusTeichmuller.witt_frobenius_teichmuller,
    map_pow, map_pow, Units.val_pow_eq_pow_val, teich_val]

/-! ### The exact torsion image -/

theorem neZero_cast_fqbar {m : ℕ} (hqm : ¬ q ∣ m) : NeZero ((m : ℕ) : Fqbar q) :=
  ⟨fun h => hqm ((CharP.cast_eq_zero_iff (Fqbar q) q m).mp h)⟩

/-- The restriction of the Teichmüller character to `m`-th roots of unity. -/
noncomputable def teichRoots (m : ℕ) : rootsOfUnity m (Fqbar q) →* rootsOfUnity m ℂ :=
  (E.teich.comp (rootsOfUnity m (Fqbar q)).subtype).codRestrict _ fun ζ => by
    simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
      mem_rootsOfUnity]
    rw [← map_pow, (mem_rootsOfUnity _ _).mp ζ.2, map_one]

@[simp] theorem teichRoots_val (m : ℕ) (ζ : rootsOfUnity m (Fqbar q)) :
    ((E.teichRoots m ζ : ℂˣ)) = E.teich ζ := rfl

theorem teichRoots_bijective {m : ℕ} (hm : 0 < m) (hqm : ¬ q ∣ m) :
    Function.Bijective (E.teichRoots m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have := neZero_cast_fqbar (q := q) hqm
  have hinj : Function.Injective (E.teichRoots m) := fun a b h =>
    Subtype.ext (E.teich_injective (congrArg Subtype.val h))
  refine hinj.bijective_of_nat_card_le ?_
  rw [Complex.card_rootsOfUnity, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

theorem teich_range : E.teich.range = primeToRootsOfUnity q := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact (mem_primeToRootsOfUnity q _).mpr (E.teich_pow_eq_one_prime_to_q a)
  · rw [mem_primeToRootsOfUnity]
    rintro ⟨m, hm, hqm, hz⟩
    obtain ⟨ζ, hζ⟩ := (E.teichRoots_bijective hm hqm).2 ⟨z, (mem_rootsOfUnity _ _).mpr hz⟩
    exact ⟨ζ, congrArg Subtype.val hζ⟩

theorem norm_teich (a : (Fqbar q)ˣ) : ‖(E.teich a : ℂ)‖ = 1 := by
  obtain ⟨m, hm, -, h⟩ := E.teich_pow_eq_one_prime_to_q a
  refine Complex.norm_eq_one_of_pow_eq_one ?_ hm.ne'
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- The Teichmüller character `θ_T : G → T = S¹`. -/
noncomputable def teichCircle : (Fqbar q)ˣ →* Circle where
  toFun a := ⟨(E.teich a : ℂ), mem_sphere_zero_iff_norm.mpr (E.norm_teich a)⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := by
    apply Circle.ext
    change ((E.teich (a * b) : ℂˣ) : ℂ) = (E.teich a : ℂ) * (E.teich b : ℂ)
    rw [map_mul, Units.val_mul]

@[simp] theorem teichCircle_coe (a : (Fqbar q)ˣ) : ((E.teichCircle a : Circle) : ℂ) = E.teich a :=
  rfl

theorem teichCircle_injective : Function.Injective E.teichCircle := fun _ _ h =>
  E.teich_injective (Units.ext (congrArg (fun z : Circle => (z : ℂ)) h))

end ComplexEmbedding

end StableAdams.ArithmeticFractureSquare
