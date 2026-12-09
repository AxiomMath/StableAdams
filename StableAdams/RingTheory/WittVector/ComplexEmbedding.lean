module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import StableAdams.RingTheory.WittVector.CoeffBijective
import StableAdams.RingTheory.Localization.FractionRingCardinality
import StableAdams.RingTheory.WittVector.CharZero
import StableAdams.RingTheory.WittVector.Domain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Cardinal

theorem witt_complex_coefficient_argument_r1 (q : ℕ) [Fact q.Prime] :
    let k := AlgebraicClosure (ZMod q)
    Finite (ZMod q) ∧ IsAlgClosure (ZMod q) k ∧ CharP k q ∧ PerfectRing k q ∧
    Countable k ∧ (0 : k) ≠ 1 ∧ 2 ≤ #k ∧ #k ≤ ℵ₀ ∧
    𝔠 ≤ #k ^ ℵ₀ ∧ #k ^ ℵ₀ ≤ 𝔠 ∧ #(ℕ → k) = #k ^ ℵ₀ ∧
    #(WittVector q k) = 𝔠 ∧
    ∃ c : WittVector q k ≃ (ℕ → k),
      c.toFun = WittVector.coeff ∧ c.invFun = WittVector.mk q ∧
      (∀ w : WittVector q k, WittVector.mk q w.coeff = w) ∧
      (∀ a : ℕ → k, (WittVector.mk q a).coeff = a) ∧
      #(WittVector q k) = #(ℕ → k) := by
  let k := AlgebraicClosure (ZMod q)
  have finiteBase : Finite (ZMod q) := inferInstance
  have baseBound : #(ZMod q) ≤ ℵ₀ := mk_lt_aleph0.le
  have upper : #k ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod q) k).trans (max_le baseBound le_rfl)
  have lower : 2 ≤ #k := two_le_iff.mpr ⟨0, 1, zero_ne_one⟩
  have sequenceLower : 𝔠 ≤ #k ^ ℵ₀ := by
    rw [← two_power_aleph0]
    exact power_le_power_right lower
  have sequenceUpper : #k ^ ℵ₀ ≤ 𝔠 := by
    rw [← continuum_power_aleph0]
    exact power_le_power_right (upper.trans aleph0_le_continuum)
  have sequence : #(ℕ → k) = #k ^ ℵ₀ := by
    rw [mk_arrow, mk_nat, lift_aleph0, lift_id]
  let c : WittVector q k ≃ (ℕ → k) :=
    { toFun := WittVector.coeff
      invFun := WittVector.mk q
      left_inv := (algebraic_witt_whole_r1 k q).1
      right_inv := (algebraic_witt_whole_r1 k q).2.1 }
  have carrier : #(WittVector q k) = #(ℕ → k) := mk_congr c
  exact ⟨finiteBase, inferInstance, inferInstance, IsAlgClosed.perfectRing k q,
    mk_le_aleph0_iff.mp upper, zero_ne_one, lower, upper, sequenceLower, sequenceUpper,
    sequence, carrier.trans (sequence.trans (le_antisymm sequenceUpper sequenceLower)),
    c, rfl, rfl, (algebraic_witt_whole_r1 k q).1, (algebraic_witt_whole_r1 k q).2.1,
    carrier⟩

theorem witt_complex_embedding_argument_r1 (q : ℕ) [Fact q.Prime] :
    let k := AlgebraicClosure (ZMod q)
    let W := WittVector q k
    let K := FractionRing W
    let L := AlgebraicClosure K
    ∃ e : L ≃+* ℂ, ∃ f : W →+* ℂ,
      f = e.toRingHom.comp ((algebraMap K L).comp (algebraMap W K)) ∧
      (∀ w : W, f w = e (algebraMap K L (algebraMap W K w))) ∧
      Function.Injective f ∧ f 1 = 1 ∧ f 0 = 0 ∧
      (∀ x y : W, f (x + y) = f x + f y) ∧
      (∀ x y : W, f (x * y) = f x * f y) ∧
      IsDomain W ∧ CharZero W ∧ CharZero K ∧ CharZero L ∧
      Function.Injective (algebraMap W K) ∧ Function.Injective (algebraMap K L) ∧
      IsFractionRing W K ∧ IsAlgClosure K L ∧ Algebra.IsAlgebraic K L ∧
      IsAlgClosed L ∧ CharZero ℂ ∧ IsAlgClosed ℂ ∧
      #W = 𝔠 ∧ #K = #W ∧ #K = 𝔠 ∧
      𝔠 ≤ #L ∧ #L ≤ max #K ℵ₀ ∧ max #K ℵ₀ = 𝔠 ∧
      #L = 𝔠 ∧ #ℂ = 𝔠 ∧ #L = #ℂ ∧
      (ℵ₀ : Cardinal.{0}) < 𝔠 ∧ ℵ₀ < #L ∧ Nonempty (L ≃ ℂ) := by
  let k := AlgebraicClosure (ZMod q)
  let W := WittVector q k
  let K := FractionRing W
  let L := AlgebraicClosure K
  have domain : IsDomain W := StableAdams.witt_integral_domain q k
  have charW : CharZero W := StableAdams.witt_charZero q k
  have injectWK : Function.Injective (algebraMap W K) :=
    (fraction_injection_whole_r1.1 W K).1
  have charK : CharZero K := (fraction_injection_whole_r1.1 W K).2 charW
  have injectKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have charL : CharZero L := charZero_of_injective_algebraMap injectKL
  have cardinalW : #W = 𝔠 :=
    (witt_complex_coefficient_argument_r1 q).2.2.2.2.2.2.2.2.2.2.2.1
  have cardinalKW : #K = #W := fraction_cardinality_whole_r1.{0, 0}.1 W
  have cardinalK : #K = 𝔠 := cardinalKW.trans cardinalW
  have lowerL : 𝔠 ≤ #L := cardinalK ▸ mk_le_of_injective injectKL
  have algebraicUpper : #L ≤ max #K ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max K L
  have maxCardinal : max #K ℵ₀ = 𝔠 := by
    rw [cardinalK, max_eq_left aleph0_le_continuum]
  have cardinalL : #L = 𝔠 := le_antisymm (algebraicUpper.trans_eq maxCardinal) lowerL
  have sameCardinal : #L = #ℂ := cardinalL.trans mk_complex.symm
  have uncountableL : ℵ₀ < #L := cardinalL ▸ aleph0_lt_continuum
  have equipotent : Nonempty (L ≃ ℂ) := lift_mk_eq'.mp (by simpa using sameCardinal)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero uncountableL equipotent
  let f : W →+* ℂ := e.toRingHom.comp ((algebraMap K L).comp (algebraMap W K))
  have injective : Function.Injective f := e.injective.comp (injectKL.comp injectWK)
  exact ⟨e, f, rfl, fun _ ↦ rfl, injective, f.map_one, f.map_zero, f.map_add, f.map_mul,
    domain, charW, charK, charL, injectWK, injectKL, inferInstance, inferInstance,
    inferInstance, inferInstance, Complex.instCharZero, Complex.isAlgClosed,
    cardinalW, cardinalKW, cardinalK, lowerL, algebraicUpper, maxCardinal, cardinalL,
    mk_complex, sameCardinal, aleph0_lt_continuum, uncountableL, equipotent⟩

theorem witt_complex_embedding_whole_r1 (q : ℕ) [Fact q.Prime] :
    ∃ f : WittVector q (AlgebraicClosure (ZMod q)) →+* ℂ, Function.Injective f := by
  obtain ⟨_, f, _, _, injective, _⟩ := witt_complex_embedding_argument_r1 q
  exact ⟨f, injective⟩
