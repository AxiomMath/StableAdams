module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.FieldTheory.IsAlgClosed.AlgebraicClosureCharP
import StableAdams.GroupTheory.OrderOfElement
import StableAdams.FieldTheory.Finite.Cardinality
import StableAdams.FieldTheory.Finite.SimpleExtension
import StableAdams.Tactic.Extensions

@[expose] public section

namespace StableAdams

/-- Arithmetic Mathlib helpers used locally: `Nat.pow_le_pow_right`, `dvd_pow_self`,
`Nat.dvd_sub`, `Nat.dvd_one`, `Nat.Prime.coprime_iff_not_dvd`, `Nat.Coprime.coprime_dvd_left`;
`omega` is a local tactic. -/
theorem algebraicClosure_finiteField_unit_exponent (q : ℕ) [Fact q.Prime]
    (a : (AlgebraicClosure (ZMod q))ˣ) : ∃ d : ℕ, 0 < d ∧
      0 < q ^ d - 1 ∧
      a ^ (q ^ d - 1) = 1 ∧
      ¬ q ∣ q ^ d - 1 ∧
      Nat.Coprime (q ^ d - 1) q ∧
      orderOf a ∣ q ^ d - 1 ∧
      IsOfFinOrder a ∧
      0 < orderOf a ∧
      Nat.Coprime (orderOf a) q := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  set x : AlgebraicClosure (ZMod q) := (a : AlgebraicClosure (ZMod q)) with hx
  -- Project interface 1: algebraicity of the closure over `ZMod q`.
  have halg : Algebra.IsAlgebraic (ZMod q) (AlgebraicClosure (ZMod q)) :=
    (algebraicClosure_zmod_facts q).1
  -- Project interface 2: finiteness of the actual `(ZMod q)⟮x⟯` (both conjuncts used).
  obtain ⟨hmod, hfinite⟩ := finite_adjoin_singleton_of_isAlgebraic (F := ZMod q) x
    (halg.isAlgebraic x)
  haveI : Module.Finite (ZMod q) (IntermediateField.adjoin (ZMod q) {x}) := hmod
  haveI : Finite (IntermediateField.adjoin (ZMod q) {x}) := hfinite
  -- Project interface 3: cardinality `q ^ d` and Fermat equation for the subfield.
  obtain ⟨n, hn, hcard, hferm⟩ :=
    finiteField_card_eq_pow_and_pow_card_sub_one_eq_one
      (IntermediateField.adjoin (ZMod q) {x}) q
  have hd : 0 < n := hn
  set y : IntermediateField.adjoin (ZMod q) {x} :=
    ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)⟩ with hy
  have hy0 : y ≠ 0 := by
    intro h
    have : x = 0 := congrArg Subtype.val h
    exact a.ne_zero this
  have hyp := hferm y hy0
  have hxp : x ^ (q ^ n - 1) = 1 := by
    have := congrArg Subtype.val hyp
    simpa using this
  have hap : a ^ (q ^ n - 1) = 1 := by
    -- transport the value equation to the unit via `Units.val_pow_eq_pow_val` and `Units.ext`
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    simpa using hxp
  have hpos : 0 < q ^ n - 1 := by
    have : q ^ 1 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hd
    have : 2 ≤ q ^ n := by simp at *; omega
    omega
  have hnd : ¬ q ∣ q ^ n - 1 := by
    intro h
    have h2 : q ∣ q ^ n := dvd_pow_self q hd.ne'
    have : q ∣ 1 := by
      have h3 := (Nat.dvd_sub h2 h)
      have : q ^ n - (q ^ n - 1) = 1 := by omega
      rwa [this] at h3
    exact (Fact.out : q.Prime).one_lt.ne' (Nat.dvd_one.mp this)
  have hcop : Nat.Coprime (q ^ n - 1) q :=
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hnd).symm
  have hdvd : orderOf a ∣ q ^ n - 1 := orderOf_dvd_of_pow_eq_one_group a _ hap
  have hfin : IsOfFinOrder a := isOfFinOrder_of_pow_eq_one_of_pos a _ hpos hap
  exact ⟨n, hd, hpos, hap, hnd, hcop, hdvd, hfin, hfin.orderOf_pos,
    Nat.Coprime.coprime_dvd_left hdvd hcop⟩

end StableAdams
