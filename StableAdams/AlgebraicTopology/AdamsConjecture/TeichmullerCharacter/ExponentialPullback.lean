module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The exponential pullback of the Teichmüller character
-/

open Real

namespace StableAdams.ArithmeticFractureSquare

/-- The rescaled exponential `e(t) = exp(2πit)`, `ℝ → S¹`. -/
noncomputable def expCircle (t : ℝ) : Circle := Circle.exp (2 * π * t)

theorem expCircle_add (s t : ℝ) : expCircle (s + t) = expCircle s * expCircle t := by
  simp [expCircle, mul_add, Circle.exp_add]

theorem expCircle_zero : expCircle 0 = 1 := by simp [expCircle]

theorem expCircle_eq_one_iff (t : ℝ) : expCircle t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [expCircle, Circle.exp_eq_one]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by nlinarith [pi_pos]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

theorem expCircle_natCast_mul_pow (m : ℕ) (t : ℝ) : expCircle (m * t) = expCircle t ^ m := by
  induction m with
  | zero => simp [expCircle_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, expCircle_add, ih, pow_succ]

theorem expCircle_intCast (n : ℤ) : expCircle n = 1 := (expCircle_eq_one_iff _).mpr ⟨n, rfl⟩

theorem expCircle_surjective : Function.Surjective expCircle := by
  intro z
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * π), by rw [expCircle, mul_div_cancel₀ _ (by positivity)]; exact ht⟩

/-- `e` is the covering obtained by precomposing `Circle.exp` with multiplication by `2π`. -/
theorem isCoveringMap_expCircle : IsCoveringMap expCircle := by
  have h : (2 * π : ℝ) ≠ 0 := by positivity
  exact Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) h)

theorem continuous_expCircle : Continuous expCircle := isCoveringMap_expCircle.continuous

/-! ### The group `A_q` -/

variable (q : ℕ) [Fact q.Prime]

/-- `A_q = {a/m : q ∤ m} ⊂ ℚ`. -/
def Aq : AddSubgroup ℚ where
  carrier := {x | ¬ q ∣ x.den}
  zero_mem' := by simpa using (Fact.out : q.Prime).one_lt.ne'
  add_mem' := by
    intro x y hx hy h
    rcases (Nat.Prime.dvd_mul Fact.out).mp (h.trans (Rat.add_den_dvd x y)) with h | h
    exacts [hx h, hy h]
  neg_mem' := by intro x hx; simpa [Rat.neg_den] using hx

theorem mem_Aq_iff_den (x : ℚ) : x ∈ Aq q ↔ ¬ q ∣ x.den := Iff.rfl

theorem mem_Aq_iff (x : ℚ) :
    x ∈ Aq q ↔ ∃ a : ℤ, ∃ m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ x = a / m := by
  constructor
  · intro hx
    exact ⟨x.num, x.den, x.den_pos, hx, (Rat.num_div_den x).symm⟩
  · rintro ⟨a, m, hm, hqm, rfl⟩ h
    apply hqm
    have hd : ((a / m : ℚ).den : ℤ) ∣ (m : ℤ) := by
      simpa [Rat.divInt_eq_div] using Rat.den_dvd a m
    exact h.trans (Int.natCast_dvd_natCast.mp hd)

/-- The stage `A_m = (1/m)ℤ`. -/
def Astage (m : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples ((1 : ℚ) / m)

theorem mem_Astage_iff (m : ℕ) (x : ℚ) : x ∈ Astage m ↔ ∃ a : ℤ, x = a / m := by
  simp only [Astage, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, by ring⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, by ring⟩

theorem Astage_le_Aq {m : ℕ} (hm : 0 < m) (hqm : ¬ q ∣ m) : Astage m ≤ Aq q := by
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_Astage_iff m x).mp hx
  exact (mem_Aq_iff q _).mpr ⟨a, m, hm, hqm, rfl⟩

/-- Transition formula: `a/m = (d a)/n` when `n = m d`. -/
theorem Astage_transition {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (a : ℤ) :
    (a : ℚ) / m = ((d * a : ℤ) : ℚ) / ((m * d : ℕ) : ℚ) := by
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem Astage_mono {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    Astage m ≤ Astage n := by
  obtain ⟨d, rfl⟩ := h
  have hd : 0 < d := Nat.pos_of_mul_pos_left hn
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_Astage_iff m x).mp hx
  exact (mem_Astage_iff _ _).mpr ⟨d * a, Astage_transition hm hd a⟩

/-- The directed-union presentation of `A_q`. -/
theorem Aq_eq_iSup_Astage :
    (∀ x ∈ Aq q, ∃ m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ x ∈ Astage m) ∧
      (∀ m : ℕ, 0 < m → ¬ q ∣ m → Astage m ≤ Aq q) ∧
      (∀ m n : ℕ, ¬ q ∣ m → ¬ q ∣ n → ¬ q ∣ m * n) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → m ∣ n → Astage m ≤ Astage n) := by
  refine ⟨fun x hx => ?_, fun m hm hqm => Astage_le_Aq q hm hqm, fun m n hm hn h => ?_,
    fun m n hm hn h => Astage_mono hm hn h⟩
  · obtain ⟨a, m, hm, hqm, rfl⟩ := (mem_Aq_iff q x).mp hx
    exact ⟨m, hm, hqm, (mem_Astage_iff m _).mpr ⟨a, rfl⟩⟩
  · rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
    exacts [hm h, hn h]

/-! ### The pullback group `E_θ` -/

/-- `G_disc`: the group `\overline{𝔽}_q^×` with the discrete topology. -/
def Gdisc : Type := (Fqbar q)ˣ

noncomputable instance : CommGroup (Gdisc q) := inferInstanceAs (CommGroup (Fqbar q)ˣ)
instance : TopologicalSpace (Gdisc q) := ⊥
instance : DiscreteTopology (Gdisc q) := ⟨rfl⟩

variable {q}

namespace ComplexEmbedding

variable (E : ComplexEmbedding q)

/-- The character `θ_T : G_disc → S¹`. -/
noncomputable def thetaT : Gdisc q →* Circle := E.teichCircle

theorem thetaT_injective : Function.Injective E.thetaT := E.teichCircle_injective

/-- `E_θ = {(a, g) ∈ ℝ × G_disc : e(a) = θ_T(g)}`, written additively, with the subspace
topology of `ℝ × G_disc`. -/
def pullback : AddSubgroup (ℝ × Additive (Gdisc q)) where
  carrier := {x | expCircle x.1 = E.thetaT x.2.toMul}
  zero_mem' := by simp [expCircle_zero]
  add_mem' := by
    rintro ⟨a, g⟩ ⟨b, h⟩ (ha : expCircle a = _) (hb : expCircle b = _)
    change expCircle (a + b) = E.thetaT (g.toMul * h.toMul)
    rw [expCircle_add, ha, hb, map_mul]
  neg_mem' := by
    rintro ⟨a, g⟩ (ha : expCircle a = _)
    change expCircle (-a) = E.thetaT (g.toMul)⁻¹
    rw [map_inv, ← ha, ← mul_eq_one_iff_eq_inv, ← expCircle_add, neg_add_cancel, expCircle_zero]

theorem mem_pullback (x : ℝ × Additive (Gdisc q)) :
    x ∈ E.pullback ↔ expCircle x.1 = E.thetaT x.2.toMul := Iff.rfl

theorem exists_thetaT_eq_expCircle {r : ℚ} (hr : r ∈ Aq q) :
    ∃ g : Gdisc q, E.thetaT g = expCircle r := by
  obtain ⟨a, m, hm, hqm, rfl⟩ := (mem_Aq_iff q r).mp hr
  have hpow : expCircle ((a / m : ℚ) : ℝ) ^ m = 1 := by
    rw [← expCircle_natCast_mul_pow]
    have : (m : ℝ) * ((a / m : ℚ) : ℝ) = a := by
      push_cast; field_simp
    rw [this, expCircle_intCast]
  have hmem : Circle.toUnits (expCircle ((a / m : ℚ) : ℝ)) ∈ E.teich.range := by
    rw [E.teich_range, mem_primeToRootsOfUnity]
    exact ⟨m, hm, hqm, by rw [← map_pow, hpow, map_one]⟩
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, Circle.ext (congrArg Units.val hg)⟩

/-- The section `A_q → E_θ`, `r ↦ (r, g_r)`. -/
noncomputable def ofAq : Aq q →+ E.pullback where
  toFun r := ⟨(((r : ℚ) : ℝ), Additive.ofMul (E.exists_thetaT_eq_expCircle r.2).choose),
    (E.exists_thetaT_eq_expCircle r.2).choose_spec.symm⟩
  map_zero' := by
    ext
    · simp
    · apply E.thetaT_injective
      simp only [ZeroMemClass.coe_zero, Prod.snd_zero, toMul_zero, map_one]
      refine (E.exists_thetaT_eq_expCircle (0 : Aq q).2).choose_spec.trans ?_
      simp [expCircle_zero]
  map_add' r s := by
    ext
    · simp
    · apply E.thetaT_injective
      simp only [AddMemClass.coe_add, Prod.snd_add, toMul_add, map_mul]
      refine (E.exists_thetaT_eq_expCircle (r + s).2).choose_spec.trans ?_
      change _ = E.thetaT (E.exists_thetaT_eq_expCircle r.2).choose *
        E.thetaT (E.exists_thetaT_eq_expCircle s.2).choose
      rw [(E.exists_thetaT_eq_expCircle r.2).choose_spec,
        (E.exists_thetaT_eq_expCircle s.2).choose_spec]
      push_cast
      exact expCircle_add _ _

@[simp] theorem ofAq_fst (r : Aq q) : (E.ofAq r : ℝ × Additive (Gdisc q)).1 = ((r : ℚ) : ℝ) :=
  rfl

theorem thetaT_ofAq_snd (r : Aq q) :
    E.thetaT (E.ofAq r : ℝ × Additive (Gdisc q)).2.toMul = expCircle ((r : ℚ) : ℝ) :=
  (E.exists_thetaT_eq_expCircle r.2).choose_spec

theorem ofAq_bijective : Function.Bijective E.ofAq := by
  constructor
  · intro r s h
    have := congrArg (fun x : E.pullback => (x : ℝ × Additive (Gdisc q)).1) h
    simp only [ofAq_fst, Rat.cast_inj] at this
    exact Subtype.ext this
  · rintro ⟨⟨t, g⟩, hx⟩
    rw [mem_pullback] at hx
    obtain ⟨m, hm, hqm, hg⟩ := E.teich_pow_eq_one_prime_to_q g.toMul
    have h1 : expCircle (m * t) = 1 := by
      rw [expCircle_natCast_mul_pow, hx]
      rw [← map_pow]
      have : g.toMul ^ m = 1 := E.teich_injective
        (show E.teich ((show (Fqbar q)ˣ from g.toMul) ^ m) = E.teich 1 by
          rw [map_pow, hg, map_one])
      rw [this, map_one]
    obtain ⟨n, hn⟩ := (expCircle_eq_one_iff _).mp h1
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have ht : t = ((n / m : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    refine ⟨⟨n / m, (mem_Aq_iff q _).mpr ⟨n, m, hm, hqm, rfl⟩⟩, ?_⟩
    ext
    · simp [ht]
    · apply E.thetaT_injective
      rw [E.thetaT_ofAq_snd]
      change _ = E.thetaT g.toMul
      rw [← hx, ht]

/-- Projection to the real coordinate identifies `E_θ` with `A_q`. -/
noncomputable def pullbackEquivAq : E.pullback ≃+ Aq q :=
  (AddEquiv.ofBijective E.ofAq E.ofAq_bijective).symm

end ComplexEmbedding

end StableAdams.ArithmeticFractureSquare
