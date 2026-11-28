module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.InterleavedSumMinor
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.PhaseConjugation
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.InjectiveReindex
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Cartan law for exterior powers of actual classes

**`lamS_add`**: for classes `u, v` of locally constant rank on a compact space,
`λᵏ (u + v) = ∑_{i ≤ k} λⁱ u · λ^{k-i} v` in the semiring `VectS X`.

The proof is geometric and explicit:

* `cartR`: the nested sum representative `(…((0 ⊕ T₀) ⊕ T₁) ⊕ …) ⊕ T_{m-1}` of the partial sums, `T_i = λⁱ f ⊗ λ^{k-i} g`,
  with values `rv` (`rv_pow`: the term `i` sits at the coordinates `2^{m-1-i}(2c+1)`);
* the coordinate map `cartσ`: a `k`-subset `S` goes to `2^{k-i} (2·pair(code evA S, code odB S) + 1)`,
  `i = |evA S|`, other coordinates to `2^{k+1}(2s+1)`; it is injective (`cartσ_injective`);
* the shuffle signs `sgnS` are removed by the phase homotopy (`homotopic_phase`), and the interleaved minors are
  the products of minors (`det_il_eq`, `det_il_zero`);
* `homotopic_of_inj` identifies the sign-corrected `λᵏ(f ⊕ g)` with the nested sum; ranks agree by Vandermonde.
-/

noncomputable section

open Matrix Function Equiv StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-! ### Odd decompositions -/

theorem two_mul_pow (e x : ℕ) : 2 ^ (e + 1) * x = 2 * (2 ^ e * x) := by ring

theorem two_pow_odd_inj {e e' c c' : ℕ} (h : 2 ^ e * (2 * c + 1) = 2 ^ e' * (2 * c' + 1)) : e = e' ∧ c = c' := by
  induction e generalizing e' with
  | zero =>
    rcases e' with _ | e'
    · simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
    · rw [pow_zero, one_mul, two_mul_pow] at h; omega
  | succ e ih =>
    rcases e' with _ | e'
    · rw [pow_zero, one_mul, two_mul_pow] at h; omega
    · rw [two_mul_pow, two_mul_pow] at h
      obtain ⟨h1, h2⟩ := ih (by omega : 2 ^ e * (2 * c + 1) = 2 ^ e' * (2 * c' + 1))
      exact ⟨by omega, h2⟩

theorem exists_two_pow_odd {n : ℕ} (hn : n ≠ 0) : ∃ e c, n = 2 ^ e * (2 * c + 1) := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨c, rfl⟩ := hm
  exact ⟨e, c, by ring⟩

/-! ### Codes and sets -/

/-- The code of a finite subset of `ℕ`. -/
abbrev code (X : Finset ℕ) : ℕ := Finset.equivBitIndices.symm X

theorem fs_code (X : Finset ℕ) : fs (code X) = X := Finset.equivBitIndices.apply_symm_apply X

theorem code_fs (n : ℕ) : code (fs n) = n := Finset.equivBitIndices.symm_apply_apply n

theorem orderEmb_congr {X Y : Finset ℕ} (e : X = Y) {i : ℕ} (h : X.card = i) (h' : Y.card = i) :
    X.orderEmbOfFin h = Y.orderEmbOfFin h' := by subst e; rfl

theorem extZ_eq_det (i : ℕ) (A : ℕ → ℕ → ℂ) {a b : ℕ} (ha : (fs a).card = i) (hb : (fs b).card = i) :
    extZ i A a b = (Matrix.of fun x y : Fin i => A ((fs a).orderEmbOfFin ha x) ((fs b).orderEmbOfFin hb y)).det := by
  rw [extZ, dite_eq_left ⟨ha, hb⟩]

theorem extZ_of_card_left (i : ℕ) (A : ℕ → ℕ → ℂ) {a : ℕ} (b : ℕ) (ha : (fs a).card ≠ i) : extZ i A a b = 0 := by
  rw [extZ, dite_eq_right fun h => ha h.1]

theorem extZ_of_card_right (i : ℕ) (A : ℕ → ℕ → ℂ) (a : ℕ) {b : ℕ} (hb : (fs b).card ≠ i) : extZ i A a b = 0 := by
  rw [extZ, dite_eq_right fun h => hb h.2]

/-- The set with prescribed even and odd parts. -/
def mergeS (P Q : Finset ℕ) : Finset ℕ := P.image (fun a => 2 * a) ∪ Q.image (fun b => 2 * b + 1)

theorem evA_mergeS (P Q : Finset ℕ) : evA (mergeS P Q) = P := by
  ext a; simp [mergeS]; omega

theorem odB_mergeS (P Q : Finset ℕ) : odB (mergeS P Q) = Q := by
  ext a; simp [mergeS]; omega

theorem card_mergeS (P Q : Finset ℕ) : (mergeS P Q).card = P.card + Q.card := by
  have := card_evA_add (mergeS P Q)
  rw [evA_mergeS, odB_mergeS] at this; omega

theorem eq_of_parts {S S' : Finset ℕ} (h1 : evA S = evA S') (h2 : odB S = odB S') : S = S' := by
  ext x
  rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩
  · have := congrArg (a ∈ ·) h1; simpa using this
  · have := congrArg (a ∈ ·) h2; simpa using this

/-! ### The coordinate map -/

variable (k : ℕ)

/-- **The Cartan coordinate map.** -/
def cartσ (s : ℕ) : ℕ :=
  if (fs s).card = k then 2 ^ (k - (evA (fs s)).card) * (2 * Nat.pair (code (evA (fs s))) (code (odB (fs s))) + 1)
  else 2 ^ (k + 1) * (2 * s + 1)

theorem evA_card_le {s : ℕ} (h : (fs s).card = k) : (evA (fs s)).card ≤ k := by
  have := card_evA_add (fs s); omega

theorem cartσ_injective : Injective (cartσ k) := by
  intro s t hst
  unfold cartσ at hst
  split_ifs at hst with hs ht ht
  · obtain ⟨he, hc⟩ := two_pow_odd_inj hst
    have hi := evA_card_le k hs
    have hi' := evA_card_le k ht
    have hp := congrArg Nat.unpair hc
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    have h1 : evA (fs s) = evA (fs t) := Finset.equivBitIndices.symm.injective hp.1
    have h2 : odB (fs s) = odB (fs t) := Finset.equivBitIndices.symm.injective hp.2
    have := eq_of_parts h1 h2
    rw [← code_fs s, ← code_fs t, this]
  · have := (two_pow_odd_inj hst).1; have := evA_card_le k hs; omega
  · have := (two_pow_odd_inj hst).1; have := evA_card_le k ht; omega
  · have := (two_pow_odd_inj hst).2; omega

/-! ### The nested sum -/

/-- A Cartan term. -/
def termZ (i : ℕ) (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := tensZ (extZ i A) (extZ (k - i) B)

/-- The values of the nested partial sums. -/
def rv (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0 => fun _ _ => 0
  | m + 1 => ilGfun (rv A B m) (termZ k m A B)

theorem rv_zero_left (A B : ℕ → ℕ → ℂ) : ∀ m j, rv k A B m 0 j = 0
  | 0, _ => rfl
  | m + 1, j => by
    simp only [rv, ilGfun, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    split_ifs
    · exact rv_zero_left A B m _
    · rfl

theorem rv_zero_right (A B : ℕ → ℕ → ℂ) : ∀ m i, rv k A B m i 0 = 0
  | 0, _ => rfl
  | m + 1, i => by
    simp only [rv, ilGfun, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    split_ifs
    · exact rv_zero_right A B m _
    · rfl

theorem rv_pow (A B : ℕ → ℕ → ℂ) : ∀ (m e c e' c' : ℕ),
    rv k A B m (2 ^ e * (2 * c + 1)) (2 ^ e' * (2 * c' + 1)) =
      if e = e' ∧ e < m then termZ k (m - 1 - e) A B c c' else 0
  | 0, _, _, _, _ => by simp [rv]
  | m + 1, e, c, e', c' => by
    simp only [rv, ilGfun]
    rcases e with _ | e <;> rcases e' with _ | e'
    · simp only [pow_zero, one_mul, show (2 * c + 1) % 2 = 1 by omega, show (2 * c' + 1) % 2 = 1 by omega,
        one_ne_zero, ↓reduceIte, show (2 * c + 1) / 2 = c by omega, show (2 * c' + 1) / 2 = c' by omega, true_and,
        Nat.zero_lt_succ, Nat.sub_zero, Nat.add_sub_cancel]
    · have h2 : (2 ^ (e' + 1) * (2 * c' + 1)) % 2 = 0 := by rw [two_mul_pow]; omega
      simp [show (2 * c + 1) % 2 = 1 by omega, h2]
    · have h2 : (2 ^ (e + 1) * (2 * c + 1)) % 2 = 0 := by rw [two_mul_pow]; omega
      simp [show (2 * c' + 1) % 2 = 1 by omega, h2]
    · have h1 : (2 ^ (e + 1) * (2 * c + 1)) % 2 = 0 := by rw [two_mul_pow]; omega
      have h2 : (2 ^ (e' + 1) * (2 * c' + 1)) % 2 = 0 := by rw [two_mul_pow]; omega
      have d1 : 2 ^ (e + 1) * (2 * c + 1) / 2 = 2 ^ e * (2 * c + 1) := by rw [two_mul_pow]; omega
      have d2 : 2 ^ (e' + 1) * (2 * c' + 1) / 2 = 2 ^ e' * (2 * c' + 1) := by rw [two_mul_pow]; omega
      rw [ite_eq_left h1, ite_eq_left h2, d1, d2, rv_pow A B m e c e' c']
      by_cases hee : e = e' <;> by_cases hem : e < m
      · rw [ite_eq_left ⟨hee, hem⟩, ite_eq_left ⟨by omega, by omega⟩]
        congr 1; omega
      · rw [ite_eq_right (fun h => hem h.2), ite_eq_right (fun h => hem (by omega))]
      · rw [ite_eq_right (fun h => hee h.1), ite_eq_right (fun h => hee (by omega))]
      · rw [ite_eq_right (fun h => hee h.1), ite_eq_right (fun h => hee (by omega))]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The nested sum representative of the partial Cartan sums. -/
def cartR (f g : C(X, MS)) : ℕ → C(X, MS)
  | 0 => zeroS
  | m + 1 => sumS (cartR f g m) (tensS ((lamMS m).comp f) ((lamMS (k - m)).comp g))

theorem cartR_val (f g : C(X, MS)) (x : X) : ∀ m, (cartR k f g m x).2.1 = rv k (f x).2.1 (g x).2.1 m
  | 0 => rfl
  | m + 1 => by
    change ilGfun (cartR k f g m x).2.1 (tensZ (extZ m (f x).2.1) (extZ (k - m) (g x).2.1)) = _
    rw [cartR_val f g x m]; rfl

theorem cartR_rank (f g : C(X, MS)) (x : X) : ∀ m,
    (cartR k f g m x).1 = ∑ i ∈ Finset.range m, (f x).1.choose i * (g x).1.choose (k - i)
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, ← cartR_rank f g x m]; rfl

theorem cartR_class (f g : C(X, MS)) : ∀ m,
    (⟦cartR k f g m⟧ : VectS X) = ∑ i ∈ Finset.range m, lamS i ⟦f⟧ * lamS (k - i) ⟦g⟧
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, ← cartR_class f g m]; rfl

/-! ### The sign correction -/

/-- The flip set of the shuffle signs. -/
def cartFl (s : ℕ) : Bool := if h : (fs s).card = k then decide (sgnS (fs s) h = -1) else false

theorem sgnS_pm (S : Finset ℕ) {k : ℕ} (h : S.card = k) : sgnS S h = 1 ∨ sgnS S h = -1 := by
  unfold sgnS
  rcases Int.units_eq_one_or (Perm.sign ((shufI S h rfl).trans (stdSh _ k (le_of_evA h rfl)).symm)) with e | e <;>
    simp [e]

theorem sg_cartFl {s : ℕ} (h : (fs s).card = k) : sg (cartFl k) s = sgnS (fs s) h := by
  unfold sg cartFl
  rw [dite_eq_left h]
  rcases sgnS_pm (fs s) h with e | e
  · rw [e]; norm_num
  · rw [e]; simp

theorem sq_cancel (a b D : ℂ) (ha : a * a = 1) (hb : b * b = 1) : D = a * (a * b * D) * b := by
  linear_combination (-(b * b * D)) * ha + (-D) * hb

theorem sgnS_sq (S : Finset ℕ) {k : ℕ} (h : S.card = k) : sgnS S h * sgnS S h = 1 := by
  rcases sgnS_pm S h with e | e <;> simp [e]

/-! ### The identification of values -/

theorem cartσ_valid {s : ℕ} (hs : (fs s).card = k) :
    cartσ k s = 2 ^ (k - (evA (fs s)).card) * (2 * Nat.pair (code (evA (fs s))) (code (odB (fs s))) + 1) := by
  rw [cartσ, ite_eq_left hs]

theorem cartσ_junk {s : ℕ} (hs : (fs s).card ≠ k) : cartσ k s = 2 ^ (k + 1) * (2 * s + 1) := by
  rw [cartσ, ite_eq_right hs]

theorem termZ_parts (A B : ℕ → ℕ → ℂ) (S T : Finset ℕ) {i : ℕ} (hS : S.card = k) (hT : T.card = k)
    (hi : (evA S).card = i) (hi' : (evA T).card = i) :
    termZ k i A B (Nat.pair (code (evA S)) (code (odB S))) (Nat.pair (code (evA T)) (code (odB T))) =
      (Matrix.of fun a b : Fin i => A ((evA S).orderEmbOfFin hi a) ((evA T).orderEmbOfFin hi' b)).det *
        (Matrix.of fun a b : Fin (k - i) =>
          B ((odB S).orderEmbOfFin (card_odB hS hi) a) ((odB T).orderEmbOfFin (card_odB hT hi') b)).det := by
  unfold termZ tensZ
  simp only [Nat.unpair_pair]
  rw [extZ_eq_det i A (by rw [fs_code]; exact hi) (by rw [fs_code]; exact hi'),
    extZ_eq_det (k - i) B (by rw [fs_code]; exact card_odB hS hi) (by rw [fs_code]; exact card_odB hT hi')]
  rw [orderEmb_congr (fs_code (evA S)) _ hi, orderEmb_congr (fs_code (evA T)) _ hi',
    orderEmb_congr (fs_code (odB S)) _ (card_odB hS hi), orderEmb_congr (fs_code (odB T)) _ (card_odB hT hi')]

/-- **The values of the sign-corrected `λᵏ(A ⊕ B)` at `cartσ` coordinates.** -/
theorem rv_cartσ (A B : ℕ → ℕ → ℂ) (s t : ℕ) :
    rv k A B (k + 1) (cartσ k s) (cartσ k t) =
      sg (cartFl k) s * extZ k (ilGfun A B) s t * sg (cartFl k) t := by
  by_cases hs : (fs s).card = k <;> by_cases ht : (fs t).card = k
  · rw [cartσ_valid k hs, cartσ_valid k ht, rv_pow, sg_cartFl k hs, sg_cartFl k ht,
      extZ_eq_det k _ hs ht]
    have hi := evA_card_le k hs
    have hi' := evA_card_le k ht
    by_cases he : (evA (fs s)).card = (evA (fs t)).card
    · rw [ite_eq_left ⟨by omega, by omega⟩, show k + 1 - 1 - (k - (evA (fs s)).card) = (evA (fs s)).card by omega,
        det_il_eq A B (fs s) (fs t) hs ht rfl he.symm, termZ_parts k A B (fs s) (fs t) hs ht rfl he.symm]
      exact sq_cancel _ _ _ (sgnS_sq (fs s) hs) (sgnS_sq (fs t) ht)
    · rw [ite_eq_right (fun h => he (by omega)), det_il_zero A B (fs s) (fs t) hs ht he]
      ring
  · rw [cartσ_valid k hs, cartσ_junk k ht, rv_pow, ite_eq_right (fun h => by have := evA_card_le k hs; omega),
      extZ_of_card_right k _ s ht]
    ring
  · rw [cartσ_junk k hs, cartσ_valid k ht, rv_pow, ite_eq_right (fun h => by have := evA_card_le k ht; omega),
      extZ_of_card_left k _ t hs]
    ring
  · rw [cartσ_junk k hs, cartσ_junk k ht, rv_pow, ite_eq_right (fun h => by omega), extZ_of_card_left k _ t hs]
    ring

theorem termZ_cards (m : ℕ) (A B : ℕ → ℕ → ℂ) {c₁ c₂ : ℕ} (h : termZ k m A B c₁ c₂ ≠ 0) :
    (fs (Nat.unpair c₁).1).card = m ∧ (fs (Nat.unpair c₁).2).card = k - m ∧
      (fs (Nat.unpair c₂).1).card = m ∧ (fs (Nat.unpair c₂).2).card = k - m := by
  unfold termZ tensZ at h
  have h1 : extZ m A (Nat.unpair c₁).1 (Nat.unpair c₂).1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : extZ (k - m) B (Nat.unpair c₁).2 (Nat.unpair c₂).2 ≠ 0 := right_ne_zero_of_mul h
  exact ⟨by_contra fun h' => h1 (extZ_of_card_left _ _ _ h'), by_contra fun h' => h2 (extZ_of_card_left _ _ _ h'),
    by_contra fun h' => h1 (extZ_of_card_right _ _ _ h'), by_contra fun h' => h2 (extZ_of_card_right _ _ _ h')⟩

theorem cartσ_hit {e c : ℕ} (he : e ≤ k) (h1 : (fs (Nat.unpair c).1).card = k - e)
    (h2 : (fs (Nat.unpair c).2).card = e) : ∃ a, cartσ k a = 2 ^ e * (2 * c + 1) := by
  let S := mergeS (fs (Nat.unpair c).1) (fs (Nat.unpair c).2)
  have hS : (fs (code S)).card = k := by rw [fs_code, card_mergeS, h1, h2]; omega
  refine ⟨code S, ?_⟩
  rw [cartσ_valid k hS, fs_code, evA_mergeS, odB_mergeS, code_fs, code_fs, Nat.pair_unpair, h1,
    show k - (k - e) = e by omega]

/-- **The nested sum vanishes off the image of `cartσ`.** -/
theorem rv_off (A B : ℕ → ℕ → ℂ) (I J : ℕ) (hIJ : (∀ a, cartσ k a ≠ I) ∨ (∀ a, cartσ k a ≠ J)) :
    rv k A B (k + 1) I J = 0 := by
  by_contra hne
  have hI0 : I ≠ 0 := fun h => hne (by rw [h, rv_zero_left])
  have hJ0 : J ≠ 0 := fun h => hne (by rw [h, rv_zero_right])
  obtain ⟨e, c, rfl⟩ := exists_two_pow_odd hI0
  obtain ⟨e', c', rfl⟩ := exists_two_pow_odd hJ0
  rw [rv_pow] at hne
  by_cases hee : e = e' ∧ e < k + 1
  · rw [ite_eq_left hee] at hne
    obtain ⟨rfl, hek⟩ := hee
    have hc := termZ_cards k _ A B hne
    have hm : k + 1 - 1 - e = k - e := by omega
    rw [hm] at hc
    rcases hIJ with h | h
    · obtain ⟨a, ha⟩ := cartσ_hit k (by omega) hc.1 (by omega)
      exact h a ha
    · obtain ⟨a, ha⟩ := cartσ_hit k (by omega) hc.2.2.1 (by omega)
      exact h a ha
  · rw [ite_eq_right hee] at hne; exact hne rfl

/-! ### The Cartan law -/

/-- **The Cartan law** `λᵏ (u + v) = ∑_{i ≤ k} λⁱ u · λ^{k-i} v`. -/
theorem lamS_add (u v : VectS X) :
    lamS k (u + v) = ∑ i ∈ Finset.range (k + 1), lamS i u * lamS (k - i) v := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  rw [← cartR_class k f g (k + 1)]
  change (⟦(lamMS k).comp (sumS f g)⟧ : VectS X) = ⟦cartR k f g (k + 1)⟧
  refine Quotient.sound ((homotopic_phase (cartFl k) _).trans ?_)
  refine homotopic_of_inj (cartσ k) (cartσ_injective k) _ _ (fun x => ?_) (fun x I J hIJ => ?_) (fun x a b => ?_)
  · rw [cartR_rank]
    change ∑ i ∈ Finset.range (k + 1), (f x).1.choose i * (g x).1.choose (k - i) = ((f x).1 + (g x).1).choose k
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · rw [cartR_val]; exact rv_off k _ _ I J hIJ
  · rw [cartR_val, rv_cartσ]
    change _ = (sgG (cartFl k) _ ((lamMS k) (sumS f g x)).2).1 a b
    rw [sgG_val]
    rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
