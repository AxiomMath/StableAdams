module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.CohomologyRing
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational cohomology of the selected torus bar is polynomial on the characters

For `Tⁿ = Fin n → S¹` let `y_j = (B χ_j)^* x ∈ H²(B_sing Tⁿ; ℚ)` be the pull-back of the circle
generator along the `j`-th coordinate character. The ordered cup monomials
`y^a = y₀^{a₀} ⌣ y₁^{a₁} ⌣ ⋯` with `∑ a_j = k` form a basis of `H^{2k}(B_sing Tⁿ; ℚ)`, for every
`n ≥ 0`; odd cohomology vanishes. Together with associativity, unitality and commutativity of the
cup product this is the polynomial ring `ℚ[y₀, …, y_{n-1}]`.

The proof pairs the monomials (built inductively as cross products along
`B Tⁿ⁺¹ ≅ B S¹ × B Tⁿ`) with homology cross products of circle classes: the pairing matrix is
diagonal with nonzero entries, and the number of monomials is the rank computed earlier.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Opposite
  Finset
open scoped Simplicial TensorProduct

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The selected bar of the torus `Tⁿ`. -/
abbrev BT (n : ℕ) : SSet.{0} := singBar (TorusN n)

theorem card_antidiagonalTuple (k n : ℕ) : (Nat.antidiagonalTuple k n).card = k.multichoose n := by
  have := Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (univ : Finset (Fin k))) n
  rw [finsuppAntidiag, card_map, card_attach, piAntidiag_univ_fin_eq_antidiagonalTuple,
    card_univ, Fintype.card_fin] at this
  exact this

lemma sum_tail_eq {n k : ℕ} {a : Fin (n + 1) → ℕ} (h : ∑ i, a i = k) :
    ∑ i, Fin.tail a i = k - a 0 := by
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.tail]
  omega

lemma head_le {n k : ℕ} {a : Fin (n + 1) → ℕ} (h : ∑ i, a i = k) : a 0 ≤ k := by
  rw [Fin.sum_univ_succ] at h
  omega

/-- A homology class `d_j ∈ H_{2j}(B S¹)` with `⟨xʲ, d_j⟩ ≠ 0`. -/
def dSB (j : ℕ) : HoQ SB (2 * j) := (exists_pairQ_cupPow_xSB_ne_zero j).choose

lemma pairQ_dSB (j : ℕ) : pairQ (cupPow SB xSB j) (dSB j) ≠ 0 :=
  (exists_pairQ_cupPow_xSB_ne_zero j).choose_spec

/-- A vertex class of the point bar with `⟨1, c⟩ = 1`. -/
def cPT : HoQ (BT 0) 0 :=
  (exists_pairQ_oneQ (BT 0) ((barCat (TorusN 0)).singBase PUnit.unit (op ⦋0⦌))).choose

lemma pairQ_cPT : pairQ (oneQ (BT 0)) cPT = 1 :=
  (exists_pairQ_oneQ (BT 0) ((barCat (TorusN 0)).singBase PUnit.unit (op ⦋0⦌))).choose_spec

/-- The cross-product monomials `x^{a₀} × (x^{a₁} × ⋯)` in `H^{2k}(B Tⁿ)`. -/
def monoT (n : ℕ) : (k : ℕ) → (a : Fin n → ℕ) → (∑ i, a i = k) → HQ (BT n) (2 * k) :=
  match n with
  | 0 => fun k _ h => (by simp at h; subst h; exact oneQ (BT 0))
  | n + 1 => fun k a h =>
    HQmap (torusBarSuccIso n).hom (2 * k)
      (crossH (p := 2 * a 0) (q := 2 * (k - a 0)) (by have := head_le h; omega)
        (cupPow SB xSB (a 0)) (monoT n (k - a 0) (Fin.tail a) (sum_tail_eq h)))

/-- The dual homology classes `d_{a₀} × (d_{a₁} × ⋯)` in `H_{2k}(B Tⁿ)`. -/
def homT (n : ℕ) : (k : ℕ) → (a : Fin n → ℕ) → (∑ i, a i = k) → HoQ (BT n) (2 * k) :=
  match n with
  | 0 => fun k _ h => (by simp at h; subst h; exact cPT)
  | n + 1 => fun k a h =>
    HoMap (torusBarSuccIso n).inv (2 * k)
      (crossHo (p := 2 * a 0) (q := 2 * (k - a 0)) (by have := head_le h; omega)
        (dSB (a 0)) (homT n (k - a 0) (Fin.tail a) (sum_tail_eq h)))

lemma monoT_succ (n k : ℕ) (a : Fin (n + 1) → ℕ) (h : ∑ i, a i = k) :
    monoT (n + 1) k a h = HQmap (torusBarSuccIso n).hom (2 * k)
      (crossH (p := 2 * a 0) (q := 2 * (k - a 0)) (by have := head_le h; omega)
        (cupPow SB xSB (a 0)) (monoT n (k - a 0) (Fin.tail a) (sum_tail_eq h))) := rfl

lemma homT_succ (n k : ℕ) (a : Fin (n + 1) → ℕ) (h : ∑ i, a i = k) :
    homT (n + 1) k a h = HoMap (torusBarSuccIso n).inv (2 * k)
      (crossHo (p := 2 * a 0) (q := 2 * (k - a 0)) (by have := head_le h; omega)
        (dSB (a 0)) (homT n (k - a 0) (Fin.tail a) (sum_tail_eq h))) := rfl

lemma monoT_zero (h : ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i = 0) :
    monoT 0 0 Fin.elim0 h = oneQ (BT 0) := rfl

lemma homT_zero (h : ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i = 0) :
    homT 0 0 Fin.elim0 h = cPT := rfl

/-- The diagonal entries `∏ ⟨x^{a_j}, d_{a_j}⟩`. -/
def lamT {n : ℕ} (a : Fin n → ℕ) : ℚ := ∏ i, pairQ (cupPow SB xSB (a i)) (dSB (a i))

lemma lamT_ne_zero {n : ℕ} (a : Fin n → ℕ) : lamT a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pairQ_dSB (a i)

lemma pairQ_iso {K L : SSet.{0}} (e : K ≅ L) {n : ℕ} (α : HQ L n) (z : HoQ L n) :
    pairQ (HQmap e.hom n α) (HoMap e.inv n z) = pairQ α z := by
  rw [← pairQ_push, ← ConcreteCategory.comp_apply, ← HoMap_comp, e.inv_hom_id, HoMap_id]
  rfl

lemma pairQ_cross_cast {K L : SSet.{0}} {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (hp : p' = p) (hq : q' = q) (α : HQ K p) (β : HQ L q) (a : HoQ K p') (b : HoQ L q') :
    pairQ (crossH h α β) (crossHo h' a b) = pairQ α (hp ▸ a) * pairQ β (hq ▸ b) := by
  subst hp hq
  exact pairQ_cross h α β a b

lemma dSB_cast {m m' : ℕ} (h : m = m') (hp : 2 * m = 2 * m') : hp ▸ dSB m = dSB m' := by
  subst h; rfl

lemma homT_cast (n : ℕ) {k₁ k₂ : ℕ} (c : Fin n → ℕ) (h : k₁ = k₂) (hq : 2 * k₁ = 2 * k₂)
    (h₁ : ∑ i, c i = k₁) (h₂ : ∑ i, c i = k₂) : hq ▸ homT n k₁ c h₁ = homT n k₂ c h₂ := by
  subst h; rfl

lemma lamT_succ {n : ℕ} (a : Fin (n + 1) → ℕ) :
    lamT a = pairQ (cupPow SB xSB (a 0)) (dSB (a 0)) * lamT (Fin.tail a) := by
  rw [lamT, Fin.prod_univ_succ]
  rfl

/-- **The pairing of monomials with the dual classes is diagonal.** -/
theorem pairQ_monoT_homT (n : ℕ) : ∀ (k : ℕ) (a b : Fin n → ℕ) (ha : ∑ i, a i = k)
    (hb : ∑ i, b i = k), pairQ (monoT n k a ha) (homT n k b hb) = if a = b then lamT a else 0 := by
  induction n with
  | zero =>
    intro k a b ha hb
    have hk : k = 0 := by simpa using ha.symm
    subst hk
    have hab : a = b := Subsingleton.elim _ _
    have ha0 : a = Fin.elim0 := Subsingleton.elim _ _
    have hb0 : b = Fin.elim0 := Subsingleton.elim _ _
    subst ha0 hb0
    rw [ite_eq_left rfl, lamT, Finset.univ_eq_empty, Finset.prod_empty, monoT_zero, homT_zero]
    exact pairQ_cPT
  | succ n ih =>
    intro k a b ha hb
    rw [monoT_succ, homT_succ, pairQ_iso]
    by_cases h0 : b 0 = a 0
    · have hbt : ∑ i, Fin.tail b i = k - a 0 := by rw [sum_tail_eq hb, h0]
      have key := ih (k - a 0) (Fin.tail a) (Fin.tail b) (sum_tail_eq ha) hbt
      rw [pairQ_cross_cast _ _ (by omega : 2 * b 0 = 2 * a 0)
        (by omega : 2 * (k - b 0) = 2 * (k - a 0)), dSB_cast h0, homT_cast n (Fin.tail b)
        (by omega : k - b 0 = k - a 0) _ (sum_tail_eq hb) hbt, key, lamT_succ]
      have hiff : a = b ↔ Fin.tail a = Fin.tail b := by
        constructor
        · rintro rfl; rfl
        · intro ht
          rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ht, h0]
      by_cases ht : Fin.tail a = Fin.tail b
      · rw [ite_eq_left ht, ite_eq_left (hiff.2 ht)]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (hiff.1 h)), mul_zero]
    · rw [pairQ_cross_of_ne _ _ (by omega)]
      rw [ite_eq_right]
      intro hab
      exact h0 (by rw [hab])

/-! ### Ranks, independence and the monomial basis -/

instance finite_HoQ_BT (n m : ℕ) : Module.Finite ℚ (HoQ (BT n) m) := finite_ratH_torusBar n m

theorem finrank_HQ_BT (n m : ℕ) :
    Module.finrank ℚ (HQ (BT n) m) = if Even m then Nat.multichoose n (m / 2) else 0 := by
  rw [(kronQ (BT n) m).finrank_eq]
  have : Module.finrank ℚ (HoQ (BT n) m ⟶ QU) = Module.finrank ℚ (Module.Dual ℚ (HoQ (BT n) m)) :=
    (LinearEquiv.finrank_eq (ModuleCat.homLinearEquiv (S := ℚ)))
  rw [this, Subspace.dual_finrank_eq]
  exact finrank_ratH_torusBar n m

instance finite_HQ_BT (n m : ℕ) : Module.Finite ℚ (HQ (BT n) m) := by
  have : Module.Finite ℚ (HoQ (BT n) m ⟶ QU) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := ℚ)).symm
  exact Module.Finite.equiv (kronQ (BT n) m).symm

/-- The monomials of degree `k`, indexed by the exponent tuples summing to `k`. -/
def monoFam (n k : ℕ) (a : Nat.antidiagonalTuple n k) : HQ (BT n) (2 * k) :=
  monoT n k a.1 (Nat.mem_antidiagonalTuple.1 a.2)

theorem linearIndependent_monoFam (n k : ℕ) : LinearIndependent ℚ (monoFam n k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h := congrArg (fun α => pairQ α (homT n k b.1 (Nat.mem_antidiagonalTuple.1 b.2))) hg
  simp only [pairQ_sum_left, pairQ_smul_left, pairQ_zero_left] at h
  rw [Finset.sum_eq_single b] at h
  · rw [monoFam, pairQ_monoT_homT, ite_eq_left rfl] at h
    exact (mul_eq_zero.1 h).resolve_right (lamT_ne_zero _)
  · intro c _ hcb
    rw [monoFam, pairQ_monoT_homT, ite_eq_right (fun h => hcb (Subtype.ext h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem card_monoIndex (n k : ℕ) :
    Fintype.card (Nat.antidiagonalTuple n k) = Module.finrank ℚ (HQ (BT n) (2 * k)) := by
  rw [Fintype.card_coe, card_antidiagonalTuple, finrank_HQ_BT, ite_eq_left (even_two_mul k),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- **The monomial basis of `H^{2k}(B_sing Tⁿ; ℚ)`.** -/
def monoBasis (n k : ℕ) : Module.Basis (Nat.antidiagonalTuple n k) ℚ (HQ (BT n) (2 * k)) :=
  basisOfLinearIndependentOfCardEqFinrank' (monoFam n k) (linearIndependent_monoFam n k)
    (card_monoIndex n k)

theorem monoBasis_apply (n k : ℕ) (a : Nat.antidiagonalTuple n k) :
    monoBasis n k a = monoT n k a.1 (Nat.mem_antidiagonalTuple.1 a.2) := by
  rw [monoBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

/-- **Odd rational cohomology of the torus bar vanishes.** -/
theorem HQ_BT_odd_eq_zero (n k : ℕ) (α : HQ (BT n) (2 * k + 1)) : α = 0 := by
  have h0 : Module.finrank ℚ (HQ (BT n) (2 * k + 1)) = 0 := by
    rw [finrank_HQ_BT, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
  have : Subsingleton (HQ (BT n) (2 * k + 1)) := (Module.finrank_eq_zero_iff_of_free ℚ _).1 h0
  exact Subsingleton.elim _ _

/-! ### The monomials are cup products of pulled-back characters -/

/-- The coordinate characters `χ_j : Tⁿ → S¹`. -/
def chiT (n : ℕ) (j : Fin n) : TorusN n →* Circle := Pi.evalMonoidHom (fun _ => Circle) j

/-- The classes `y_j = (B χ_j)^* x ∈ H²(B_sing Tⁿ; ℚ)`. -/
def yT (n : ℕ) (j : Fin n) : HQ (BT n) 2 := HQmap (singBarMap (chiT n j) (continuous_apply j)) 2 xSB

/-- The tail homomorphism `Tⁿ⁺¹ → Tⁿ`. -/
def tailHom (n : ℕ) : TorusN (n + 1) →* TorusN n where
  toFun := Fin.tail
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_tailHom (n : ℕ) : Continuous (tailHom n) :=
  continuous_pi fun i => continuous_apply i.succ

/-- The ordered cup monomials `y₀^{a₀} ⌣ (y₁^{a₁} ⌣ ⋯)` in the characters. -/
def charMono (n : ℕ) : (k : ℕ) → (a : Fin n → ℕ) → (∑ i, a i = k) → HQ (BT n) (2 * k) :=
  match n with
  | 0 => fun k _ h => (by simp at h; subst h; exact oneQ (BT 0))
  | n + 1 => fun k a h =>
    cupQ (BT (n + 1)) (2 * a 0) (2 * (k - a 0)) (2 * k) (by have := head_le h; omega)
      (cupPow (BT (n + 1)) (yT (n + 1) 0) (a 0))
      (HQmap (singBarMap (tailHom n) (continuous_tailHom n)) (2 * (k - a 0))
        (charMono n (k - a 0) (Fin.tail a) (sum_tail_eq h)))

lemma torusBarSuccIso_hom_fst (n : ℕ) :
    (torusBarSuccIso n).hom ≫ fst _ _ = singBarMap (chiT (n + 1) 0) (continuous_apply 0) := by
  change (singBarMap _ _ ≫ prodBarMap) ≫ fst _ _ = _
  rw [Category.assoc, prodBarMap, lift_fst]
  exact (singBarMap_comp _ _ _ _).symm.trans (singBarMap_congr (by ext; rfl) _ _)

lemma torusBarSuccIso_hom_snd (n : ℕ) :
    (torusBarSuccIso n).hom ≫ snd _ _ = singBarMap (tailHom n) (continuous_tailHom n) := by
  change (singBarMap _ _ ≫ prodBarMap) ≫ snd _ _ = _
  rw [Category.assoc, prodBarMap, lift_snd]
  exact (singBarMap_comp _ _ _ _).symm.trans (singBarMap_congr (by ext; rfl) _ _)

/-- **The monomial basis consists of cup products of pulled-back characters.** -/
theorem monoT_eq_charMono (n : ℕ) : ∀ (k : ℕ) (a : Fin n → ℕ) (h : ∑ i, a i = k),
    monoT n k a h = charMono n k a h := by
  induction n with
  | zero => intro k a h; rfl
  | succ n ih =>
    intro k a h
    rw [monoT_succ, crossH, ← cupQ_naturality, ih]
    change cupQ _ _ _ _ _ (HQmap (torusBarSuccIso n).hom _ (HQmap (fst _ _) _ _))
      (HQmap (torusBarSuccIso n).hom _ (HQmap (snd _ _) _ _)) = _
    rw [← ConcreteCategory.comp_apply, ← HQmap_comp, ← ConcreteCategory.comp_apply, ← HQmap_comp,
      torusBarSuccIso_hom_fst, torusBarSuccIso_hom_snd, HQmap_cupPow]
    rfl

/-- The character classes are compatible with the tail map: `y_{j+1} = tail^* y_j`. -/
theorem yT_succ (n : ℕ) (j : Fin n) :
    yT (n + 1) j.succ = HQmap (singBarMap (tailHom n) (continuous_tailHom n)) 2 (yT n j) := by
  rw [yT, yT, ← ConcreteCategory.comp_apply, ← HQmap_comp]
  congr 2

/-- **The rational cohomology of the selected torus bar is polynomial on the characters**: the
character monomials of degree `k` form a basis of `H^{2k}(B_sing Tⁿ; ℚ)`. -/
def charMonoBasis (n k : ℕ) : Module.Basis (Nat.antidiagonalTuple n k) ℚ (HQ (BT n) (2 * k)) :=
  monoBasis n k

theorem charMonoBasis_apply (n k : ℕ) (a : Nat.antidiagonalTuple n k) :
    charMonoBasis n k a = charMono n k a.1 (Nat.mem_antidiagonalTuple.1 a.2) := by
  rw [charMonoBasis, monoBasis_apply, monoT_eq_charMono]

end StableAdams.ConnectiveComplexKTheory
