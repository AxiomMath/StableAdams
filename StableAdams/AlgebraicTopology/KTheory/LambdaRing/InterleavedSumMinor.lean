module

public import StableAdams.Topology.Grassmannian.DirectSum.Interleaved
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Minors of an interleaved block sum

For a finite set `S ⊆ ℕ`, `evA S = {a | 2a ∈ S}` and `odB S = {b | 2b+1 ∈ S}` are its even and odd parts. For
`k`-subsets `S, T`, the `k × k` minor of the interleaved sum `ilGfun A B` (`G∞` direct sum) on `S, T`:

* `shufI S h hi : Fin k ≃ Fin i ⊕ Fin (k - i)`: the shuffle sorting `S` into its even part (size `i`) and odd part;
* **`det_il_eq`**: if both even parts have size `i`, the minor is `ε(S) ε(T) · det A[evA S, evA T] · det B[odB S, odB T]`
  with the shuffle signs `ε = sgnS`;
* **`det_il_zero`**: if the even parts have different sizes, the minor is `0`.
-/

noncomputable section

open Matrix Function Equiv StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-! ### Even and odd parts -/

/-- The even part `{a | 2a ∈ S}`. -/
def evA (S : Finset ℕ) : Finset ℕ := S.preimage (fun a => 2 * a) (fun a _ b _ h => by simp at h; omega)

/-- The odd part `{b | 2b+1 ∈ S}`. -/
def odB (S : Finset ℕ) : Finset ℕ := S.preimage (fun a => 2 * a + 1) (fun a _ b _ h => by simp at h; omega)

@[simp] theorem mem_evA {S : Finset ℕ} {a : ℕ} : a ∈ evA S ↔ 2 * a ∈ S := Finset.mem_preimage

@[simp] theorem mem_odB {S : Finset ℕ} {a : ℕ} : a ∈ odB S ↔ 2 * a + 1 ∈ S := Finset.mem_preimage

/-- Even elements of `S` are the even part. -/
def evEquiv (S : Finset ℕ) : {x : S // x.1 % 2 = 0} ≃ evA S where
  toFun x := ⟨x.1.1 / 2, mem_evA.2 (by rw [show 2 * (x.1.1 / 2) = x.1.1 by omega]; exact x.1.2)⟩
  invFun a := ⟨⟨2 * a.1, mem_evA.1 a.2⟩, by simp⟩
  left_inv x := by
    obtain ⟨⟨v, hv⟩, he⟩ := x
    have he' : v % 2 = 0 := he
    apply Subtype.ext; apply Subtype.ext
    show 2 * (v / 2) = v; omega
  right_inv a := by apply Subtype.ext; show 2 * a.1 / 2 = a.1; omega

/-- Odd elements of `S` are the odd part. -/
def odEquiv (S : Finset ℕ) : {x : S // ¬ x.1 % 2 = 0} ≃ odB S where
  toFun x := ⟨x.1.1 / 2, mem_odB.2 (by rw [show 2 * (x.1.1 / 2) + 1 = x.1.1 by have := x.2; omega]; exact x.1.2)⟩
  invFun a := ⟨⟨2 * a.1 + 1, mem_odB.1 a.2⟩, by simp⟩
  left_inv x := by
    obtain ⟨⟨v, hv⟩, he⟩ := x
    have he' : ¬ v % 2 = 0 := he
    apply Subtype.ext; apply Subtype.ext
    show 2 * (v / 2) + 1 = v; omega
  right_inv a := by apply Subtype.ext; show (2 * a.1 + 1) / 2 = a.1; omega

/-- **The shuffle** of a `k`-subset into its even and odd parts. -/
def shuf (S : Finset ℕ) {k : ℕ} (h : S.card = k) : Fin k ≃ Fin (evA S).card ⊕ Fin (odB S).card :=
  (S.orderIsoOfFin h).toEquiv.trans ((Equiv.sumCompl (fun x : S => x.1 % 2 = 0)).symm.trans
    (Equiv.sumCongr ((evEquiv S).trans ((evA S).orderIsoOfFin rfl).symm.toEquiv)
      ((odEquiv S).trans ((odB S).orderIsoOfFin rfl).symm.toEquiv)))

theorem shuf_even (S : Finset ℕ) {k : ℕ} (h : S.card = k) (x : Fin k) (hx : S.orderEmbOfFin h x % 2 = 0) :
    ∃ a, shuf S h x = Sum.inl a ∧ 2 * (evA S).orderEmbOfFin rfl a = S.orderEmbOfFin h x := by
  have hp : ((S.orderIsoOfFin h) x).1 % 2 = 0 := by rwa [Finset.coe_orderIsoOfFin_apply]
  refine ⟨((evA S).orderIsoOfFin rfl).symm ((evEquiv S) ⟨(S.orderIsoOfFin h) x, hp⟩), ?_, ?_⟩
  · unfold shuf
    simp only [Equiv.trans_apply, OrderIso.coe_toEquiv]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x : S => x.1 % 2 = 0) hp]
    rfl
  · rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    change 2 * (((S.orderIsoOfFin h) x).1 / 2) = _
    rw [Finset.coe_orderIsoOfFin_apply] at hp ⊢
    omega

theorem shuf_odd (S : Finset ℕ) {k : ℕ} (h : S.card = k) (x : Fin k) (hx : ¬ S.orderEmbOfFin h x % 2 = 0) :
    ∃ b, shuf S h x = Sum.inr b ∧ 2 * (odB S).orderEmbOfFin rfl b + 1 = S.orderEmbOfFin h x := by
  have hp : ¬ ((S.orderIsoOfFin h) x).1 % 2 = 0 := by rwa [Finset.coe_orderIsoOfFin_apply]
  refine ⟨((odB S).orderIsoOfFin rfl).symm ((odEquiv S) ⟨(S.orderIsoOfFin h) x, hp⟩), ?_, ?_⟩
  · unfold shuf
    simp only [Equiv.trans_apply, OrderIso.coe_toEquiv]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x : S => x.1 % 2 = 0) hp]
    rfl
  · rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    change 2 * (((S.orderIsoOfFin h) x).1 / 2) + 1 = _
    rw [Finset.coe_orderIsoOfFin_apply] at hp ⊢
    omega

theorem card_evA_add (S : Finset ℕ) : (evA S).card + (odB S).card = S.card := by
  have e := (Equiv.sumCongr (evEquiv S) (odEquiv S)).symm.trans (Equiv.sumCompl (fun x : S => x.1 % 2 = 0))
  have := Fintype.card_congr e
  simpa [Fintype.card_sum] using this

/-! ### The block decomposition -/

/-- The reference shuffle `Fin k ≃ Fin i ⊕ Fin (k - i)`. -/
def stdSh (i k : ℕ) (hi : i ≤ k) : Fin k ≃ Fin i ⊕ Fin (k - i) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

/-- The shuffle into the sizes `i`, `k - i`. -/
def shufI (S : Finset ℕ) {k i : ℕ} (h : S.card = k) (hi : (evA S).card = i) : Fin k ≃ Fin i ⊕ Fin (k - i) :=
  (shuf S h).trans (Equiv.sumCongr (finCongr hi) (finCongr (by have := card_evA_add S; omega)))

theorem le_of_evA {S : Finset ℕ} {k i : ℕ} (h : S.card = k) (hi : (evA S).card = i) : i ≤ k := by
  have := card_evA_add S; omega

theorem card_odB {S : Finset ℕ} {k i : ℕ} (h : S.card = k) (hi : (evA S).card = i) : (odB S).card = k - i := by
  have := card_evA_add S; omega

/-- **The shuffle sign** of a `k`-subset. -/
def sgnS (S : Finset ℕ) {k : ℕ} (h : S.card = k) : ℂ :=
  ((Perm.sign ((shufI S h rfl).trans (stdSh _ k (le_of_evA h rfl)).symm) : ℤ) : ℂ)

theorem sgn_shufI (X : Finset ℕ) {k i : ℕ} (hX : X.card = k) (hi : (evA X).card = i) (hle : i ≤ k) :
    ((Perm.sign ((shufI X hX hi).trans (stdSh i k hle).symm) : ℤ) : ℂ) = sgnS X hX := by
  subst hi; rfl

theorem orderEmb_finCongr (X : Finset ℕ) {i j : ℕ} (h : X.card = i) (e : i = j) (a : Fin i) :
    X.orderEmbOfFin (h.trans e) (finCongr e a) = X.orderEmbOfFin h a := by subst e; rfl

variable (A B : ℕ → ℕ → ℂ)

/-- The interleaved minor equals the reindexed block-diagonal matrix of the two smaller minors. -/
theorem il_minor_blocks (S T : Finset ℕ) {k i : ℕ} (h : S.card = k) (h' : T.card = k)
    (hi : (evA S).card = i) (hi' : (evA T).card = i) :
    (Matrix.of fun x y : Fin k => ilGfun A B (S.orderEmbOfFin h x) (T.orderEmbOfFin h' y)) =
      (fromBlocks (Matrix.of fun a b : Fin i => A ((evA S).orderEmbOfFin hi a) ((evA T).orderEmbOfFin hi' b)) 0 0
        (Matrix.of fun a b : Fin (k - i) =>
          B ((odB S).orderEmbOfFin (card_odB h hi) a) ((odB T).orderEmbOfFin (card_odB h' hi') b))).submatrix
        (shufI S h hi) (shufI T h' hi') := by
  subst hi
  ext x y
  simp only [Matrix.of_apply, submatrix_apply]
  by_cases hx : S.orderEmbOfFin h x % 2 = 0 <;> by_cases hy : T.orderEmbOfFin h' y % 2 = 0
  · obtain ⟨a, ha, hav⟩ := shuf_even S h x hx
    obtain ⟨b, hb, hbv⟩ := shuf_even T h' y hy
    simp only [shufI, Equiv.trans_apply, ha, hb, Equiv.sumCongr_apply, Sum.map_inl, fromBlocks_apply₁₁,
      Matrix.of_apply]
    rw [ilGfun, ite_eq_left hx, ite_eq_left hy, ← hav, ← hbv, show 2 * (evA S).orderEmbOfFin rfl a / 2 =
      (evA S).orderEmbOfFin rfl a by omega, show 2 * (evA T).orderEmbOfFin rfl b / 2 =
      (evA T).orderEmbOfFin rfl b by omega]
    exact congrArg₂ A (orderEmb_finCongr _ _ _ _).symm (orderEmb_finCongr _ _ _ _).symm
  · obtain ⟨a, ha, -⟩ := shuf_even S h x hx
    obtain ⟨b, hb, -⟩ := shuf_odd T h' y hy
    simp only [shufI, Equiv.trans_apply, ha, hb, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [ilGfun, ite_eq_left hx, ite_eq_right hy]
  · obtain ⟨a, ha, -⟩ := shuf_odd S h x hx
    obtain ⟨b, hb, -⟩ := shuf_even T h' y hy
    simp only [shufI, Equiv.trans_apply, ha, hb, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [ilGfun, ite_eq_right hx, ite_eq_left hy]
  · obtain ⟨a, ha, hav⟩ := shuf_odd S h x hx
    obtain ⟨b, hb, hbv⟩ := shuf_odd T h' y hy
    simp only [shufI, Equiv.trans_apply, ha, hb, Equiv.sumCongr_apply, Sum.map_inr, fromBlocks_apply₂₂,
      Matrix.of_apply]
    rw [ilGfun, ite_eq_right hx, ite_eq_right hy, ← hav, ← hbv, show (2 * (odB S).orderEmbOfFin rfl a + 1) / 2 =
      (odB S).orderEmbOfFin rfl a by omega, show (2 * (odB T).orderEmbOfFin rfl b + 1) / 2 =
      (odB T).orderEmbOfFin rfl b by omega]
    exact congrArg₂ B (orderEmb_finCongr _ _ _ _).symm (orderEmb_finCongr _ _ _ _).symm

/-- The determinant of a block matrix reindexed by two different equivalences. -/
theorem det_submatrix_two {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (N : Matrix m m ℂ) (e₁ e₂ : n ≃ m) (r : n ≃ m) :
    (N.submatrix e₁ e₂).det = ((Perm.sign (e₁.trans r.symm) : ℤ) : ℂ) * ((Perm.sign (e₂.trans r.symm) : ℤ) : ℂ) *
      N.det := by
  have h1 : N.submatrix e₁ e₂ = ((N.submatrix r r).submatrix (e₁.trans r.symm) id).submatrix id (e₂.trans r.symm) := by
    ext x y; simp
  rw [h1, det_permute', det_permute, det_submatrix_equiv_self]
  push_cast
  ring

/-- **The interleaved minor with even parts of equal size.** -/
theorem det_il_eq (S T : Finset ℕ) {k i : ℕ} (h : S.card = k) (h' : T.card = k)
    (hi : (evA S).card = i) (hi' : (evA T).card = i) :
    (Matrix.of fun x y : Fin k => ilGfun A B (S.orderEmbOfFin h x) (T.orderEmbOfFin h' y)).det =
      sgnS S h * sgnS T h' *
        ((Matrix.of fun a b : Fin i => A ((evA S).orderEmbOfFin hi a) ((evA T).orderEmbOfFin hi' b)).det *
          (Matrix.of fun a b : Fin (k - i) =>
            B ((odB S).orderEmbOfFin (card_odB h hi) a) ((odB T).orderEmbOfFin (card_odB h' hi') b)).det) := by
  rw [il_minor_blocks A B S T h h' hi hi', det_submatrix_two _ _ _ (stdSh i k (le_of_evA h hi)),
    det_fromBlocks_zero₂₁, sgn_shufI S h hi, sgn_shufI T h' hi']

/-- **The interleaved minor with even parts of different sizes vanishes.** -/
theorem det_il_zero (S T : Finset ℕ) {k : ℕ} (h : S.card = k) (h' : T.card = k)
    (hne : (evA S).card ≠ (evA T).card) :
    (Matrix.of fun x y : Fin k => ilGfun A B (S.orderEmbOfFin h x) (T.orderEmbOfFin h' y)).det = 0 := by
  classical
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra hne0
  have hall : ∀ y, ilGfun A B (S.orderEmbOfFin h (σ y)) (T.orderEmbOfFin h' y) ≠ 0 := by
    intro y hy
    apply hne0
    rw [Finset.prod_eq_zero (Finset.mem_univ y) (by simpa using hy), smul_zero]
  have hpar : ∀ y, (S.orderEmbOfFin h (σ y) % 2 = 0 ↔ T.orderEmbOfFin h' y % 2 = 0) := by
    intro y
    have := hall y
    unfold ilGfun at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  -- the even positions correspond under `σ`
  have ecard : ∀ (X : Finset ℕ) (hX : X.card = k),
      Fintype.card {x : Fin k // X.orderEmbOfFin hX x % 2 = 0} = (evA X).card := by
    intro X hX
    have e1 : {x : Fin k // X.orderEmbOfFin hX x % 2 = 0} ≃ {s : X // s.1 % 2 = 0} :=
      (X.orderIsoOfFin hX).toEquiv.subtypeEquiv fun x =>
        Iff.of_eq (congrArg (· % 2 = 0) (Finset.coe_orderIsoOfFin_apply X hX x).symm)
    rw [Fintype.card_congr (e1.trans (evEquiv X)), Fintype.card_coe]
  have e : {y : Fin k // T.orderEmbOfFin h' y % 2 = 0} ≃ {x : Fin k // S.orderEmbOfFin h x % 2 = 0} :=
    σ.subtypeEquiv fun y => (hpar y).symm
  exact hne ((ecard S h).symm.trans ((Fintype.card_congr e).symm.trans (ecard T h')))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
