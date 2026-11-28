module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Window
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chain data for the words `- +^i - +^j -` and `- +^(i+j) -`

For a
relative category `(C, W)` and an indexing category `𝒞`, a functor
`𝒞 ⥤ Z_s(C, W; x, y)` for `s = - +^i - +^j -` (resp. `s = - +^(i+j) -`) is described by two
`ℕ`-indexed chains of objects (a prefix `P_0 → ⋯ → P_i` and a suffix `S_0 → ⋯ → S_j`), the
backward end columns and the vertical maps (`CD2`, resp. `CD1`, where `P_i = S_0`).

* `CD2.toDat`, `CD1.toDat`: the position data (`FixedWordRoofCompression.HD.Dat`);
* `CD2.Hom`, `CD1.Hom` and `CD2.nat`, `CD1.nat`: natural transformations from chain maps;
* `CD1.ins`: the chain data of the insertion of an identity backward arrow at `P_i = S_0`, with
  `mkF (CD1.ins c).toDat = mkF c.toDat ⋙ wordMap (insIns i j).map` (`CD1.ins_eq`).
-/

open CategoryTheory

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞]

/-! ### Heterogeneous equality tools -/

lemma heq_conj {a b a' b' : C} (X : a ⟶ b) (e : a' = a) (e' : b = b') :
    HEq (eqToHom e ≫ X ≫ eqToHom e') X := by
  subst e e'; simp

lemma heq_eqToHom {a b a' b' : C} (e : a = b) (e' : a' = b') (h : a = a') :
    HEq (eqToHom e) (eqToHom e') := by
  subst h e; subst e'; rfl

lemma heq_eqToHom_id {a b a' : C} (e : a = b) (h : a = a') : HEq (eqToHom e) (𝟙 a') := by
  subst h e; rfl

/-- A square, transported along equalities of its corners. -/
lemma sq_heq {a b c d a' b' c' d' : C} {X : a ⟶ b} {Y : b ⟶ d} {X' : a ⟶ c} {Y' : c ⟶ d}
    {X₁ : a' ⟶ b'} {Y₁ : b' ⟶ d'} {X₁' : a' ⟶ c'} {Y₁' : c' ⟶ d'}
    (h : X ≫ Y = X' ≫ Y') (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h1 : HEq X X₁) (h2 : HEq Y Y₁) (h3 : HEq X' X₁') (h4 : HEq Y' Y₁') :
    X₁ ≫ Y₁ = X₁' ≫ Y₁' := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  exact h

/-- Index changes in families of arrows. -/
lemma heq_idx {k : ℕ} {P Q : ∀ l, l ≤ k → C} (η : ∀ l (h : l ≤ k), P l h ⟶ Q l h) {l l' : ℕ}
    (h : l = l') (hl : l ≤ k) (hl' : l' ≤ k) : HEq (η l hl) (η l' hl') := by
  subst h; rfl

lemma heq_idx' {k : ℕ} {P : ∀ l, l ≤ k → C} (f : ∀ l (h : l < k), P l h.le ⟶ P (l + 1) h)
    {l l' : ℕ} (h : l = l') (hl : l < k) (hl' : l' < k) : HEq (f l hl) (f l' hl') := by
  subst h; rfl

/-- Index changes in families of objects. -/
lemma pcg {k : ℕ} (P : ∀ l, l ≤ k → C) {l l' : ℕ} (e : l = l') {h : l ≤ k} {h' : l' ≤ k} :
    P l h = P l' h' := by
  subst e; rfl

/-! ### The word `- +^i - +^j -` -/

section Two

variable (i j : ℕ)

lemma mpm2_fwd {p : Fin (mpm2 i j).n} (h : (mpm2 i j).s p = true) :
    p.val ≠ 0 ∧ p.val ≠ i + 1 ∧ p.val ≠ i + j + 2 := by
  simpa [mpm2] using h

lemma mpm2_bwd {p : Fin (mpm2 i j).n} (h : (mpm2 i j).s p = false) :
    p.val = 0 ∨ p.val = i + 1 ∨ p.val = i + j + 2 := by
  have hp := p.isLt
  change p.val < i + j + 3 at hp
  simp [mpm2] at h
  omega

lemma mpm2_lt (p : Fin (mpm2 i j).n) : p.val < i + j + 3 := p.isLt

/-- The vertex objects of a `- +^i - +^j -` hammock with prefix `P` and suffix `S`. -/
def ob2 (x y : C) (P : ∀ l, l ≤ i → C) (S : ∀ l, l ≤ j → C) (n : ℕ) : C :=
  if n = 0 then x else if h1 : n ≤ i + 1 then P (n - 1) (by omega)
  else if h2 : n ≤ i + j + 2 then S (n - (i + 2)) (by omega) else y

variable {i j}

variable (x y : C) (P : ∀ l, l ≤ i → C) (S : ∀ l, l ≤ j → C)

lemma ob2_x : ob2 i j x y P S 0 = x := by simp [ob2]

lemma ob2_P {n : ℕ} (h0 : n ≠ 0) (h : n ≤ i + 1) :
    ob2 i j x y P S n = P (n - 1) (by omega) := by simp [ob2, h0, h]

lemma ob2_S {n : ℕ} (h1 : i + 1 < n) (h : n ≤ i + j + 2) :
    ob2 i j x y P S n = S (n - (i + 2)) (by omega) := by
  simp [ob2, h, show n ≠ 0 by omega, show ¬ n ≤ i + 1 by omega]

lemma ob2_y {n : ℕ} (h : i + j + 2 < n) : ob2 i j x y P S n = y := by
  simp [ob2, show n ≠ 0 by omega, show ¬ n ≤ i + 1 by omega, show ¬ n ≤ i + j + 2 by omega]

variable (W 𝒞 i j)

/-- **Chain data** of a functor `𝒞 ⥤ Z_{- +^i - +^j -}(C, W; x, y)`. -/
structure CD2 (x y : C) where
  P : 𝒞 → ∀ l, l ≤ i → C
  S : 𝒞 → ∀ l, l ≤ j → C
  pf : ∀ A l (h : l < i), P A l h.le ⟶ P A (l + 1) h
  sf : ∀ A l (h : l < j), S A l h.le ⟶ S A (l + 1) h
  a : ∀ A, P A 0 (Nat.zero_le _) ⟶ x
  w : ∀ A, S A 0 (Nat.zero_le _) ⟶ P A i le_rfl
  b : ∀ A, y ⟶ S A j le_rfl
  ha : ∀ A, W (a A)
  hw : ∀ A, W (w A)
  hb : ∀ A, W (b A)
  vP : ∀ {A A' : 𝒞} (_ : A ⟶ A') l (h : l ≤ i), P A l h ⟶ P A' l h
  vS : ∀ {A A' : 𝒞} (_ : A ⟶ A') l (h : l ≤ j), S A l h ⟶ S A' l h
  hvP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ i), W (vP φ l h)
  hvS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ j), W (vS φ l h)
  nP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l < i),
    pf A l h ≫ vP φ (l + 1) h = vP φ l h.le ≫ pf A' l h
  nS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l < j),
    sf A l h ≫ vS φ (l + 1) h = vS φ l h.le ≫ sf A' l h
  na : ∀ {A A' : 𝒞} (φ : A ⟶ A'), a A = vP φ 0 (Nat.zero_le _) ≫ a A'
  nw : ∀ {A A' : 𝒞} (φ : A ⟶ A'), w A ≫ vP φ i le_rfl = vS φ 0 (Nat.zero_le _) ≫ w A'
  nb : ∀ {A A' : 𝒞} (φ : A ⟶ A'), b A ≫ vS φ j le_rfl = b A'
  iP : ∀ (A : 𝒞) l (h : l ≤ i), vP (𝟙 A) l h = 𝟙 _
  iS : ∀ (A : 𝒞) l (h : l ≤ j), vS (𝟙 A) l h = 𝟙 _
  mP : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') l (h : l ≤ i),
    vP (φ ≫ ψ) l h = vP φ l h ≫ vP ψ l h
  mS : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') l (h : l ≤ j),
    vS (φ ≫ ψ) l h = vS φ l h ≫ vS ψ l h

variable {W 𝒞 i j} {x y : C}

namespace CD2

variable (c c' c'' : CD2 W 𝒞 i j x y)

/-- The vertex objects. -/
abbrev ob (A : 𝒞) (n : ℕ) : C := ob2 i j x y (c.P A) (c.S A) n

/-- The forward columns. -/
def fw (A : 𝒞) (p : ℕ) (h : p ≠ 0 ∧ p ≠ i + 1 ∧ p ≠ i + j + 2) (hp : p < i + j + 3) :
    c.ob A p ⟶ c.ob A (p + 1) :=
  if h1 : p ≤ i then
    eqToHom (ob2_P _ _ _ _ h.1 (by omega)) ≫ c.pf A (p - 1) (by omega) ≫
      eqToHom ((pcg (c.P A) (by omega)).trans (ob2_P _ _ _ _ (by omega) (by omega)).symm)
  else
    eqToHom (ob2_S _ _ _ _ (by omega) (by omega)) ≫ c.sf A (p - (i + 2)) (by omega) ≫
      eqToHom ((pcg (c.S A) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)

lemma fw_P (A : 𝒞) (p : ℕ) h hp (h1 : p ≤ i) :
    HEq (c.fw A p h hp) (c.pf A (p - 1) (by omega)) := by
  rw [fw, dite_eq_left h1]; exact heq_conj _ _ _

lemma fw_S (A : 𝒞) (p : ℕ) h hp (h1 : ¬ p ≤ i) :
    HEq (c.fw A p h hp) (c.sf A (p - (i + 2)) (by omega)) := by
  rw [fw, dite_eq_right h1]; exact heq_conj _ _ _

/-- The backward columns. -/
def bw (A : 𝒞) (p : ℕ) (h : p = 0 ∨ p = i + 1 ∨ p = i + j + 2) :
    c.ob A (p + 1) ⟶ c.ob A p :=
  if h0 : p = 0 then
    eqToHom ((ob2_P _ _ _ _ (by omega) (by omega)).trans (pcg (c.P A) (by omega))) ≫
      c.a A ≫ eqToHom ((ob2_x x y (c.P A) (c.S A)).symm.trans (by rw [h0]))
  else if h1 : p = i + 1 then
    eqToHom ((ob2_S _ _ _ _ (by omega) (by omega)).trans (pcg (c.S A) (by omega))) ≫
      c.w A ≫ eqToHom ((pcg (c.P A) (by omega)).trans (ob2_P _ _ _ _ h0 (by omega)).symm)
  else
    eqToHom (ob2_y _ _ _ _ (by omega)) ≫ c.b A ≫
      eqToHom ((pcg (c.S A) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)

lemma bw_a (A : 𝒞) (p : ℕ) h (h0 : p = 0) : HEq (c.bw A p h) (c.a A) := by
  rw [bw, dite_eq_left h0]; exact heq_conj _ _ _

lemma bw_w (A : 𝒞) (p : ℕ) h (h1 : p = i + 1) : HEq (c.bw A p h) (c.w A) := by
  rw [bw, dite_eq_right (by omega), dite_eq_left h1]; exact heq_conj _ _ _

lemma bw_b (A : 𝒞) (p : ℕ) h (h2 : p = i + j + 2) : HEq (c.bw A p h) (c.b A) := by
  rw [bw, dite_eq_right (by omega), dite_eq_right (by omega)]; exact heq_conj _ _ _

lemma W_bw (A : 𝒞) (p : ℕ) h : W (c.bw A p h) := by
  unfold bw
  split_ifs
  · exact W_conj W (c.ha A) _ _
  · exact W_conj W (c.hw A) _ _
  · exact W_conj W (c.hb A) _ _

/-- **Vertical families** from the chain `c` at `A` to the chain `c'` at `A'`. -/
structure VF (A A' : 𝒞) where
  vP : ∀ l (h : l ≤ i), c.P A l h ⟶ c'.P A' l h
  vS : ∀ l (h : l ≤ j), c.S A l h ⟶ c'.S A' l h
  hP : ∀ l (h : l ≤ i), W (vP l h)
  hS : ∀ l (h : l ≤ j), W (vS l h)
  nP : ∀ l (h : l < i), c.pf A l h ≫ vP (l + 1) h = vP l h.le ≫ c'.pf A' l h
  nS : ∀ l (h : l < j), c.sf A l h ≫ vS (l + 1) h = vS l h.le ≫ c'.sf A' l h
  na : c.a A = vP 0 (Nat.zero_le _) ≫ c'.a A'
  nw : c.w A ≫ vP i le_rfl = vS 0 (Nat.zero_le _) ≫ c'.w A'
  nb : c.b A ≫ vS j le_rfl = c'.b A'

variable {c c' c''}

namespace VF

variable {A A' A'' : 𝒞} (F : VF c c' A A')

/-- The vertical map at a vertex. -/
def vv (n : ℕ) : c.ob A n ⟶ c'.ob A' n :=
  if h0 : n = 0 then eqToHom ((ob2_x x y (c.P A) (c.S A)).symm.trans (by rw [h0]) |>.symm.trans
      ((ob2_x x y (c'.P A') (c'.S A')).symm.trans (by rw [h0])))
  else if h1 : n ≤ i + 1 then
    eqToHom (ob2_P _ _ _ _ h0 h1) ≫ F.vP (n - 1) (by omega) ≫ eqToHom (ob2_P _ _ _ _ h0 h1).symm
  else if h2 : n ≤ i + j + 2 then
    eqToHom (ob2_S _ _ _ _ (by omega) h2) ≫ F.vS (n - (i + 2)) (by omega) ≫
      eqToHom (ob2_S _ _ _ _ (by omega) h2).symm
  else eqToHom ((ob2_y _ _ _ _ (by omega)).trans (ob2_y _ _ _ _ (by omega)).symm)

lemma vv_x (n : ℕ) (h0 : n = 0) : HEq (F.vv n) (𝟙 x) := by
  subst h0; rw [vv, dite_eq_left rfl]; exact heq_eqToHom_id _ (ob2_x _ _ _ _)

lemma vv_P (n : ℕ) (h0 : n ≠ 0) (h1 : n ≤ i + 1) : HEq (F.vv n) (F.vP (n - 1) (by omega)) := by
  rw [vv, dite_eq_right h0, dite_eq_left h1]; exact heq_conj _ _ _

lemma vv_S (n : ℕ) (h1 : i + 1 < n) (h2 : n ≤ i + j + 2) :
    HEq (F.vv n) (F.vS (n - (i + 2)) (by omega)) := by
  rw [vv, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]; exact heq_conj _ _ _

lemma vv_y (n : ℕ) (h : i + j + 2 < n) : HEq (F.vv n) (𝟙 y) := by
  rw [vv, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  exact heq_eqToHom_id _ (ob2_y _ _ _ _ h)

lemma W_vv (n : ℕ) : W (F.vv n) := by
  unfold vv
  split_ifs
  · exact W_eqToHom W _
  · exact W_conj W (F.hP _ _) _ _
  · exact W_conj W (F.hS _ _) _ _
  · exact W_eqToHom W _

lemma vv_src : F.vv 0 = eqToHom ((ob2_x _ _ _ _).trans (ob2_x _ _ _ _).symm) :=
  eq_of_heq ((F.vv_x 0 rfl).trans (heq_eqToHom_id _ (ob2_x _ _ _ _)).symm)

lemma vv_tgt : F.vv (i + j + 3) = eqToHom ((ob2_y _ _ _ _ (by omega)).trans
    (ob2_y _ _ _ _ (by omega)).symm) :=
  eq_of_heq ((F.vv_y _ (by omega)).trans (heq_eqToHom_id _ (ob2_y _ _ _ _ (by omega))).symm)

lemma sqf (p : ℕ) (h : p ≠ 0 ∧ p ≠ i + 1 ∧ p ≠ i + j + 2) (hp : p < i + j + 3) :
    c.fw A p h hp ≫ F.vv (p + 1) = F.vv p ≫ c'.fw A' p h hp := by
  obtain ⟨h0, h1, h2⟩ := h
  by_cases hP : p ≤ i
  · refine sq_heq (F.nP (p - 1) (by omega)) (ob2_P _ _ _ _ h0 (by omega)).symm
      ((pcg (c.P _) (by omega)).trans (ob2_P _ _ _ _ (by omega) (by omega)).symm)
      (ob2_P _ _ _ _ h0 (by omega)).symm
      ((pcg (c'.P _) (by omega)).trans (ob2_P _ _ _ _ (by omega) (by omega)).symm)
      (c.fw_P _ _ _ _ hP).symm ?_ (F.vv_P _ h0 (by omega)).symm (c'.fw_P _ _ _ _ hP).symm
    refine HEq.trans ?_ (F.vv_P (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _
  · refine sq_heq (F.nS (p - (i + 2)) (by omega)) (ob2_S _ _ _ _ (by omega) (by omega)).symm
      ((pcg (c.S _) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)
      (ob2_S _ _ _ _ (by omega) (by omega)).symm
      ((pcg (c'.S _) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)
      (c.fw_S _ _ _ _ hP).symm ?_ (F.vv_S _ (by omega) (by omega)).symm
      (c'.fw_S _ _ _ _ hP).symm
    refine HEq.trans ?_ (F.vv_S (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _

lemma sqb (p : ℕ) (h : p = 0 ∨ p = i + 1 ∨ p = i + j + 2) :
    c.bw A p h ≫ F.vv p = F.vv (p + 1) ≫ c'.bw A' p h := by
  rcases h with h0 | h1 | h2
  · have e : c.a A ≫ 𝟙 x = F.vP 0 (Nat.zero_le _) ≫ c'.a A' :=
      (Category.comp_id _).trans F.na
    refine sq_heq e ((ob2_P _ _ _ _ (by omega) (by omega)).trans
        (pcg (c.P _) (by omega))).symm
      ((ob2_x _ _ _ _).symm.trans (by rw [h0])) ((ob2_P _ _ _ _ (by omega) (by omega)).trans
        (pcg (c'.P _) (by omega))).symm ((ob2_x _ _ _ _).symm.trans (by rw [h0]))
      (c.bw_a _ _ _ h0).symm (F.vv_x _ h0).symm ?_ (c'.bw_a _ _ _ h0).symm
    refine HEq.trans ?_ (F.vv_P (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _
  · refine sq_heq F.nw ((ob2_S _ _ _ _ (by omega) (by omega)).trans
        (pcg (c.S _) (by omega))).symm
      ((pcg (c.P _) (by omega)).trans (ob2_P _ _ _ _ (by omega) (by omega)).symm)
      ((ob2_S _ _ _ _ (by omega) (by omega)).trans (pcg (c'.S _) (by omega))).symm
      ((pcg (c'.P _) (by omega)).trans (ob2_P _ _ _ _ (by omega) (by omega)).symm)
      (c.bw_w _ _ _ h1).symm ?_ ?_ (c'.bw_w _ _ _ h1).symm
    · refine HEq.trans ?_ (F.vv_P p (by omega) (by omega)).symm
      exact heq_idx _ (by omega) _ _
    · refine HEq.trans ?_ (F.vv_S (p + 1) (by omega) (by omega)).symm
      exact heq_idx _ (by omega) _ _
  · have e : c.b A ≫ F.vS j le_rfl = 𝟙 y ≫ c'.b A' :=
      F.nb.trans (Category.id_comp _).symm
    refine sq_heq e (ob2_y _ _ _ _ (by omega)).symm
      ((pcg (c.S _) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)
      (ob2_y _ _ _ _ (by omega)).symm
      ((pcg (c'.S _) (by omega)).trans (ob2_S _ _ _ _ (by omega) (by omega)).symm)
      (c.bw_b _ _ _ h2).symm ?_ (F.vv_y _ (by omega)).symm (c'.bw_b _ _ _ h2).symm
    refine HEq.trans ?_ (F.vv_S p (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _

/-- Composites of vertical maps are computed componentwise. -/
lemma vv_comp_eq {B B' : 𝒞} {d : CD2 W 𝒞 i j x y} {c₁ : CD2 W 𝒞 i j x y} (F : VF c c₁ A B) (G : VF c₁ d B B') (F' : VF c c' A A')
    (G' : VF c' d A' B')
    (hP : ∀ l h, F.vP l h ≫ G.vP l h = F'.vP l h ≫ G'.vP l h)
    (hS : ∀ l h, F.vS l h ≫ G.vS l h = F'.vS l h ≫ G'.vS l h) (n : ℕ) :
    F.vv n ≫ G.vv n = F'.vv n ≫ G'.vv n := by
  unfold vv
  split_ifs
  · simp
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hP _ _)]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hS _ _)]
  · simp

lemma vv_comp_eq' {B : 𝒞} {c₁ : CD2 W 𝒞 i j x y} (F : VF c c₁ A B) (G : VF c₁ c' B A')
    (H : VF c c' A A') (hP : ∀ l h, F.vP l h ≫ G.vP l h = H.vP l h)
    (hS : ∀ l h, F.vS l h ≫ G.vS l h = H.vS l h) (n : ℕ) :
    F.vv n ≫ G.vv n = H.vv n := by
  unfold vv
  split_ifs
  · simp
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hP _ _)]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hS _ _)]
  · simp

end VF

variable (c)

/-- The vertical family of an arrow of `𝒞`. -/
def vfOf {A A' : 𝒞} (φ : A ⟶ A') : VF c c A A' where
  vP := c.vP φ
  vS := c.vS φ
  hP := c.hvP φ
  hS := c.hvS φ
  nP := c.nP φ
  nS := c.nS φ
  na := c.na φ
  nw := c.nw φ
  nb := c.nb φ

/-- **The position data.** -/
def toDat : Dat W 𝒞 (mpm2 i j) x y where
  ob A k := c.ob A k.val
  cf A p h := c.fw A p.val (mpm2_fwd i j h) p.isLt
  cb A p h := c.bw A p.val (mpm2_bwd i j h)
  hb A p h := c.W_bw A p.val _
  src A := ob2_x _ _ _ _
  tgt A := ob2_y _ _ _ _ (by change i + j + 2 < i + j + 3; omega)
  v φ k := (c.vfOf φ).vv k.val
  hv φ k := (c.vfOf φ).W_vv k.val
  natf φ p h := (c.vfOf φ).sqf p.val _ p.isLt
  natb φ p h := (c.vfOf φ).sqb p.val _
  vsrc φ := (c.vfOf φ).vv_src
  vtgt φ := (c.vfOf φ).vv_tgt
  vid A k := by
    unfold VF.vv
    split_ifs <;> simp [vfOf, c.iP, c.iS]
  vcomp φ ψ k := (VF.vv_comp_eq' (c.vfOf φ) (c.vfOf ψ) (c.vfOf (φ ≫ ψ))
    (fun l h => (c.mP φ ψ l h).symm) (fun l h => (c.mS φ ψ l h).symm) k.val).symm

variable {c}

/-- **Chain maps**: vertical families at every object, natural in `𝒞`. -/
structure Hom (c c' : CD2 W 𝒞 i j x y) where
  η : ∀ A, VF c c' A A
  nP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ i),
    c.vP φ l h ≫ (η A').vP l h = (η A).vP l h ≫ c'.vP φ l h
  nS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ j),
    c.vS φ l h ≫ (η A').vS l h = (η A).vS l h ≫ c'.vS φ l h

/-- **The natural transformation of a chain map.** -/
def nat (η : Hom c c') : mkF c.toDat ⟶ mkF c'.toDat :=
  mkNat c.toDat c'.toDat (fun A k => (η.η A).vv k.val) (fun A k => (η.η A).W_vv k.val)
    (fun A p h => (η.η A).sqf p.val (mpm2_fwd i j h) p.isLt)
    (fun A p h => (η.η A).sqb p.val (mpm2_bwd i j h))
    (fun A => (η.η A).vv_src) (fun A => (η.η A).vv_tgt)
    (fun φ k => VF.vv_comp_eq (c.vfOf φ) (η.η _) (η.η _) (c'.vfOf φ) (η.nP φ) (η.nS φ) k.val)

end CD2

end Two

/-! ### The word `- +^(i+j) -` with a junction -/

section One

variable (i j : ℕ)

lemma mpm_fwd {p : Fin (mpm (i + j)).n} (h : (mpm (i + j)).s p = true) :
    p.val ≠ 0 ∧ p.val ≠ i + j + 1 := by
  simpa [mpm] using h

lemma mpm_bwd {p : Fin (mpm (i + j)).n} (h : (mpm (i + j)).s p = false) :
    p.val = 0 ∨ p.val = i + j + 1 := by
  have hp := p.isLt
  change p.val < i + j + 2 at hp
  simp [mpm] at h
  omega

/-- The vertex objects of a `- +^(i+j) -` hammock with prefix `P` and suffix `S`
(`P i = S 0`). -/
def ob1 (x y : C) (P : ∀ l, l ≤ i → C) (S : ∀ l, l ≤ j → C) (n : ℕ) : C :=
  if n = 0 then x else if h1 : n ≤ i + 1 then P (n - 1) (by omega)
  else if h2 : n ≤ i + j + 1 then S (n - (i + 1)) (by omega) else y

variable {i j}

variable (x y : C) (P : ∀ l, l ≤ i → C) (S : ∀ l, l ≤ j → C)

lemma ob1_x : ob1 i j x y P S 0 = x := by simp [ob1]

lemma ob1_P {n : ℕ} (h0 : n ≠ 0) (h : n ≤ i + 1) :
    ob1 i j x y P S n = P (n - 1) (by omega) := by simp [ob1, h0, h]

lemma ob1_S (e : P i le_rfl = S 0 (Nat.zero_le _)) {n : ℕ} (h1 : i + 1 ≤ n)
    (h : n ≤ i + j + 1) : ob1 i j x y P S n = S (n - (i + 1)) (by omega) := by
  by_cases hn : n = i + 1
  · subst hn
    simp [ob1, e]
  · simp [ob1, h, show n ≠ 0 by omega, show ¬ n ≤ i + 1 by omega]

lemma ob1_y {n : ℕ} (h : i + j + 1 < n) : ob1 i j x y P S n = y := by
  simp [ob1, show n ≠ 0 by omega, show ¬ n ≤ i + 1 by omega, show ¬ n ≤ i + j + 1 by omega]

variable (W 𝒞 i j)

/-- **Chain data** of a functor `𝒞 ⥤ Z_{- +^(i+j) -}(C, W; x, y)`: a prefix and a suffix with
`P i = S 0`. -/
structure CD1 (x y : C) where
  P : 𝒞 → ∀ l, l ≤ i → C
  S : 𝒞 → ∀ l, l ≤ j → C
  e : ∀ A, P A i le_rfl = S A 0 (Nat.zero_le _)
  pf : ∀ A l (h : l < i), P A l h.le ⟶ P A (l + 1) h
  sf : ∀ A l (h : l < j), S A l h.le ⟶ S A (l + 1) h
  a : ∀ A, P A 0 (Nat.zero_le _) ⟶ x
  b : ∀ A, y ⟶ S A j le_rfl
  ha : ∀ A, W (a A)
  hb : ∀ A, W (b A)
  vP : ∀ {A A' : 𝒞} (_ : A ⟶ A') l (h : l ≤ i), P A l h ⟶ P A' l h
  vS : ∀ {A A' : 𝒞} (_ : A ⟶ A') l (h : l ≤ j), S A l h ⟶ S A' l h
  hvP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ i), W (vP φ l h)
  hvS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ j), W (vS φ l h)
  nP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l < i),
    pf A l h ≫ vP φ (l + 1) h = vP φ l h.le ≫ pf A' l h
  nS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l < j),
    sf A l h ≫ vS φ (l + 1) h = vS φ l h.le ≫ sf A' l h
  nj : ∀ {A A' : 𝒞} (φ : A ⟶ A'),
    vP φ i le_rfl ≫ eqToHom (e A') = eqToHom (e A) ≫ vS φ 0 (Nat.zero_le _)
  na : ∀ {A A' : 𝒞} (φ : A ⟶ A'), a A = vP φ 0 (Nat.zero_le _) ≫ a A'
  nb : ∀ {A A' : 𝒞} (φ : A ⟶ A'), b A ≫ vS φ j le_rfl = b A'
  iP : ∀ (A : 𝒞) l (h : l ≤ i), vP (𝟙 A) l h = 𝟙 _
  iS : ∀ (A : 𝒞) l (h : l ≤ j), vS (𝟙 A) l h = 𝟙 _
  mP : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') l (h : l ≤ i),
    vP (φ ≫ ψ) l h = vP φ l h ≫ vP ψ l h
  mS : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') l (h : l ≤ j),
    vS (φ ≫ ψ) l h = vS φ l h ≫ vS ψ l h

variable {W 𝒞 i j} {x y : C}

namespace CD1

variable (c c' : CD1 W 𝒞 i j x y)

/-- The vertex objects. -/
abbrev ob (A : 𝒞) (n : ℕ) : C := ob1 i j x y (c.P A) (c.S A) n

/-- The forward columns. -/
def fw (A : 𝒞) (p : ℕ) (h : p ≠ 0 ∧ p ≠ i + j + 1) (hp : p < i + j + 2) :
    c.ob A p ⟶ c.ob A (p + 1) :=
  if h1 : p ≤ i then
    eqToHom (ob1_P _ _ _ _ h.1 (by omega)) ≫ c.pf A (p - 1) (by omega) ≫
      eqToHom ((pcg (c.P A) (by omega)).trans (ob1_P _ _ _ _ (by omega) (by omega)).symm)
  else
    eqToHom (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)) ≫ c.sf A (p - (i + 1)) (by omega) ≫
      eqToHom ((pcg (c.S A) (by omega)).trans
        (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)).symm)

lemma fw_P (A : 𝒞) (p : ℕ) h hp (h1 : p ≤ i) :
    HEq (c.fw A p h hp) (c.pf A (p - 1) (by omega)) := by
  rw [fw, dite_eq_left h1]; exact heq_conj _ _ _

lemma fw_S (A : 𝒞) (p : ℕ) h hp (h1 : ¬ p ≤ i) :
    HEq (c.fw A p h hp) (c.sf A (p - (i + 1)) (by omega)) := by
  rw [fw, dite_eq_right h1]; exact heq_conj _ _ _

/-- The backward columns. -/
def bw (A : 𝒞) (p : ℕ) (h : p = 0 ∨ p = i + j + 1) : c.ob A (p + 1) ⟶ c.ob A p :=
  if h0 : p = 0 then
    eqToHom ((ob1_P _ _ _ _ (by omega) (by omega)).trans (pcg (c.P A) (by omega))) ≫
      c.a A ≫ eqToHom ((ob1_x x y (c.P A) (c.S A)).symm.trans (by rw [h0]))
  else
    eqToHom (ob1_y _ _ _ _ (by omega)) ≫ c.b A ≫
      eqToHom ((pcg (c.S A) (by omega)).trans
        (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)).symm)

lemma bw_a (A : 𝒞) (p : ℕ) h (h0 : p = 0) : HEq (c.bw A p h) (c.a A) := by
  rw [bw, dite_eq_left h0]; exact heq_conj _ _ _

lemma bw_b (A : 𝒞) (p : ℕ) h (h2 : p = i + j + 1) : HEq (c.bw A p h) (c.b A) := by
  rw [bw, dite_eq_right (by omega)]; exact heq_conj _ _ _

lemma W_bw (A : 𝒞) (p : ℕ) h : W (c.bw A p h) := by
  unfold bw
  split_ifs
  · exact W_conj W (c.ha A) _ _
  · exact W_conj W (c.hb A) _ _

/-- **Vertical families** from the chain `c` at `A` to the chain `c'` at `A'`. -/
structure VF (A A' : 𝒞) where
  vP : ∀ l (h : l ≤ i), c.P A l h ⟶ c'.P A' l h
  vS : ∀ l (h : l ≤ j), c.S A l h ⟶ c'.S A' l h
  hP : ∀ l (h : l ≤ i), W (vP l h)
  hS : ∀ l (h : l ≤ j), W (vS l h)
  nP : ∀ l (h : l < i), c.pf A l h ≫ vP (l + 1) h = vP l h.le ≫ c'.pf A' l h
  nS : ∀ l (h : l < j), c.sf A l h ≫ vS (l + 1) h = vS l h.le ≫ c'.sf A' l h
  nj : vP i le_rfl ≫ eqToHom (c'.e A') = eqToHom (c.e A) ≫ vS 0 (Nat.zero_le _)
  na : c.a A = vP 0 (Nat.zero_le _) ≫ c'.a A'
  nb : c.b A ≫ vS j le_rfl = c'.b A'

variable {c c'}

namespace VF

variable {A A' : 𝒞} (F : VF c c' A A')

/-- The vertical map at a vertex. -/
def vv (n : ℕ) : c.ob A n ⟶ c'.ob A' n :=
  if h0 : n = 0 then eqToHom ((ob1_x x y (c.P A) (c.S A)).symm.trans (by rw [h0]) |>.symm.trans
      ((ob1_x x y (c'.P A') (c'.S A')).symm.trans (by rw [h0])))
  else if h1 : n ≤ i + 1 then
    eqToHom (ob1_P _ _ _ _ h0 h1) ≫ F.vP (n - 1) (by omega) ≫ eqToHom (ob1_P _ _ _ _ h0 h1).symm
  else if h2 : n ≤ i + j + 1 then
    eqToHom (ob1_S _ _ _ _ (c.e A) (by omega) h2) ≫ F.vS (n - (i + 1)) (by omega) ≫
      eqToHom (ob1_S _ _ _ _ (c'.e A') (by omega) h2).symm
  else eqToHom ((ob1_y _ _ _ _ (by omega)).trans (ob1_y _ _ _ _ (by omega)).symm)

lemma vv_x (n : ℕ) (h0 : n = 0) : HEq (F.vv n) (𝟙 x) := by
  subst h0; rw [vv, dite_eq_left rfl]; exact heq_eqToHom_id _ (ob1_x _ _ _ _)

lemma vv_P (n : ℕ) (h0 : n ≠ 0) (h1 : n ≤ i + 1) : HEq (F.vv n) (F.vP (n - 1) (by omega)) := by
  rw [vv, dite_eq_right h0, dite_eq_left h1]; exact heq_conj _ _ _

lemma vv_S (n : ℕ) (h1 : i + 1 ≤ n) (h2 : n ≤ i + j + 1) :
    HEq (F.vv n) (F.vS (n - (i + 1)) (by omega)) := by
  by_cases hn : n = i + 1
  · refine (F.vv_P n (by omega) (by omega)).trans ?_
    refine (heq_idx F.vP (show n - 1 = i by omega) _ le_rfl).trans ?_
    refine (DegreewiseStandardLocalization.BwdIns.heq_of_conj (c.e A) (c'.e A') F.nj).trans ?_
    exact heq_idx F.vS (by omega) _ _
  · rw [vv, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]; exact heq_conj _ _ _

lemma vv_y (n : ℕ) (h : i + j + 1 < n) : HEq (F.vv n) (𝟙 y) := by
  rw [vv, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  exact heq_eqToHom_id _ (ob1_y _ _ _ _ h)

lemma W_vv (n : ℕ) : W (F.vv n) := by
  unfold vv
  split_ifs
  · exact W_eqToHom W _
  · exact W_conj W (F.hP _ _) _ _
  · exact W_conj W (F.hS _ _) _ _
  · exact W_eqToHom W _

lemma vv_src : F.vv 0 = eqToHom ((ob1_x _ _ _ _).trans (ob1_x _ _ _ _).symm) :=
  eq_of_heq ((F.vv_x 0 rfl).trans (heq_eqToHom_id _ (ob1_x _ _ _ _)).symm)

lemma vv_tgt : F.vv (i + j + 2) = eqToHom ((ob1_y _ _ _ _ (by omega)).trans
    (ob1_y _ _ _ _ (by omega)).symm) :=
  eq_of_heq ((F.vv_y _ (by omega)).trans (heq_eqToHom_id _ (ob1_y _ _ _ _ (by omega))).symm)

lemma sqf (p : ℕ) (h : p ≠ 0 ∧ p ≠ i + j + 1) (hp : p < i + j + 2) :
    c.fw A p h hp ≫ F.vv (p + 1) = F.vv p ≫ c'.fw A' p h hp := by
  obtain ⟨h0, h1⟩ := h
  by_cases hP : p ≤ i
  · refine sq_heq (F.nP (p - 1) (by omega)) (ob1_P _ _ _ _ h0 (by omega)).symm
      ((pcg (c.P _) (by omega)).trans (ob1_P _ _ _ _ (by omega) (by omega)).symm)
      (ob1_P _ _ _ _ h0 (by omega)).symm
      ((pcg (c'.P _) (by omega)).trans (ob1_P _ _ _ _ (by omega) (by omega)).symm)
      (c.fw_P _ _ _ _ hP).symm ?_ (F.vv_P _ h0 (by omega)).symm (c'.fw_P _ _ _ _ hP).symm
    refine HEq.trans ?_ (F.vv_P (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _
  · refine sq_heq (F.nS (p - (i + 1)) (by omega))
      (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)).symm
      ((pcg (c.S _) (by omega)).trans (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)).symm)
      (ob1_S _ _ _ _ (c'.e A') (by omega) (by omega)).symm
      ((pcg (c'.S _) (by omega)).trans
        (ob1_S _ _ _ _ (c'.e A') (by omega) (by omega)).symm)
      (c.fw_S _ _ _ _ hP).symm ?_ (F.vv_S _ (by omega) (by omega)).symm
      (c'.fw_S _ _ _ _ hP).symm
    refine HEq.trans ?_ (F.vv_S (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _

lemma sqb (p : ℕ) (h : p = 0 ∨ p = i + j + 1) :
    c.bw A p h ≫ F.vv p = F.vv (p + 1) ≫ c'.bw A' p h := by
  rcases h with h0 | h2
  · have e : c.a A ≫ 𝟙 x = F.vP 0 (Nat.zero_le _) ≫ c'.a A' :=
      (Category.comp_id _).trans F.na
    refine sq_heq e ((ob1_P _ _ _ _ (by omega) (by omega)).trans
        (pcg (c.P _) (by omega))).symm
      ((ob1_x _ _ _ _).symm.trans (by rw [h0])) ((ob1_P _ _ _ _ (by omega) (by omega)).trans
        (pcg (c'.P _) (by omega))).symm ((ob1_x _ _ _ _).symm.trans (by rw [h0]))
      (c.bw_a _ _ _ h0).symm (F.vv_x _ h0).symm ?_ (c'.bw_a _ _ _ h0).symm
    refine HEq.trans ?_ (F.vv_P (p + 1) (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _
  · have e : c.b A ≫ F.vS j le_rfl = 𝟙 y ≫ c'.b A' :=
      F.nb.trans (Category.id_comp _).symm
    refine sq_heq e (ob1_y _ _ _ _ (by omega)).symm
      ((pcg (c.S _) (by omega)).trans (ob1_S _ _ _ _ (c.e A) (by omega) (by omega)).symm)
      (ob1_y _ _ _ _ (by omega)).symm
      ((pcg (c'.S _) (by omega)).trans
        (ob1_S _ _ _ _ (c'.e A') (by omega) (by omega)).symm)
      (c.bw_b _ _ _ h2).symm ?_ (F.vv_y _ (by omega)).symm (c'.bw_b _ _ _ h2).symm
    refine HEq.trans ?_ (F.vv_S p (by omega) (by omega)).symm
    exact heq_idx _ (by omega) _ _

lemma vv_comp_eq {B B' : 𝒞} {d c₁ : CD1 W 𝒞 i j x y} (F : VF c c₁ A B) (G : VF c₁ d B B')
    (F' : VF c c' A A') (G' : VF c' d A' B')
    (hP : ∀ l h, F.vP l h ≫ G.vP l h = F'.vP l h ≫ G'.vP l h)
    (hS : ∀ l h, F.vS l h ≫ G.vS l h = F'.vS l h ≫ G'.vS l h) (n : ℕ) :
    F.vv n ≫ G.vv n = F'.vv n ≫ G'.vv n := by
  unfold vv
  split_ifs
  · simp
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hP _ _)]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hS _ _)]
  · simp

lemma vv_comp_eq' {B : 𝒞} {c₁ : CD1 W 𝒞 i j x y} (F : VF c c₁ A B) (G : VF c₁ c' B A')
    (H : VF c c' A A') (hP : ∀ l h, F.vP l h ≫ G.vP l h = H.vP l h)
    (hS : ∀ l h, F.vS l h ≫ G.vS l h = H.vS l h) (n : ℕ) :
    F.vv n ≫ G.vv n = H.vv n := by
  unfold vv
  split_ifs
  · simp
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hP _ _)]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (hS _ _)]
  · simp

end VF

variable (c)

/-- The vertical family of an arrow of `𝒞`. -/
def vfOf {A A' : 𝒞} (φ : A ⟶ A') : VF c c A A' where
  vP := c.vP φ
  vS := c.vS φ
  hP := c.hvP φ
  hS := c.hvS φ
  nP := c.nP φ
  nS := c.nS φ
  nj := c.nj φ
  na := c.na φ
  nb := c.nb φ

/-- **The position data.** -/
def toDat : Dat W 𝒞 (mpm (i + j)) x y where
  ob A k := c.ob A k.val
  cf A p h := c.fw A p.val (mpm_fwd i j h) p.isLt
  cb A p h := c.bw A p.val (mpm_bwd i j h)
  hb A p h := c.W_bw A p.val _
  src A := ob1_x _ _ _ _
  tgt A := ob1_y _ _ _ _ (by change i + j + 1 < i + j + 2; omega)
  v φ k := (c.vfOf φ).vv k.val
  hv φ k := (c.vfOf φ).W_vv k.val
  natf φ p h := (c.vfOf φ).sqf p.val (mpm_fwd i j h) p.isLt
  natb φ p h := (c.vfOf φ).sqb p.val (mpm_bwd i j h)
  vsrc φ := (c.vfOf φ).vv_src
  vtgt φ := (c.vfOf φ).vv_tgt
  vid A k := by
    unfold VF.vv
    split_ifs <;> simp [vfOf, c.iP, c.iS]
  vcomp φ ψ k := (VF.vv_comp_eq' (c.vfOf φ) (c.vfOf ψ) (c.vfOf (φ ≫ ψ))
    (fun l h => (c.mP φ ψ l h).symm) (fun l h => (c.mS φ ψ l h).symm) k.val).symm

variable {c}

/-- **Chain maps.** -/
structure Hom (c c' : CD1 W 𝒞 i j x y) where
  η : ∀ A, VF c c' A A
  nP : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ i),
    c.vP φ l h ≫ (η A').vP l h = (η A).vP l h ≫ c'.vP φ l h
  nS : ∀ {A A' : 𝒞} (φ : A ⟶ A') l (h : l ≤ j),
    c.vS φ l h ≫ (η A').vS l h = (η A).vS l h ≫ c'.vS φ l h

/-- **The natural transformation of a chain map.** -/
def nat (η : Hom c c') : mkF c.toDat ⟶ mkF c'.toDat :=
  mkNat c.toDat c'.toDat (fun A k => (η.η A).vv k.val) (fun A k => (η.η A).W_vv k.val)
    (fun A p h => (η.η A).sqf p.val (mpm_fwd i j h) p.isLt)
    (fun A p h => (η.η A).sqb p.val (mpm_bwd i j h))
    (fun A => (η.η A).vv_src) (fun A => (η.η A).vv_tgt)
    (fun φ k => VF.vv_comp_eq (c.vfOf φ) (η.η _) (η.η _) (c'.vfOf φ) (η.nP φ) (η.nS φ) k.val)

variable (c)

/-- **The chain data of the insertion** of the identity backward arrow at `P_i = S_0`. -/
def ins : CD2 W 𝒞 i j x y where
  P := c.P
  S := c.S
  pf := c.pf
  sf := c.sf
  a := c.a
  w A := eqToHom (c.e A).symm
  b := c.b
  ha := c.ha
  hw A := W_eqToHom W _
  hb := c.hb
  vP := c.vP
  vS := c.vS
  hvP := c.hvP
  hvS := c.hvS
  nP := c.nP
  nS := c.nS
  na := c.na
  nw {A A'} φ := by
    have h := c.nj φ
    calc eqToHom (c.e A).symm ≫ c.vP φ i le_rfl
        = eqToHom (c.e A).symm ≫ (c.vP φ i le_rfl ≫ eqToHom (c.e A')) ≫
            eqToHom (c.e A').symm := by simp
      _ = c.vS φ 0 (Nat.zero_le _) ≫ eqToHom (c.e A').symm := by rw [h]; simp
  nb := c.nb
  iP := c.iP
  iS := c.iS
  mP := c.mP
  mS := c.mS

lemma conj_of_heq {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h : HEq f g) : f ≫ eqToHom hb = eqToHom ha ≫ g := by
  subst ha hb; obtain rfl := eq_of_heq h; simp

lemma insIns_d_val (k : Fin ((mpm2 i j).n + 1)) :
    ((insIns i j).d k).val = if k.val ≤ i + 1 then k.val else k.val - 1 := rfl

lemma insIns_pos_val (p : Fin (mpm2 i j).n) (hp : p.val ≠ (insIns i j).m) :
    ((insIns i j).pos p hp).val = if p.val < i + 1 then p.val else p.val - 1 := rfl

lemma ins_ob (A : 𝒞) (k : Fin ((mpm2 i j).n + 1)) :
    (insDat (insIns i j) c.toDat).ob A k = c.ins.toDat.ob A k := by
  show ob1 i j x y (c.P A) (c.S A) ((insIns i j).d k).val = ob2 i j x y (c.P A) (c.S A) k.val
  rw [insIns_d_val]
  have hk := k.isLt
  change k.val < i + j + 4 at hk
  by_cases h0 : k.val = 0
  · rw [ite_eq_left (by omega), h0, ob1_x, ob2_x]
  by_cases h1 : k.val ≤ i + 1
  · rw [ite_eq_left h1, ob1_P _ _ _ _ h0 h1, ob2_P _ _ _ _ h0 h1]
  by_cases h2 : k.val ≤ i + j + 2
  · rw [ite_eq_right h1, ob1_S _ _ _ _ (c.e A) (by omega) (by omega), ob2_S _ _ _ _ (by omega) h2]
    exact pcg (c.S A) (by omega)
  · rw [ite_eq_right h1, ob1_y _ _ _ _ (by omega), ob2_y _ _ _ _ (by omega)]

/-- **The insertion of the identity backward arrow commutes with chain data**: the actual
insertion functor applied after `mkF c.toDat` is `mkF c.ins.toDat`. -/
theorem ins_eq : mkF c.toDat ⋙ wordMap W (insIns i j).map x y = mkF c.ins.toDat := by
  have hf : ∀ (A : 𝒞) (p : Fin (mpm2 i j).n) (h : (mpm2 i j).s p = true),
      HEq ((insDat (insIns i j) c.toDat).cf A p h) (c.ins.toDat.cf A p h) := by
    intro A p h
    obtain ⟨h0, h1, h2⟩ := mpm2_fwd i j h
    have hp := mpm2_lt i j p
    have hm : p.val ≠ (insIns i j).m := h1
    rw [insDat_cf_ne _ _ _ _ _ hm]
    refine (heq_conj _ _ _).trans ?_
    change HEq (c.fw A ((insIns i j).pos p hm).val
      (mpm_fwd i j (((insIns i j).sgn_pos p hm).trans h)) ((insIns i j).pos p hm).isLt)
      (c.ins.fw A p.val (mpm2_fwd i j h) p.isLt)
    have hpos := insIns_pos_val p hm
    by_cases hP : p.val ≤ i
    · rw [ite_eq_left (by omega)] at hpos
      refine (c.fw_P _ _ _ _ (by omega)).trans ((heq_idx' _ (by omega) _ _).trans
        (c.ins.fw_P _ _ _ _ hP).symm)
    · rw [ite_eq_right (by omega)] at hpos
      refine (c.fw_S _ _ _ _ (by omega)).trans ((heq_idx' _ (by omega) _ _).trans
        (c.ins.fw_S _ _ _ _ hP).symm)
  have hb : ∀ (A : 𝒞) (p : Fin (mpm2 i j).n) (h : (mpm2 i j).s p = false),
      HEq ((insDat (insIns i j) c.toDat).cb A p h) (c.ins.toDat.cb A p h) := by
    intro A p h
    have hp := mpm2_lt i j p
    rcases mpm2_bwd i j h with h0 | h1 | h2
    · have hm : p.val ≠ (insIns i j).m := by change p.val ≠ i + 1; omega
      rw [insDat_cb_ne _ _ _ _ _ hm]
      refine (heq_conj _ _ _).trans ?_
      change HEq (c.bw A ((insIns i j).pos p hm).val
        (mpm_bwd i j (((insIns i j).sgn_pos p hm).trans h))) (c.ins.bw A p.val (mpm2_bwd i j h))
      have hpos := insIns_pos_val p hm
      rw [ite_eq_left (by omega)] at hpos
      exact (c.bw_a _ _ _ (by omega)).trans (c.ins.bw_a _ _ _ h0).symm
    · have hm : p.val = (insIns i j).m := h1
      rw [insDat_cb_eq _ _ _ _ _ hm]
      change HEq _ (c.ins.bw A p.val (mpm2_bwd i j h))
      refine HEq.trans ?_ (c.ins.bw_w _ _ _ h1).symm
      refine heq_eqToHom _ (c.e A).symm ?_
      show ob1 i j x y (c.P A) (c.S A) ((insIns i j).d p.succ).val = c.S A 0 (Nat.zero_le _)
      rw [insIns_d_val]
      simp only [Fin.val_succ]
      rw [ite_eq_right (by omega), ob1_S _ _ _ _ (c.e A) (by omega) (by omega)]
      exact pcg (c.S A) (by omega)
    · have hm : p.val ≠ (insIns i j).m := by change p.val ≠ i + 1; omega
      rw [insDat_cb_ne _ _ _ _ _ hm]
      refine (heq_conj _ _ _).trans ?_
      change HEq (c.bw A ((insIns i j).pos p hm).val
        (mpm_bwd i j (((insIns i j).sgn_pos p hm).trans h))) (c.ins.bw A p.val (mpm2_bwd i j h))
      have hpos := insIns_pos_val p hm
      rw [ite_eq_right (by omega)] at hpos
      exact (c.bw_b _ _ _ (by omega)).trans (c.ins.bw_b _ _ _ h2).symm
  have hv : ∀ {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((mpm2 i j).n + 1)),
      HEq ((insDat (insIns i j) c.toDat).v φ k) (c.ins.toDat.v φ k) := by
    intro A A' φ k
    change HEq ((c.vfOf φ).vv ((insIns i j).d k).val) ((c.ins.vfOf φ).vv k.val)
    have hk := k.isLt
    change k.val < i + j + 4 at hk
    have hd := insIns_d_val k
    by_cases h0 : k.val = 0
    · rw [ite_eq_left (by omega)] at hd
      exact ((c.vfOf φ).vv_x _ (by omega)).trans ((c.ins.vfOf φ).vv_x _ h0).symm
    by_cases h1 : k.val ≤ i + 1
    · rw [ite_eq_left h1] at hd
      refine ((c.vfOf φ).vv_P _ (by omega) (by omega)).trans ?_
      refine HEq.trans ?_ ((c.ins.vfOf φ).vv_P _ h0 h1).symm
      exact heq_idx (c.vP φ) (by omega) _ _
    rw [ite_eq_right h1] at hd
    by_cases h2 : k.val ≤ i + j + 2
    · refine ((c.vfOf φ).vv_S _ (by omega) (by omega)).trans ?_
      refine HEq.trans ?_ ((c.ins.vfOf φ).vv_S _ (by omega) h2).symm
      exact heq_idx (c.vS φ) (by omega) _ _
    · exact ((c.vfOf φ).vv_y _ (by omega)).trans ((c.ins.vfOf φ).vv_y _ (by omega)).symm
  let α := insHom (insIns i j) c.toDat ≫ datHom (insDat (insIns i j) c.toDat) c.ins.toDat
    c.ins_ob (fun A p h => conj_of_heq _ _ (hf A p h)) (fun A p h => conj_of_heq _ _ (hb A p h))
    (fun φ k => conj_of_heq _ _ (hv φ k))
  refine DegreewiseStandardLocalization.BwdIns.functor_eq_of_eqToHom_nat α
    (fun A k => (congrArg (c.toDat.ob A) ((insIns i j).vmap_eq k)).trans (c.ins_ob A k))
    (fun A k => eqToHom_trans (congrArg (c.toDat.ob A) ((insIns i j).vmap_eq k)) (c.ins_ob A k))

end CD1

end One

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
