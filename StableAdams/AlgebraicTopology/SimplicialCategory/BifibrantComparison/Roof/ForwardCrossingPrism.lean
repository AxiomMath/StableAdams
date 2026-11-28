module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HeadWords
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.ColumnInsertion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward crossing prism

The forward (pushout) crossing,
for an arbitrary relative category `(C, W)`. Let `D` be position data of a hammock functor of
shape `(- + - +) τ`, i.e. `X ← U →f V ←i A →g B ⋯`, and let `P, g' : V → P, j : B → P` be the
completed square (`i g' = g j`, `j ∈ W`), natural in `𝒞`. With

* `Q = X ← U →f V →g' P ←j B ⋯` (shape `(- + + -) τ`),
* the padded old tail `O = X ← U →f V ←i A →g B ←1 B ⋯` (identity inserted),
* the padded new tail `N = X ← U →f V ←1 V →g' P ←j B ⋯` (identity inserted into `Q`),
* the new roof `F' = X ← U →(f g') P ←j B ⋯` (columns of `Q` composed),

`prism : mkF O ⟶ mkF N` has components `1, 1, 1, i, j, 1, …`, the single nontrivial square being
the pushout equation; `fwd_zigzag` joins the normalization maps of `mkF D` and `mkF F'` by a
finite zigzag of `Δ[1]`-cylinders.
-/

open CategoryTheory Quiver

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

/-- A position of a word `(head of length h) τ`. -/
abbrev px (H : SWord) (k : ℕ) (hk : k < H.n + τ.n) : Fin (cat H τ).n := ⟨k, hk⟩

/-- A vertex of `(- + - b) τ`. -/
abbrev tv (b : Bool) (k : ℕ) (hk : k ≤ 4 + τ.n := by omega) : Fin ((cat (H4 b) τ).n + 1) :=
  ⟨k, by show k < 4 + τ.n + 1; omega⟩

/-- A position of `(- + - b) τ`. -/
abbrev tp (b : Bool) (k : ℕ) (hk : k < 4 + τ.n := by omega) : Fin (cat (H4 b) τ).n := ⟨k, hk⟩

lemma s_head (H : SWord) (k : ℕ) (hk : k < H.n) (hk' : k < H.n + τ.n) :
    (cat H τ).s ⟨k, hk'⟩ = H.s ⟨k, hk⟩ := by
  rw [cat_s, dite_eq_left hk]

section Fwd

variable (D : Dat W 𝒞 (cat (H4 true) τ) x y)

lemma t_s0 (b : Bool) : (cat (H4 b) τ).s (tp b 0) = false := s_head (H4 b) 0 (by show 0 < 4; omega) _
lemma t_s1 (b : Bool) : (cat (H4 b) τ).s (tp b 1) = true := s_head (H4 b) 1 (by show 1 < 4; omega) _
lemma t_s2 (b : Bool) : (cat (H4 b) τ).s (tp b 2) = false := s_head (H4 b) 2 (by show 2 < 4; omega) _
lemma t_s3 (b : Bool) : (cat (H4 b) τ).s (tp b 3) = b := s_head (H4 b) 3 (by show 3 < 4; omega) _

/-- **Forward crossing data**: the completed square `i g' = g j` and its functoriality. -/
structure FwdData where
  P : 𝒞 → C
  g' : ∀ A, D.ob A (tv true 2) ⟶ P A
  j : ∀ A, D.ob A (tv true 4) ⟶ P A
  hj : ∀ A, W (j A)
  sq : ∀ A, D.cb A _ (t_s2 true) ≫ g' A = D.cf A _ (t_s3 true) ≫ j A
  vP : ∀ {A A' : 𝒞} (_ : A ⟶ A'), P A ⟶ P A'
  hvP : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (vP φ)
  natg : ∀ {A A' : 𝒞} (φ : A ⟶ A'), g' A ≫ vP φ = D.v φ _ ≫ g' A'
  natj : ∀ {A A' : 𝒞} (φ : A ⟶ A'), j A ≫ vP φ = D.v φ _ ≫ j A'
  vPid : ∀ A, vP (𝟙 A) = 𝟙 _
  vPcomp : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), vP (φ ≫ ψ) = vP φ ≫ vP ψ

end Fwd

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

lemma s_lt (H : SWord) (p : Fin (cat H τ).n) (hp : p.val < H.n) :
    (cat H τ).s p = H.s ⟨p.val, hp⟩ := by rw [cat_s, dite_eq_left hp]

lemma hpp_s (p : Fin (cat Hpp τ).n) (hp : p.val < 4) :
    (cat Hpp τ).s p = decide (p.val = 1 ∨ p.val = 2) := by
  rw [s_lt Hpp p hp]
  obtain ⟨k, hk⟩ := p
  simp only at hp ⊢
  interval_cases k <;> rfl

lemma h4_s (b : Bool) (p : Fin (cat (H4 b) τ).n) (hp : p.val < 4) :
    (cat (H4 b) τ).s p = if p.val = 3 then b else decide (p.val = 1) := by
  rw [s_lt (H4 b) p hp]
  obtain ⟨k, hk⟩ := p
  simp only at hp ⊢
  interval_cases k <;> rfl

lemma h5_s (p : Fin (cat H5 τ).n) (hp : p.val < 5) :
    (cat H5 τ).s p = decide (p.val = 1 ∨ p.val = 3) := by
  rw [s_lt H5 p hp]
  obtain ⟨k, hk⟩ := p
  simp only at hp ⊢
  interval_cases k <;> rfl

lemma mpm_s (p : Fin (cat ReducedFreeAlgebraMonad.MixedConv.mpm τ).n) (hp : p.val < 3) :
    (cat ReducedFreeAlgebraMonad.MixedConv.mpm τ).s p = decide (p.val = 1) := by
  rw [s_lt ReducedFreeAlgebraMonad.MixedConv.mpm p hp]
  obtain ⟨k, hk⟩ := p
  simp only at hp ⊢
  interval_cases k <;> rfl

lemma tail_s (H : SWord) (p : Fin (cat H τ).n) (hp : H.n ≤ p.val) :
    (cat H τ).s p = τ.s ⟨p.val - H.n, by have := p.isLt; simp only [cat] at this; omega⟩ := by
  rw [cat_s, dite_eq_right (by omega)]

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

/-! ### The word maps of the forward crossing -/

/-- Insert the padding `- ` after the forward letter: `(- + - +) τ → (- + - + -) τ`. -/
def I4f : Ins (cat (H4 true) τ) (cat H5 τ) where
  m := 4
  hm := by show 4 ≤ 4 + τ.n; omega
  hn := by show 5 + τ.n = 4 + τ.n + 1; omega
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 4 + τ.n at hk
    by_cases hj : k < 4
    · rw [h5_s _ (by simp only; split_ifs <;> omega), h4_s _ _ hj]
      simp only [ite_eq_left hj]
      interval_cases k <;> rfl
    · rw [tail_s H5 _ (by simp only [ite_eq_right hj]; show 5 ≤ k + 1; omega),
        tail_s (H4 true) _ (by show 4 ≤ k; omega)]
      congr 2; simp only [ite_eq_right hj]; show k + 1 - 5 = k - 4; omega

/-- Insert the padding `-` between the two forward letters: `(- + + -) τ → (- + - + -) τ`. -/
def I2f : Ins (cat Hpp τ) (cat H5 τ) where
  m := 2
  hm := by show 2 ≤ 4 + τ.n; omega
  hn := by show 5 + τ.n = 4 + τ.n + 1; omega
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 4 + τ.n at hk
    by_cases hj : k < 4
    · rw [h5_s _ (by simp only; split_ifs <;> omega), hpp_s _ hj]
      interval_cases k <;> rfl
    · rw [tail_s H5 _ (by simp only; split_ifs <;> first | omega | (show 5 ≤ k + 1; omega)),
        tail_s Hpp _ (by show 4 ≤ k; omega)]
      congr 2; simp only [ite_eq_right (show ¬ k < 2 by omega)]; show k + 1 - 5 = k - 4; omega

/-- Compose the two forward letters: `(- + + -) τ → (- + -) τ`. -/
def M1f : Mrg (cat Hpp τ) (cat mpm τ) where
  m := 1
  hn := by show 4 + τ.n = 3 + τ.n + 1; omega
  hm := by show 2 < 4 + τ.n; omega
  same := by rw [hpp_s _ (show 1 < 4 by omega), hpp_s _ (show 1 + 1 < 4 by omega)]; rfl
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 4 + τ.n at hk
    by_cases hj : k < 4
    · rw [mpm_s _ (by simp only; split_ifs <;> omega), hpp_s _ hj]
      interval_cases k <;> rfl
    · rw [tail_s mpm _ (by simp only; split_ifs <;> first | omega | (show 3 ≤ k - 1; omega)),
        tail_s Hpp _ (by show 4 ≤ k; omega)]
      congr 2; simp only [ite_eq_right (show ¬ k ≤ 1 by omega)]; show k - 1 - 3 = k - 4; omega

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

/-! ### The data `Q = X ← U →f V →g' P ←j B ⋯` -/

lemma qf_sgn (p : Fin (cat Hpp τ).n) (hp : p.val ≠ 2) (h : (cat Hpp τ).s p = true) :
    (cat (H4 true) τ).s p = true ∧ p.val ≠ 3 := by
  by_cases h4 : p.val < 4
  · rw [hpp_s p h4] at h
    rw [h4_s true p h4]
    simp only [decide_eq_true_eq] at h
    refine ⟨?_, by omega⟩
    rw [ite_eq_right (by omega)]; simp; omega
  · refine ⟨?_, by omega⟩
    rw [tail_s (H4 true) p (by show 4 ≤ p.val; omega)]
    rw [tail_s Hpp p (by show 4 ≤ p.val; omega)] at h
    exact h

lemma qb_sgn (p : Fin (cat Hpp τ).n) (hp : p.val ≠ 3) (h : (cat Hpp τ).s p = false) :
    (cat (H4 true) τ).s p = false ∧ p.val ≠ 2 := by
  by_cases h4 : p.val < 4
  · rw [hpp_s p h4] at h
    rw [h4_s true p h4]
    simp only [decide_eq_false_iff_not] at h
    refine ⟨?_, by omega⟩
    rw [ite_eq_right hp]; simp; omega
  · refine ⟨?_, by omega⟩
    rw [tail_s (H4 true) p (by show 4 ≤ p.val; omega)]
    rw [tail_s Hpp p (by show 4 ≤ p.val; omega)] at h
    exact h

section Q

variable (D : Dat W 𝒞 (cat (H4 true) τ) x y) (FD : FwdData D)

/-- The objects of `Q`. -/
def qOb (A : 𝒞) (k : Fin ((cat Hpp τ).n + 1)) : C := if k.val = 3 then FD.P A else D.ob A k

variable {D FD}

lemma qOb_ne {A : 𝒞} {k : Fin ((cat Hpp τ).n + 1)} (hk : k.val ≠ 3) :
    qOb D FD A k = D.ob A k := ite_eq_right hk

lemma qOb_eq {A : 𝒞} {k : Fin ((cat Hpp τ).n + 1)} (hk : k.val = 3) :
    qOb D FD A k = FD.P A := ite_eq_left hk

variable (D FD)

/-- **`Q = X ← U →f V →g' P ←j B ⋯`.** -/
def qDat : Dat W 𝒞 (cat Hpp τ) x y where
  ob := qOb D FD
  cf A p h := if hp : p.val = 2 then
      eqToHom ((qOb_ne (k := p.castSucc) (by simp [hp])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [hp])))) ≫ FD.g' A ≫
        eqToHom (qOb_eq (k := p.succ) (by simp [hp])).symm
    else eqToHom (qOb_ne (k := p.castSucc) (by simpa using (qf_sgn p hp h).2)) ≫
      D.cf A p (qf_sgn p hp h).1 ≫ eqToHom (qOb_ne (k := p.succ) (by simp; omega)).symm
  cb A p h := if hp : p.val = 3 then
      eqToHom ((qOb_ne (k := p.succ) (by simp [hp])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [hp])))) ≫ FD.j A ≫
        eqToHom (qOb_eq (k := p.castSucc) (by simp [hp])).symm
    else eqToHom (qOb_ne (k := p.succ) (by simp; have := (qb_sgn p hp h).2; omega)) ≫
      D.cb A p (qb_sgn p hp h).1 ≫ eqToHom (qOb_ne (k := p.castSucc) (by simpa using hp)).symm
  hb A p h := by
    split_ifs with hp
    · exact W_conj W (FD.hj A) _ _
    · exact W_conj W (D.hb _ _ _) _ _
  src A := (qOb_ne (by simp)).trans (D.src A)
  tgt A := (qOb_ne (by simp [cat, Hpp]; omega)).trans (D.tgt A)
  v φ k := if hk : k.val = 3 then
      eqToHom (qOb_eq hk) ≫ FD.vP φ ≫ eqToHom (qOb_eq hk).symm
    else eqToHom (qOb_ne hk) ≫ D.v φ k ≫ eqToHom (qOb_ne hk).symm
  hv φ k := by
    split_ifs with hk
    · exact W_conj W (FD.hvP φ) _ _
    · exact W_conj W (D.hv φ _) _ _
  natf φ p h := by
    by_cases hp : p.val = 2
    · simp only [dite_eq_left hp, dite_eq_left (show (p.succ).val = 3 by simp [hp]),
        dite_eq_right (show (p.castSucc).val ≠ 3 by simp [hp])]
      obtain rfl : p = ⟨2, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext hp
      exact cj_sq (FD.natg φ) _ _ _ _ _ _ _ _
    · have h3 := (qf_sgn p hp h).2
      simp only [dite_eq_right hp, dite_eq_right (show (p.succ).val ≠ 3 by simp; omega),
        dite_eq_right (show (p.castSucc).val ≠ 3 by simpa using h3)]
      exact cj_sq (D.natf φ p _) _ _ _ _ _ _ _ _
  natb φ p h := by
    by_cases hp : p.val = 3
    · simp only [dite_eq_left hp, dite_eq_left (show (p.castSucc).val = 3 by simp [hp]),
        dite_eq_right (show (p.succ).val ≠ 3 by simp [hp])]
      obtain rfl : p = ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext hp
      exact cj_sq (FD.natj φ) _ _ _ _ _ _ _ _
    · have h2 := (qb_sgn p hp h).2
      simp only [dite_eq_right hp, dite_eq_right (show (p.succ).val ≠ 3 by simp; omega),
        dite_eq_right (show (p.castSucc).val ≠ 3 by simpa using hp)]
      exact cj_sq (D.natb φ p _) _ _ _ _ _ _ _ _
  vsrc φ := by
    rw [dite_eq_right (by simp)]
    erw [D.vsrc]
    exact eqToHom_three _ _ _ _
  vtgt φ := by
    rw [dite_eq_right (by simp [cat, Hpp]; omega)]
    erw [D.vtgt]
    exact eqToHom_three _ _ _ _
  vid A k := by
    split_ifs with hk
    · rw [FD.vPid]; simp
    · erw [D.vid]; simp
  vcomp φ ψ k := by
    split_ifs with hk
    · rw [FD.vPcomp]; simp
    · erw [D.vcomp]; simp


variable {D FD}

lemma qDat_cf_two (A : 𝒞) (p : Fin (cat Hpp τ).n) (h : (cat Hpp τ).s p = true) (hp : p.val = 2) :
    (qDat D FD).cf A p h = eqToHom ((qOb_ne (k := p.castSucc) (by simp [hp])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [hp])))) ≫ FD.g' A ≫
        eqToHom (qOb_eq (k := p.succ) (by simp [hp])).symm := dite_eq_left hp

lemma qDat_cf_ne (A : 𝒞) (p : Fin (cat Hpp τ).n) (h : (cat Hpp τ).s p = true) (hp : p.val ≠ 2) :
    (qDat D FD).cf A p h = eqToHom (qOb_ne (k := p.castSucc) (by simpa using (qf_sgn p hp h).2)) ≫
      D.cf A p (qf_sgn p hp h).1 ≫ eqToHom (qOb_ne (k := p.succ) (by simp; omega)).symm :=
  dite_eq_right hp

lemma qDat_cb_three (A : 𝒞) (p : Fin (cat Hpp τ).n) (h : (cat Hpp τ).s p = false)
    (hp : p.val = 3) :
    (qDat D FD).cb A p h = eqToHom ((qOb_ne (k := p.succ) (by simp [hp])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [hp])))) ≫ FD.j A ≫
        eqToHom (qOb_eq (k := p.castSucc) (by simp [hp])).symm := dite_eq_left hp

lemma qDat_cb_ne (A : 𝒞) (p : Fin (cat Hpp τ).n) (h : (cat Hpp τ).s p = false)
    (hp : p.val ≠ 3) :
    (qDat D FD).cb A p h = eqToHom (qOb_ne (k := p.succ) (by simp; have := (qb_sgn p hp h).2; omega)) ≫
      D.cb A p (qb_sgn p hp h).1 ≫ eqToHom (qOb_ne (k := p.castSucc) (by simpa using hp)).symm :=
  dite_eq_right hp

lemma qDat_v_three {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat Hpp τ).n + 1)) (hk : k.val = 3) :
    (qDat D FD).v φ k = eqToHom (qOb_eq hk) ≫ FD.vP φ ≫ eqToHom (qOb_eq hk).symm := dite_eq_left hk

lemma qDat_v_ne {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat Hpp τ).n + 1)) (hk : k.val ≠ 3) :
    (qDat D FD).v φ k = eqToHom (qOb_ne hk) ≫ D.v φ k ≫ eqToHom (qOb_ne hk).symm := dite_eq_right hk

end Q

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

/-! ### Index congruences for data -/

omit [W.IsMultiplicative] in
lemma Dat.tail_f {s : SWord} (D : Dat W 𝒞 s x y) (A : 𝒞) {i i' : Fin s.n} (e : i = i')
    (h : s.s i = true) (h' : s.s i' = true) {a₁ b₁ a₂ b₂ a₃ b₃ : C}
    (e₁ : a₁ = D.ob A i.castSucc) (e₂ : D.ob A i.succ = b₁) (e₃ : b₁ = b₂) (e₄ : a₁ = a₂)
    (e₅ : a₂ = a₃) (e₆ : a₃ = D.ob A i'.castSucc) (e₇ : D.ob A i'.succ = b₃) (e₈ : b₃ = b₂) :
    (eqToHom e₁ ≫ D.cf A i h ≫ eqToHom e₂) ≫ eqToHom e₃ =
      eqToHom e₄ ≫ (eqToHom e₅ ≫ (eqToHom e₆ ≫ D.cf A i' h' ≫ eqToHom e₇) ≫ eqToHom e₈) := by
  subst e; exact cj_sq_ee2 _ _ _ _ _ _ _ _ _

omit [W.IsMultiplicative] in
lemma Dat.tail_b {s : SWord} (D : Dat W 𝒞 s x y) (A : 𝒞) {i i' : Fin s.n} (e : i = i')
    (h : s.s i = false) (h' : s.s i' = false) {a₁ b₁ a₂ b₂ a₃ b₃ : C}
    (e₁ : a₁ = D.ob A i.succ) (e₂ : D.ob A i.castSucc = b₁) (e₃ : b₁ = b₂) (e₄ : a₁ = a₂)
    (e₅ : a₂ = a₃) (e₆ : a₃ = D.ob A i'.succ) (e₇ : D.ob A i'.castSucc = b₃) (e₈ : b₃ = b₂) :
    (eqToHom e₁ ≫ D.cb A i h ≫ eqToHom e₂) ≫ eqToHom e₃ =
      eqToHom e₄ ≫ (eqToHom e₅ ≫ (eqToHom e₆ ≫ D.cb A i' h' ≫ eqToHom e₇) ≫ eqToHom e₈) := by
  subst e; exact cj_sq_ee2 _ _ _ _ _ _ _ _ _

omit [W.IsMultiplicative] in
lemma Dat.tail_v {s : SWord} (D : Dat W 𝒞 s x y) {A A' : 𝒞} (φ : A ⟶ A')
    {k k' : Fin (s.n + 1)} (e : k = k') {z z' : C} (e₁ : D.ob A' k = z') (e₂ : D.ob A k = z)
    (e₃ : z = D.ob A k') (e₄ : D.ob A' k' = z') :
    D.v φ k ≫ eqToHom e₁ = eqToHom e₂ ≫ (eqToHom e₃ ≫ D.v φ k' ≫ eqToHom e₄) := by
  subst e; subst e₁ e₂; simp

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

lemma I4f_dv (k : Fin ((cat H5 τ).n + 1)) :
    ((I4f (τ := τ)).d k).val = if k.val ≤ 4 then k.val else k.val - 1 := rfl

lemma I2f_dv (k : Fin ((cat H5 τ).n + 1)) :
    ((I2f (τ := τ)).d k).val = if k.val ≤ 2 then k.val else k.val - 1 := rfl

lemma I4f_posv (p : Fin (cat H5 τ).n) (hp : p.val ≠ 4) :
    ((I4f (τ := τ)).pos p hp).val = if p.val < 4 then p.val else p.val - 1 := rfl

lemma I2f_posv (p : Fin (cat H5 τ).n) (hp : p.val ≠ 2) :
    ((I2f (τ := τ)).pos p hp).val = if p.val < 2 then p.val else p.val - 1 := rfl

section Prism

variable (D : Dat W 𝒞 (cat (H4 true) τ) x y) (FD : FwdData D)

/-- The padded old tail `O = X ← U → V ← A → B ←1 B ⋯`. -/
abbrev oDat : Dat W 𝒞 (cat H5 τ) x y := insDat I4f D

/-- The padded new tail `N = X ← U → V ←1 V → P ← B ⋯`. -/
abbrev nDat : Dat W 𝒞 (cat H5 τ) x y := insDat I2f (qDat D FD)

/-- The new roof `F' = X ← U →(f g') P ←j B ⋯`. -/
abbrev fDat : Dat W 𝒞 (cat mpm τ) x y := mrgDat M1f (qDat D FD)

lemma eO (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h3 : k.val ≠ 3) (h4 : k.val ≠ 4) :
    (oDat D).ob A k = (nDat D FD).ob A k := by
  change D.ob A _ = qOb D FD A _
  rw [qOb_ne (by rw [I2f_dv]; split_ifs <;> omega)]
  exact congrArg (D.ob A) (Fin.ext (by rw [I4f_dv, I2f_dv]; split_ifs <;> omega))

lemma e3a (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h3 : k.val = 3) :
    (oDat D).ob A k = D.ob A (tv true 3) :=
  congrArg (D.ob A) (Fin.ext (by rw [I4f_dv]; simp [h3]))

lemma e3b (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h3 : k.val = 3) :
    D.ob A (tv true 2) = (nDat D FD).ob A k := by
  change _ = qOb D FD A _
  rw [qOb_ne (by rw [I2f_dv]; simp [h3])]
  exact congrArg (D.ob A) (Fin.ext (by rw [I2f_dv]; simp [h3]))

lemma e4a (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h4 : k.val = 4) :
    (oDat D).ob A k = D.ob A (tv true 4) :=
  congrArg (D.ob A) (Fin.ext (by rw [I4f_dv]; simp [h4]))

lemma e4b (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h4 : k.val = 4) :
    FD.P A = (nDat D FD).ob A k := by
  change _ = qOb D FD A _
  rw [qOb_eq (by rw [I2f_dv]; simp [h4])]

/-- The components `1, 1, 1, i, j, 1, …` of the forward prism. -/
def prismη (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) : (oDat D).ob A k ⟶ (nDat D FD).ob A k :=
  if h3 : k.val = 3 then
    eqToHom (e3a D A k h3) ≫ D.cb A (tp true 2) (t_s2 true) ≫ eqToHom (e3b D FD A k h3)
  else if h4 : k.val = 4 then
    eqToHom (e4a D A k h4) ≫ FD.j A ≫ eqToHom (e4b D FD A k h4)
  else eqToHom (eO D FD A k h3 h4)


variable {D FD}

lemma prismη_three (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h3 : k.val = 3) :
    prismη D FD A k =
      eqToHom (e3a D A k h3) ≫ D.cb A (tp true 2) (t_s2 true) ≫ eqToHom (e3b D FD A k h3) :=
  dite_eq_left h3

lemma prismη_four (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h4 : k.val = 4) :
    prismη D FD A k = eqToHom (e4a D A k h4) ≫ FD.j A ≫ eqToHom (e4b D FD A k h4) := by
  rw [prismη, dite_eq_right (by omega), dite_eq_left h4]

lemma prismη_ne (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) (h3 : k.val ≠ 3) (h4 : k.val ≠ 4) :
    prismη D FD A k = eqToHom (eO D FD A k h3 h4) := by
  rw [prismη, dite_eq_right h3, dite_eq_right h4]

end Prism

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

section Prism2

variable (D : Dat W 𝒞 (cat (H4 true) τ) x y) (FD : FwdData D)

lemma I4f_m : (I4f (τ := τ)).m = 4 := rfl
lemma I2f_m : (I2f (τ := τ)).m = 2 := rfl

lemma prism_sqf (A : 𝒞) (p : Fin (cat H5 τ).n) (h : (cat H5 τ).s p = true) :
    (oDat D).cf A p h ≫ prismη D FD A p.succ = prismη D FD A p.castSucc ≫ (nDat D FD).cf A p h := by
  have hp' : p.val = 1 ∨ p.val = 3 ∨ 5 ≤ p.val := by
    by_cases h5 : p.val < 5
    · rw [h5_s p h5] at h; simp at h; omega
    · omega
  rcases hp' with h1 | h3 | h5
  · rw [insDat_cf_ne _ _ _ _ _ (by rw [I4f_m]; omega), insDat_cf_ne _ _ _ _ _ (by rw [I2f_m]; omega),
      qDat_cf_ne _ _ _ (by show (if p.val < 2 then p.val else p.val - 1) ≠ 2; split_ifs <;> omega),
      prismη_ne _ _ (by simp; omega) (by simp; omega), prismη_ne _ _ (by simp; omega) (by simp; omega)]
    refine D.tail_f A ?_ _ _ _ _ _ _ _ _ _ _
    exact Fin.ext (by
      show (if p.val < 4 then p.val else p.val - 1) = (if p.val < 2 then p.val else p.val - 1)
      split_ifs <;> omega)
  · obtain rfl : p = ⟨3, show 3 < (cat H5 τ).n from
        Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 τ.n)⟩ := Fin.ext h3
    rw [insDat_cf_ne _ _ _ _ _ (by rw [I4f_m]; simp), insDat_cf_ne _ _ _ _ _ (by rw [I2f_m]; simp),
      qDat_cf_two _ _ _ (by show (if 3 < 2 then 3 else 3 - 1) = 2; decide),
      prismη_four _ _ (by simp), prismη_three _ _ (by simp)]
    exact cj_sq_n (FD.sq A).symm _ _ _ _ _ _ _ _ _ _
  · rw [insDat_cf_ne _ _ _ _ _ (by rw [I4f_m]; omega), insDat_cf_ne _ _ _ _ _ (by rw [I2f_m]; omega),
      qDat_cf_ne _ _ _ (by show (if p.val < 2 then p.val else p.val - 1) ≠ 2; split_ifs <;> omega),
      prismη_ne _ _ (by simp; omega) (by simp; omega), prismη_ne _ _ (by simp; omega) (by simp; omega)]
    refine D.tail_f A ?_ _ _ _ _ _ _ _ _ _ _
    exact Fin.ext (by
      show (if p.val < 4 then p.val else p.val - 1) = (if p.val < 2 then p.val else p.val - 1)
      split_ifs <;> omega)

lemma prism_sqb (A : 𝒞) (p : Fin (cat H5 τ).n) (h : (cat H5 τ).s p = false) :
    (oDat D).cb A p h ≫ prismη D FD A p.castSucc =
      prismη D FD A p.succ ≫ (nDat D FD).cb A p h := by
  have hp' : p.val = 0 ∨ p.val = 2 ∨ p.val = 4 ∨ 5 ≤ p.val := by
    by_cases h5 : p.val < 5
    · rw [h5_s p h5] at h; simp at h; omega
    · omega
  rcases hp' with h0 | h2 | h4 | h5
  · rw [insDat_cb_ne _ _ _ _ _ (by rw [I4f_m]; omega), insDat_cb_ne _ _ _ _ _ (by rw [I2f_m]; omega),
      qDat_cb_ne _ _ _ (by show (if p.val < 2 then p.val else p.val - 1) ≠ 3; split_ifs <;> omega),
      prismη_ne _ _ (by simp; omega) (by simp; omega), prismη_ne _ _ (by simp; omega) (by simp; omega)]
    refine D.tail_b A ?_ _ _ _ _ _ _ _ _ _ _
    exact Fin.ext (by
      show (if p.val < 4 then p.val else p.val - 1) = (if p.val < 2 then p.val else p.val - 1)
      split_ifs <;> omega)
  · obtain rfl : p = ⟨2, show 2 < (cat H5 τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 τ.n)⟩ := Fin.ext h2
    rw [insDat_cb_ne _ _ _ _ _ (by rw [I4f_m]; simp), insDat_cb_eq _ _ _ _ _ (by rw [I2f_m]),
      prismη_ne _ _ (by simp) (by simp), prismη_three _ _ (by simp)]
    exact cj_ee _ _ _ _ _ _ _
  · obtain rfl : p = ⟨4, show 4 < (cat H5 τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 τ.n)⟩ := Fin.ext h4
    rw [insDat_cb_eq _ _ _ _ _ (by rw [I4f_m]), insDat_cb_ne _ _ _ _ _ (by rw [I2f_m]; simp),
      qDat_cb_three _ _ _ (by show (if 4 < 2 then 4 else 4 - 1) = 3; decide),
      prismη_four _ _ (by simp), prismη_ne _ _ (by simp) (by simp)]
    exact cj_e_n _ _ _ _ _ _ _ _ _
  · rw [insDat_cb_ne _ _ _ _ _ (by rw [I4f_m]; omega), insDat_cb_ne _ _ _ _ _ (by rw [I2f_m]; omega),
      qDat_cb_ne _ _ _ (by show (if p.val < 2 then p.val else p.val - 1) ≠ 3; split_ifs <;> omega),
      prismη_ne _ _ (by simp; omega) (by simp; omega), prismη_ne _ _ (by simp; omega) (by simp; omega)]
    refine D.tail_b A ?_ _ _ _ _ _ _ _ _ _ _
    exact Fin.ext (by
      show (if p.val < 4 then p.val else p.val - 1) = (if p.val < 2 then p.val else p.val - 1)
      split_ifs <;> omega)

lemma prism_nat {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat H5 τ).n + 1)) :
    (oDat D).v φ k ≫ prismη D FD A' k = prismη D FD A k ≫ (nDat D FD).v φ k := by
  rw [insDat_v, insDat_v]
  by_cases h3 : k.val = 3
  · obtain rfl : k = ⟨3, show 3 < (cat H5 τ).n + 1 from
        Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 (τ.n + 1))⟩ := Fin.ext h3
    rw [prismη_three _ _ (by simp), prismη_three _ _ (by simp),
      qDat_v_ne _ _ (by show (if 3 ≤ 2 then 3 else 3 - 1) ≠ 3; decide)]
    exact cj_v (D.natb φ (tp true 2) (t_s2 true)) _ _ _ _ _ _
  by_cases h4 : k.val = 4
  · obtain rfl : k = ⟨4, show 4 < (cat H5 τ).n + 1 from
        Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 (τ.n + 1))⟩ := Fin.ext h4
    rw [prismη_four _ _ (by simp), prismη_four _ _ (by simp),
      qDat_v_three _ _ (by show (if 4 ≤ 2 then 4 else 4 - 1) = 3; decide)]
    exact cj_v (FD.natj φ) _ _ _ _ _ _
  · rw [prismη_ne _ _ h3 h4, prismη_ne _ _ h3 h4,
      qDat_v_ne _ _ (by show (if k.val ≤ 2 then k.val else k.val - 1) ≠ 3; split_ifs <;> omega)]
    refine D.tail_v φ ?_ _ _ _ _
    exact Fin.ext (by
      show (if k.val ≤ 4 then k.val else k.val - 1) = (if k.val ≤ 2 then k.val else k.val - 1)
      split_ifs <;> omega)

lemma prismη_mem (A : 𝒞) (k : Fin ((cat H5 τ).n + 1)) : W (prismη D FD A k) := by
  by_cases h3 : k.val = 3
  · rw [prismη_three _ _ h3]
    exact W.comp_mem _ _ (W_eqToHom W _) (W.comp_mem _ _ (D.hb A _ _) (W_eqToHom W _))
  by_cases h4 : k.val = 4
  · rw [prismη_four _ _ h4]
    exact W.comp_mem _ _ (W_eqToHom W _) (W.comp_mem _ _ (FD.hj A) (W_eqToHom W _))
  · rw [prismη_ne _ _ h3 h4]; exact W_eqToHom W _

/-- **The forward prism** `O ⟶ N`. -/
def prism : mkF (oDat D) ⟶ mkF (nDat D FD) :=
  mkNat _ _ (prismη D FD) (prismη_mem D FD) (prism_sqf D FD) (prism_sqb D FD)
    (fun A => prismη_ne _ _ (by simp) (by simp))
    (fun A => prismη_ne _ _ (by simp [cat, H5]; omega) (by simp [cat, H5]; omega))
    (fun φ k => prism_nat D FD φ k)

end Prism2

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {τ : SWord} {x y : C}

/-- **The forward crossing zigzag**: the normalization maps of `X ← U → V ← A → B ⋯` and of the
new roof `X ← U →(f g') P ←j B ⋯` are joined by a finite zigzag of `Δ[1]`-cylinders (insertion
of the padding, the prism, removal of the padding, composition of the parameter columns). -/
theorem fwd_zigzag {𝒞 : Type (max u v)} [Category.{v} 𝒞] (D : Dat W 𝒞 (cat (H4 true) τ) x y)
    (FD : FwdData D) :
    ZigzagHomotopic (nerveMap (mkF D) ≫ normMap W (cat (H4 true) τ) x y)
      (nerveMap (mkF (fDat D FD)) ≫ normMap W (cat mpm τ) x y) := by
  have e1 := normMap_wordMap (W := W) (I4f (τ := τ)).map (mkF D)
  have c1 := cyl_normMap (insHom I4f D)
  have c2 := cyl_normMap (prism D FD)
  have c3 := cyl_normMap (insHom I2f (qDat D FD))
  have e3 := normMap_wordMap (W := W) (I2f (τ := τ)).map (mkF (qDat D FD))
  have c4 := cyl_normMap (mrgHom M1f (qDat D FD))
  have e4 := normMap_wordMap (W := W) (M1f (τ := τ)).map (mkF (qDat D FD))
  rw [← e1]
  refine (Relation.EqvGen.rel _ _ c1).trans _ _ _ ((Relation.EqvGen.rel _ _ c2).trans _ _ _ ?_)
  refine (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ c3)).trans _ _ _ ?_
  rw [e3, ← e4]
  exact Relation.EqvGen.rel _ _ c4

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
