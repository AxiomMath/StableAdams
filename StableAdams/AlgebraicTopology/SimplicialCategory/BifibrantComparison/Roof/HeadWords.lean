module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.Concatenation
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Head words and conjugation lemmas for roof crossings

The head words of the crossing
prisms (`H4 b = (- + - b)`, `Hpp = (- + + -)`, `H5 = (- + - + -)`, with `mpm = (- + -)`), the sign
formula for concatenations (`cat_s`), and `eqToHom` conjugation identities used to compare
columns.
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit

/-- `(- + - b)`. -/
def H4 (b : Bool) : SWord := ⟨4, ![false, true, false, b]⟩

/-- `(- + + -)`. -/
def Hpp : SWord := ⟨4, ![false, true, true, false]⟩

/-- `(- + - + -)`. -/
def H5 : SWord := ⟨5, ![false, true, false, true, false]⟩

lemma cat_s (H τ : SWord) (j : Fin (cat H τ).n) :
    (cat H τ).s j = if h : j.val < H.n then H.s ⟨j, h⟩ else
      τ.s ⟨j.val - H.n, by have := j.isLt; simp only [cat] at this; omega⟩ := by
  change Fin.append H.s τ.s j = _
  split_ifs with h
  · exact (congrArg (Fin.append H.s τ.s)
      (show (j : Fin (H.n + τ.n)) = Fin.castAdd τ.n ⟨j, h⟩ from Fin.ext rfl)).trans
      (Fin.append_left _ _ _)
  · have hj := j.isLt
    simp only [cat] at hj
    exact (congrArg (Fin.append H.s τ.s)
      (show (j : Fin (H.n + τ.n)) = Fin.natAdd H.n ⟨j.val - H.n, by omega⟩ from
        Fin.ext (by simp; omega))).trans (Fin.append_right _ _ _)

variable {C : Type u} [Category.{v} C]

/-- Conjugated commutative squares. -/
lemma cj_sq {a b c d a₁ b₁ c₁ d₁ : C} {X : a ⟶ b} {Y : b ⟶ d} {Y' : a ⟶ c} {X' : c ⟶ d}
    (h : X ≫ Y = Y' ≫ X') (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = b) (e₄ : d = d₁)
    (e₅ : a₁ = a) (e₆ : c = c₁) (e₇ : c₁ = c) (e₈ : d = d₁) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ (eqToHom e₃ ≫ Y ≫ eqToHom e₄) =
      (eqToHom e₅ ≫ Y' ≫ eqToHom e₆) ≫ (eqToHom e₇ ≫ X' ≫ eqToHom e₈) := by
  subst_vars; simpa using h

/-- Conjugated squares with plain `eqToHom` vertical arrows. -/
lemma cj_sq_ee {a b a₁ b₁ a₂ b₂ : C} (X : a ⟶ b) (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = b₂)
    (e₄ : a₁ = a₂) (e₅ : a₂ = a) (e₆ : b = b₂) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ eqToHom e₃ = eqToHom e₄ ≫ (eqToHom e₅ ≫ X ≫ eqToHom e₆) := by
  subst_vars; simp

/-- Doubly conjugated version. -/
lemma cj_sq_ee2 {a b a₁ b₁ a₂ b₂ a₃ b₃ : C} (X : a ⟶ b) (e₁ : a₁ = a) (e₂ : b = b₁)
    (e₃ : b₁ = b₂) (e₄ : a₁ = a₂) (e₅ : a₂ = a₃) (e₆ : a₃ = a) (e₇ : b = b₃) (e₈ : b₃ = b₂) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ eqToHom e₃ =
      eqToHom e₄ ≫ (eqToHom e₅ ≫ (eqToHom e₆ ≫ X ≫ eqToHom e₇) ≫ eqToHom e₈) := by
  subst_vars; simp

lemma cj_sq_n {a b c d a₁ b₁ c₁ d₁ c₂ d₂ : C} {X : a ⟶ b} {Y : b ⟶ d} {Y' : a ⟶ c}
    {X' : c ⟶ d} (h : X ≫ Y = Y' ≫ X') (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = b) (e₄ : d = d₁)
    (e₅ : a₁ = a) (e₆ : c = c₁) (e₇ : c₁ = c₂) (e₈ : c₂ = c) (e₉ : d = d₂) (e₁₀ : d₂ = d₁) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ (eqToHom e₃ ≫ Y ≫ eqToHom e₄) =
      (eqToHom e₅ ≫ Y' ≫ eqToHom e₆) ≫ (eqToHom e₇ ≫ (eqToHom e₈ ≫ X' ≫ eqToHom e₉) ≫
        eqToHom e₁₀) := by
  subst_vars; simpa using h

lemma cj_ee {a b a₁ b₁ c : C} (X : a ⟶ b) (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = c)
    (e₄ : a₁ = a) (e₅ : b = b₁) (e₆ : b₁ = c) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ eqToHom e₃ = (eqToHom e₄ ≫ X ≫ eqToHom e₅) ≫ eqToHom e₆ := by
  subst_vars; simp

lemma cj_e_n {a b a₀ a₁ b₁ a₂ a₃ b₃ : C} (X : a ⟶ b) (e₀ : a₀ = a₁) (e₁ : a₁ = a)
    (e₂ : b = b₁) (e₃ : a₀ = a₂) (e₄ : a₂ = a₃) (e₅ : a₃ = a) (e₆ : b = b₃) (e₇ : b₃ = b₁) :
    eqToHom e₀ ≫ (eqToHom e₁ ≫ X ≫ eqToHom e₂) =
      eqToHom e₃ ≫ (eqToHom e₄ ≫ (eqToHom e₅ ≫ X ≫ eqToHom e₆) ≫ eqToHom e₇) := by
  subst_vars; simp

lemma cj_v {a b c d z b₁ : C} {X : a ⟶ b} {Y : b ⟶ d} {Y' : a ⟶ c} {X' : c ⟶ d}
    (h : X ≫ Y = Y' ≫ X') (e₁ : c = c) (e₂ : d = z) (e₃ : a = a) (e₄ : b = b₁) (e₅ : b₁ = b)
    (e₆ : d = z) :
    Y' ≫ (eqToHom e₁ ≫ X' ≫ eqToHom e₂) = (eqToHom e₃ ≫ X ≫ eqToHom e₄) ≫
      (eqToHom e₅ ≫ Y ≫ eqToHom e₆) := by
  subst_vars; simpa using h.symm

lemma cj_id_l {a b a₁ m m' c a₂ : C} (X : a ⟶ b) (e₁ : a₁ = m) (e₂ : m = m') (e₃ : m' = a)
    (e₄ : b = c) (e₅ : a₁ = a₂) (e₆ : a₂ = a) (e₇ : b = c) :
    (eqToHom e₁ ≫ 𝟙 m ≫ eqToHom e₂) ≫ (eqToHom e₃ ≫ X ≫ eqToHom e₄) =
      eqToHom e₅ ≫ (eqToHom e₆ ≫ X ≫ eqToHom e₇) := by
  subst_vars; simp

lemma cj_fac {a m m' b a₁ b₁ c a₂ a₃ n₁ b₃ : C} {X : a ⟶ m} {Y : m ⟶ b} {X' : a ⟶ m'}
    {Y' : m' ⟶ b} (h : X ≫ Y = X' ≫ Y') (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = c) (e₄ : a₁ = a₂)
    (e₅ : a₂ = a₃) (e₆ : a₃ = a) (e₇ : m' = n₁) (e₈ : n₁ = m') (e₉ : b = b₃) (e₁₀ : b₃ = c) :
    (eqToHom e₁ ≫ (X ≫ Y) ≫ eqToHom e₂) ≫ eqToHom e₃ =
      eqToHom e₄ ≫ eqToHom e₅ ≫ ((eqToHom e₆ ≫ X' ≫ eqToHom e₇) ≫
        eqToHom e₈ ≫ Y' ≫ eqToHom e₉) ≫ eqToHom e₁₀ := by
  subst_vars; simpa using h

lemma cj_sq_r {a b c a₁ b₁ d c₁ : C} {X : a ⟶ b} {Y' : a ⟶ c} {X' : c ⟶ b}
    (h : X = Y' ≫ X') (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : b₁ = d) (e₄ : a₁ = a)
    (e₆ : c = c₁) (e₇ : c₁ = c) (e₈ : b = d) :
    (eqToHom e₁ ≫ X ≫ eqToHom e₂) ≫ eqToHom e₃ =
      (eqToHom e₄ ≫ Y' ≫ eqToHom e₆) ≫ (eqToHom e₇ ≫ X' ≫ eqToHom e₈) := by
  subst_vars; simpa using h

lemma eqToHom_three {a b c d : C} (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h : a = d) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = eqToHom h := by
  subst_vars; simp

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
