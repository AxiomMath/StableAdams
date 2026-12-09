module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.ForwardCrossingPrism
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The backward crossing prism

The backward (pullback) crossing,
for an arbitrary relative category `(C, W)`. Let `D` be position data of shape `(- + - -) τ`,
i.e. `X ←p U →f V ←i A ←w B ⋯`, with a factorization `w i = j p'` (`j : B → T`,
`p' : T → V` in `W`) and a completed square `g p' = u f` (`u : U' → U` in `W`), natural in `𝒞`.

* `hmB`: replacing the vertices `1, 2, 3` and the columns `0, …, 3` of `D`;
* `O' = X ←p U →f V ←p' T ←j B ⋯` and `N' = X ←(u p) U' →g T ←1 T ←j B ⋯`;
* `prismB : mkF N' ⟶ mkF O'` with components `1, u, p', 1, 1, …`;
* the expansion `w i = j p'` of the backward composite (`expHom`);
* `bwd_zigzag`: the normalization maps of `mkF D` and of the new roof
  `X ←(u p) U' →g T ←j B ⋯` are joined by a finite zigzag of `Δ[1]`-cylinders.
-/

open CategoryTheory Quiver

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

section Head

variable (D : Dat W 𝒞 (cat (H4 false) τ) x y)

/-- Replacement data for the vertices `1, 2, 3` and the columns `0, …, 3` of `(- + - -) τ`. -/
structure HeadB where
  o₁ : 𝒞 → C
  o₂ : 𝒞 → C
  o₃ : 𝒞 → C
  c₀ : ∀ A, o₁ A ⟶ D.ob A (tv false 0)
  c₁ : ∀ A, o₁ A ⟶ o₂ A
  c₂ : ∀ A, o₃ A ⟶ o₂ A
  c₃ : ∀ A, D.ob A (tv false 4) ⟶ o₃ A
  h₀ : ∀ A, W (c₀ A)
  h₂ : ∀ A, W (c₂ A)
  h₃ : ∀ A, W (c₃ A)
  w₁ : ∀ {A A' : 𝒞} (_ : A ⟶ A'), o₁ A ⟶ o₁ A'
  w₂ : ∀ {A A' : 𝒞} (_ : A ⟶ A'), o₂ A ⟶ o₂ A'
  w₃ : ∀ {A A' : 𝒞} (_ : A ⟶ A'), o₃ A ⟶ o₃ A'
  hw₁ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (w₁ φ)
  hw₂ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (w₂ φ)
  hw₃ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (w₃ φ)
  n₀ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), c₀ A ≫ D.v φ _ = w₁ φ ≫ c₀ A'
  n₁ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), c₁ A ≫ w₂ φ = w₁ φ ≫ c₁ A'
  n₂ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), c₂ A ≫ w₂ φ = w₃ φ ≫ c₂ A'
  n₃ : ∀ {A A' : 𝒞} (φ : A ⟶ A'), c₃ A ≫ w₃ φ = D.v φ _ ≫ c₃ A'
  i₁ : ∀ A, w₁ (𝟙 A) = 𝟙 _
  i₂ : ∀ A, w₂ (𝟙 A) = 𝟙 _
  i₃ : ∀ A, w₃ (𝟙 A) = 𝟙 _
  m₁ : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), w₁ (φ ≫ ψ) = w₁ φ ≫ w₁ ψ
  m₂ : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), w₂ (φ ≫ ψ) = w₂ φ ≫ w₂ ψ
  m₃ : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), w₃ (φ ≫ ψ) = w₃ φ ≫ w₃ ψ

variable {D}

/-- The objects after the replacement. -/
def HeadB.ob (R : HeadB D) (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) : C :=
  if k.val = 1 then R.o₁ A else if k.val = 2 then R.o₂ A else if k.val = 3 then R.o₃ A
  else D.ob A k

variable (R : HeadB D)

lemma HeadB.ob1 {A : 𝒞} {k : Fin ((cat (H4 false) τ).n + 1)} (h : k.val = 1) :
    R.ob A k = R.o₁ A := by rw [HeadB.ob, ite_eq_left h]
lemma HeadB.ob2 {A : 𝒞} {k : Fin ((cat (H4 false) τ).n + 1)} (h : k.val = 2) :
    R.ob A k = R.o₂ A := by rw [HeadB.ob, ite_eq_right (by omega), ite_eq_left h]
lemma HeadB.ob3 {A : 𝒞} {k : Fin ((cat (H4 false) τ).n + 1)} (h : k.val = 3) :
    R.ob A k = R.o₃ A := by rw [HeadB.ob, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
lemma HeadB.obn {A : 𝒞} {k : Fin ((cat (H4 false) τ).n + 1)} (h1 : k.val ≠ 1) (h2 : k.val ≠ 2)
    (h3 : k.val ≠ 3) : R.ob A k = D.ob A k := by
  rw [HeadB.ob, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

lemma hb_sgnf (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = true) :
    p.val = 1 ∨ 4 ≤ p.val := by
  by_cases h4 : p.val < 4
  · rw [h4_s false p h4] at h; split_ifs at h <;> simp at h <;> omega
  · omega

lemma hb_sgnb (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false) :
    p.val = 0 ∨ p.val = 2 ∨ p.val = 3 ∨ 4 ≤ p.val := by
  by_cases h4 : p.val < 4
  · rw [h4_s false p h4] at h; split_ifs at h <;> simp at h <;> omega
  · omega

/-- **The replaced data.** -/
def hmB : Dat W 𝒞 (cat (H4 false) τ) x y where
  ob := R.ob
  cf A p h := if hp : p.val = 1 then
      eqToHom (R.ob1 (k := p.castSucc) (by simp [hp])) ≫ R.c₁ A ≫
        eqToHom (R.ob2 (k := p.succ) (by simp [hp])).symm
    else eqToHom (R.obn (k := p.castSucc) (by simpa using hp)
        (by have := hb_sgnf p h; simp; omega) (by have := hb_sgnf p h; simp; omega)) ≫
      D.cf A p h ≫ eqToHom (R.obn (k := p.succ) (by have := hb_sgnf p h; simp; omega)
        (by have := hb_sgnf p h; simp; omega) (by have := hb_sgnf p h; simp; omega)).symm
  cb A p h := if h0 : p.val = 0 then
      eqToHom (R.ob1 (k := p.succ) (by simp [h0])) ≫ R.c₀ A ≫
        eqToHom ((congrArg (D.ob A) (Fin.ext (by simp [h0]))).trans
          (R.obn (k := p.castSucc) (by simp [h0]) (by simp [h0]) (by simp [h0])).symm)
    else if h2 : p.val = 2 then
      eqToHom (R.ob3 (k := p.succ) (by simp [h2])) ≫ R.c₂ A ≫
        eqToHom (R.ob2 (k := p.castSucc) (by simp [h2])).symm
    else if h3 : p.val = 3 then
      eqToHom ((R.obn (k := p.succ) (by simp [h3]) (by simp [h3]) (by simp [h3])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [h3])))) ≫ R.c₃ A ≫
        eqToHom (R.ob3 (k := p.castSucc) (by simp [h3])).symm
    else eqToHom (R.obn (k := p.succ) (by have := hb_sgnb p h; simp; omega)
        (by have := hb_sgnb p h; simp; omega) (by have := hb_sgnb p h; simp; omega)) ≫
      D.cb A p h ≫ eqToHom (R.obn (k := p.castSucc) (by have := hb_sgnb p h; simp; omega)
        (by have := hb_sgnb p h; simp; omega) (by have := hb_sgnb p h; simp; omega)).symm
  hb A p h := by
    split_ifs
    · exact W_conj W (R.h₀ A) _ _
    · exact W_conj W (R.h₂ A) _ _
    · exact W_conj W (R.h₃ A) _ _
    · exact W_conj W (D.hb _ _ _) _ _
  src A := (R.obn (by simp) (by simp) (by simp)).trans (D.src A)
  tgt A := (R.obn (by simp [cat, H4]; omega) (by simp [cat, H4]; omega)
      (by simp [cat, H4]; omega)).trans
    (D.tgt A)
  v φ k := if h1 : k.val = 1 then eqToHom (R.ob1 h1) ≫ R.w₁ φ ≫ eqToHom (R.ob1 h1).symm
    else if h2 : k.val = 2 then eqToHom (R.ob2 h2) ≫ R.w₂ φ ≫ eqToHom (R.ob2 h2).symm
    else if h3 : k.val = 3 then eqToHom (R.ob3 h3) ≫ R.w₃ φ ≫ eqToHom (R.ob3 h3).symm
    else eqToHom (R.obn h1 h2 h3) ≫ D.v φ k ≫ eqToHom (R.obn h1 h2 h3).symm
  hv φ k := by
    split_ifs
    · exact W_conj W (R.hw₁ φ) _ _
    · exact W_conj W (R.hw₂ φ) _ _
    · exact W_conj W (R.hw₃ φ) _ _
    · exact W_conj W (D.hv φ _) _ _
  natf φ p h := by
    rcases hb_sgnf p h with h1 | h4
    · obtain rfl : p = ⟨1, show 1 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h1
      simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
      exact cj_sq (R.n₁ φ) _ _ _ _ _ _ _ _
    · simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc]
      exact cj_sq (D.natf φ p h) _ _ _ _ _ _ _ _
  natb φ p h := by
    rcases hb_sgnb p h with h0 | h2 | h3 | h4
    · obtain rfl : p = ⟨0, show 0 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h0
      simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
      exact cj_sq (R.n₀ φ) _ _ _ _ _ _ _ _
    · obtain rfl : p = ⟨2, show 2 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h2
      simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
      exact cj_sq (R.n₂ φ) _ _ _ _ _ _ _ _
    · obtain rfl : p = ⟨3, show 3 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h3
      simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
      exact cj_sq (R.n₃ φ) _ _ _ _ _ _ _ _
    · simp (disch := omega) only [dite_eq_left, dite_eq_right, Fin.val_succ, Fin.val_castSucc]
      exact cj_sq (D.natb φ p h) _ _ _ _ _ _ _ _
  vsrc φ := by
    rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_right (by simp)]
    erw [D.vsrc]
    exact eqToHom_three _ _ _ _
  vtgt φ := by
    rw [dite_eq_right (by simp [cat, H4]; omega), dite_eq_right (by simp [cat, H4]; omega),
      dite_eq_right (by simp [cat, H4]; omega)]
    erw [D.vtgt]
    exact eqToHom_three _ _ _ _
  vid A k := by
    split_ifs
    · rw [R.i₁]; simp
    · rw [R.i₂]; simp
    · rw [R.i₃]; simp
    · erw [D.vid]; simp
  vcomp φ ψ k := by
    split_ifs
    · rw [R.m₁]; simp
    · rw [R.m₂]; simp
    · rw [R.m₃]; simp
    · erw [D.vcomp]; simp


lemma hmB_cf1 (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = true)
    (hp : p.val = 1) : (hmB R).cf A p h =
      eqToHom (R.ob1 (k := p.castSucc) (by simp [hp])) ≫ R.c₁ A ≫
        eqToHom (R.ob2 (k := p.succ) (by simp [hp])).symm := dite_eq_left hp

lemma hmB_cfn (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = true)
    (hp : p.val ≠ 1) : (hmB R).cf A p h =
      eqToHom (R.obn (k := p.castSucc) (by simpa using hp)
        (by have := hb_sgnf p h; simp; omega) (by have := hb_sgnf p h; simp; omega)) ≫
      D.cf A p h ≫ eqToHom (R.obn (k := p.succ) (by have := hb_sgnf p h; simp; omega)
        (by have := hb_sgnf p h; simp; omega) (by have := hb_sgnf p h; simp; omega)).symm :=
  dite_eq_right hp

lemma hmB_cb0 (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false)
    (h0 : p.val = 0) : (hmB R).cb A p h =
      eqToHom (R.ob1 (k := p.succ) (by simp [h0])) ≫ R.c₀ A ≫
        eqToHom ((congrArg (D.ob A) (Fin.ext (by simp [h0]))).trans
          (R.obn (k := p.castSucc) (by simp [h0]) (by simp [h0]) (by simp [h0])).symm) :=
  dite_eq_left h0

lemma hmB_cb2 (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false)
    (h2 : p.val = 2) : (hmB R).cb A p h =
      eqToHom (R.ob3 (k := p.succ) (by simp [h2])) ≫ R.c₂ A ≫
        eqToHom (R.ob2 (k := p.castSucc) (by simp [h2])).symm :=
  (dite_eq_right (show ¬ p.val = 0 by omega)).trans (dite_eq_left h2)

lemma hmB_cb3 (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false)
    (h3 : p.val = 3) : (hmB R).cb A p h =
      eqToHom ((R.obn (k := p.succ) (by simp [h3]) (by simp [h3]) (by simp [h3])).trans
        (congrArg (D.ob A) (Fin.ext (by simp [h3])))) ≫ R.c₃ A ≫
        eqToHom (R.ob3 (k := p.castSucc) (by simp [h3])).symm :=
  (dite_eq_right (show ¬ p.val = 0 by omega)).trans ((dite_eq_right (show ¬ p.val = 2 by omega)).trans
    (dite_eq_left h3))

lemma hmB_cbn (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false)
    (h0 : p.val ≠ 0) (h2 : p.val ≠ 2) (h3 : p.val ≠ 3) : (hmB R).cb A p h =
      eqToHom (R.obn (k := p.succ) (by have := hb_sgnb p h; simp; omega)
        (by have := hb_sgnb p h; simp; omega) (by have := hb_sgnb p h; simp; omega)) ≫
      D.cb A p h ≫ eqToHom (R.obn (k := p.castSucc) (by have := hb_sgnb p h; simp; omega)
        (by have := hb_sgnb p h; simp; omega) (by have := hb_sgnb p h; simp; omega)).symm :=
  (dite_eq_right h0).trans ((dite_eq_right h2).trans (dite_eq_right h3))

lemma hmB_v1 {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat (H4 false) τ).n + 1)) (h1 : k.val = 1) :
    (hmB R).v φ k = eqToHom (R.ob1 h1) ≫ R.w₁ φ ≫ eqToHom (R.ob1 h1).symm := dite_eq_left h1

lemma hmB_v2 {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat (H4 false) τ).n + 1)) (h2 : k.val = 2) :
    (hmB R).v φ k = eqToHom (R.ob2 h2) ≫ R.w₂ φ ≫ eqToHom (R.ob2 h2).symm :=
  (dite_eq_right (show ¬ k.val = 1 by omega)).trans (dite_eq_left h2)

lemma hmB_v3 {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat (H4 false) τ).n + 1)) (h3 : k.val = 3) :
    (hmB R).v φ k = eqToHom (R.ob3 h3) ≫ R.w₃ φ ≫ eqToHom (R.ob3 h3).symm :=
  (dite_eq_right (show ¬ k.val = 1 by omega)).trans ((dite_eq_right (show ¬ k.val = 2 by omega)).trans
    (dite_eq_left h3))

lemma hmB_vn {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat (H4 false) τ).n + 1)) (h1 : k.val ≠ 1)
    (h2 : k.val ≠ 2) (h3 : k.val ≠ 3) :
    (hmB R).v φ k = eqToHom (R.obn h1 h2 h3) ≫ D.v φ k ≫ eqToHom (R.obn h1 h2 h3).symm :=
  (dite_eq_right h1).trans ((dite_eq_right h2).trans (dite_eq_right h3))

end Head

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

section Bwd

variable (D : Dat W 𝒞 (cat (H4 false) τ) x y)

/-- **Backward crossing data**: the factorization `w i = j p'` and the completed square
`g p' = u f`, functorially. -/
structure BwdData where
  T : 𝒞 → C
  U' : 𝒞 → C
  p' : ∀ A, T A ⟶ D.ob A (tv false 2)
  j : ∀ A, D.ob A (tv false 4) ⟶ T A
  u : ∀ A, U' A ⟶ D.ob A (tv false 1)
  g : ∀ A, U' A ⟶ T A
  hp' : ∀ A, W (p' A)
  hj : ∀ A, W (j A)
  hu : ∀ A, W (u A)
  fac : ∀ A, D.cb A (tp false 3) (t_s3 false) ≫ D.cb A (tp false 2) (t_s2 false) = j A ≫ p' A
  sqg : ∀ A, g A ≫ p' A = u A ≫ D.cf A (tp false 1) (t_s1 false)
  vT : ∀ {A A' : 𝒞} (_ : A ⟶ A'), T A ⟶ T A'
  vU : ∀ {A A' : 𝒞} (_ : A ⟶ A'), U' A ⟶ U' A'
  hvT : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (vT φ)
  hvU : ∀ {A A' : 𝒞} (φ : A ⟶ A'), W (vU φ)
  np' : ∀ {A A' : 𝒞} (φ : A ⟶ A'), p' A ≫ D.v φ _ = vT φ ≫ p' A'
  nj : ∀ {A A' : 𝒞} (φ : A ⟶ A'), j A ≫ vT φ = D.v φ _ ≫ j A'
  nu : ∀ {A A' : 𝒞} (φ : A ⟶ A'), u A ≫ D.v φ _ = vU φ ≫ u A'
  ng : ∀ {A A' : 𝒞} (φ : A ⟶ A'), g A ≫ vT φ = vU φ ≫ g A'
  iT : ∀ A, vT (𝟙 A) = 𝟙 _
  iU : ∀ A, vU (𝟙 A) = 𝟙 _
  mT : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), vT (φ ≫ ψ) = vT φ ≫ vT ψ
  mU : ∀ {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A''), vU (φ ≫ ψ) = vU φ ≫ vU ψ

variable {D} (BD : BwdData D)

/-- The replacement for `O' = X ← U → V ←p' T ←j B ⋯`. -/
def oR : HeadB D where
  o₁ A := D.ob A (tv false 1)
  o₂ A := D.ob A (tv false 2)
  o₃ := BD.T
  c₀ A := D.cb A (tp false 0) (t_s0 false)
  c₁ A := D.cf A (tp false 1) (t_s1 false)
  c₂ := BD.p'
  c₃ := BD.j
  h₀ A := D.hb _ _ _
  h₂ := BD.hp'
  h₃ := BD.hj
  w₁ φ := D.v φ _
  w₂ φ := D.v φ _
  w₃ φ := BD.vT φ
  hw₁ φ := D.hv φ _
  hw₂ φ := D.hv φ _
  hw₃ φ := BD.hvT φ
  n₀ φ := D.natb φ _ _
  n₁ φ := D.natf φ _ _
  n₂ φ := BD.np' φ
  n₃ φ := BD.nj φ
  i₁ A := D.vid A _
  i₂ A := D.vid A _
  i₃ A := BD.iT A
  m₁ φ ψ := D.vcomp φ ψ _
  m₂ φ ψ := D.vcomp φ ψ _
  m₃ φ ψ := BD.mT φ ψ

/-- The replacement for `N' = X ←(u p) U' →g T ←1 T ←j B ⋯`. -/
def nR : HeadB D where
  o₁ := BD.U'
  o₂ := BD.T
  o₃ := BD.T
  c₀ A := BD.u A ≫ D.cb A (tp false 0) (t_s0 false)
  c₁ := BD.g
  c₂ A := 𝟙 _
  c₃ := BD.j
  h₀ A := W.comp_mem _ _ (BD.hu A) (D.hb _ _ _)
  h₂ A := W.id_mem _
  h₃ := BD.hj
  w₁ φ := BD.vU φ
  w₂ φ := BD.vT φ
  w₃ φ := BD.vT φ
  hw₁ φ := BD.hvU φ
  hw₂ φ := BD.hvT φ
  hw₃ φ := BD.hvT φ
  n₀ φ := by
    rw [Category.assoc, show D.cb _ (tp false 0) (t_s0 false) ≫ D.v φ (tv false 0) =
      D.v φ (tv false 1) ≫ D.cb _ (tp false 0) (t_s0 false) from D.natb φ _ _,
      ← Category.assoc, BD.nu φ, Category.assoc]
  n₁ φ := BD.ng φ
  n₂ φ := by simp
  n₃ φ := BD.nj φ
  i₁ A := BD.iU A
  i₂ A := BD.iT A
  i₃ A := BD.iT A
  m₁ φ ψ := BD.mU φ ψ
  m₂ φ ψ := BD.mT φ ψ
  m₃ φ ψ := BD.mT φ ψ

/-- `O'`. -/
abbrev o'Dat : Dat W 𝒞 (cat (H4 false) τ) x y := hmB (oR BD)

/-- `N'`. -/
abbrev n'Dat : Dat W 𝒞 (cat (H4 false) τ) x y := hmB (nR BD)

end Bwd

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

section PrismB

variable {D : Dat W 𝒞 (cat (H4 false) τ) x y} (BD : BwdData D)

lemma eB (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) (h1 : k.val ≠ 1) (h2 : k.val ≠ 2) :
    (nR BD).ob A k = (oR BD).ob A k := by
  by_cases h3 : k.val = 3
  · rw [(nR BD).ob3 h3, (oR BD).ob3 h3]; rfl
  · rw [(nR BD).obn h1 h2 h3, (oR BD).obn h1 h2 h3]

/-- The components `1, u, p', 1, 1, …` of the backward prism. -/
def ηB (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) : (n'Dat BD).ob A k ⟶ (o'Dat BD).ob A k :=
  if h1 : k.val = 1 then eqToHom ((nR BD).ob1 h1) ≫ BD.u A ≫ eqToHom ((oR BD).ob1 h1).symm
  else if h2 : k.val = 2 then eqToHom ((nR BD).ob2 h2) ≫ BD.p' A ≫ eqToHom ((oR BD).ob2 h2).symm
  else eqToHom (eB BD A k h1 h2)

lemma ηB_1 (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) (h1 : k.val = 1) :
    ηB BD A k = eqToHom ((nR BD).ob1 h1) ≫ BD.u A ≫ eqToHom ((oR BD).ob1 h1).symm := dite_eq_left h1

lemma ηB_2 (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) (h2 : k.val = 2) :
    ηB BD A k = eqToHom ((nR BD).ob2 h2) ≫ BD.p' A ≫ eqToHom ((oR BD).ob2 h2).symm :=
  (dite_eq_right (show ¬ k.val = 1 by omega)).trans (dite_eq_left h2)

lemma ηB_n (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) (h1 : k.val ≠ 1) (h2 : k.val ≠ 2) :
    ηB BD A k = eqToHom (eB BD A k h1 h2) := (dite_eq_right h1).trans (dite_eq_right h2)

lemma prismB_sqf (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = true) :
    (n'Dat BD).cf A p h ≫ ηB BD A p.succ = ηB BD A p.castSucc ≫ (o'Dat BD).cf A p h := by
  rcases hb_sgnf p h with h1 | h4
  · obtain rfl : p = ⟨1, show 1 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h1
    rw [hmB_cf1 _ _ _ _ rfl, hmB_cf1 _ _ _ _ rfl, ηB_2 _ _ _ (by simp), ηB_1 _ _ _ (by simp)]
    exact cj_sq (BD.sqg A) _ _ _ _ _ _ _ _
  · rw [hmB_cfn _ _ _ _ (by omega), hmB_cfn _ _ _ _ (by omega), ηB_n _ _ _ (by simp; omega)
      (by simp; omega), ηB_n _ _ _ (by simp; omega) (by simp; omega)]
    exact cj_sq_ee _ _ _ _ _ _ _

lemma prismB_sqb (A : 𝒞) (p : Fin (cat (H4 false) τ).n) (h : (cat (H4 false) τ).s p = false) :
    (n'Dat BD).cb A p h ≫ ηB BD A p.castSucc = ηB BD A p.succ ≫ (o'Dat BD).cb A p h := by
  rcases hb_sgnb p h with h0 | h2 | h3 | h4
  · obtain rfl : p = ⟨0, show 0 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h0
    rw [hmB_cb0 _ _ _ _ rfl, hmB_cb0 _ _ _ _ rfl, ηB_n _ _ _ (by simp) (by simp),
      ηB_1 _ _ _ (by simp)]
    exact cj_sq_r (show (nR BD).c₀ A = BD.u A ≫ (oR BD).c₀ A from rfl) _ _ _ _ _ _ _
  · obtain rfl : p = ⟨2, show 2 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h2
    rw [hmB_cb2 _ _ _ _ rfl, hmB_cb2 _ _ _ _ rfl, ηB_2 _ _ _ (by simp),
      ηB_n _ _ _ (by simp) (by simp)]
    exact cj_id_l (C := C) _ _ _ _ _ _ _ _
  · obtain rfl : p = ⟨3, show 3 < (cat (H4 false) τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 τ.n)⟩ := Fin.ext h3
    rw [hmB_cb3 _ _ _ _ rfl, hmB_cb3 _ _ _ _ rfl, ηB_n _ _ _ (by simp) (by simp),
      ηB_n _ _ _ (by simp) (by simp)]
    exact cj_sq_ee _ _ _ _ _ _ _
  · rw [hmB_cbn _ _ _ _ (by omega) (by omega) (by omega),
      hmB_cbn _ _ _ _ (by omega) (by omega) (by omega),
      ηB_n _ _ _ (by simp; omega) (by simp; omega), ηB_n _ _ _ (by simp; omega) (by simp; omega)]
    exact cj_sq_ee _ _ _ _ _ _ _

lemma prismB_nat {A A' : 𝒞} (φ : A ⟶ A') (k : Fin ((cat (H4 false) τ).n + 1)) :
    (n'Dat BD).v φ k ≫ ηB BD A' k = ηB BD A k ≫ (o'Dat BD).v φ k := by
  by_cases h1 : k.val = 1
  · rw [hmB_v1 _ _ _ h1, hmB_v1 _ _ _ h1, ηB_1 _ _ _ h1, ηB_1 _ _ _ h1]
    exact cj_sq (BD.nu φ).symm _ _ _ _ _ _ _ _
  by_cases h2 : k.val = 2
  · rw [hmB_v2 _ _ _ h2, hmB_v2 _ _ _ h2, ηB_2 _ _ _ h2, ηB_2 _ _ _ h2]
    exact cj_sq (BD.np' φ).symm _ _ _ _ _ _ _ _
  by_cases h3 : k.val = 3
  · rw [hmB_v3 _ _ _ h3, hmB_v3 _ _ _ h3, ηB_n _ _ _ h1 h2, ηB_n _ _ _ h1 h2]
    exact cj_sq_ee _ _ _ _ _ _ _
  · rw [hmB_vn _ _ _ h1 h2 h3, hmB_vn _ _ _ h1 h2 h3, ηB_n _ _ _ h1 h2, ηB_n _ _ _ h1 h2]
    exact cj_sq_ee _ _ _ _ _ _ _

lemma ηB_mem (A : 𝒞) (k : Fin ((cat (H4 false) τ).n + 1)) : W (ηB BD A k) := by
  by_cases h1 : k.val = 1
  · rw [ηB_1 _ _ _ h1]; exact W.comp_mem _ _ (W_eqToHom W _) (W.comp_mem _ _ (BD.hu A) (W_eqToHom W _))
  by_cases h2 : k.val = 2
  · rw [ηB_2 _ _ _ h2]; exact W.comp_mem _ _ (W_eqToHom W _) (W.comp_mem _ _ (BD.hp' A) (W_eqToHom W _))
  · rw [ηB_n _ _ _ h1 h2]; exact W_eqToHom W _

/-- **The backward prism** `N' ⟶ O'`. -/
def prismB : mkF (n'Dat BD) ⟶ mkF (o'Dat BD) :=
  mkNat _ _ (ηB BD) (ηB_mem BD) (prismB_sqf BD) (prismB_sqb BD)
    (fun A => ηB_n _ _ _ (by simp) (by simp))
    (fun A => ηB_n _ _ _ (by simp [cat, H4]; omega) (by simp [cat, H4]; omega))
    (fun φ k => prismB_nat BD φ k)

end PrismB

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {τ : SWord} {x y : C}

/-- Compose the two backward letters: `(- + - -) τ → (- + -) τ`. -/
def M23 : Mrg (cat (H4 false) τ) (cat mpm τ) where
  m := 2
  hn := by show 4 + τ.n = 3 + τ.n + 1; omega
  hm := by show 3 < 4 + τ.n; omega
  same := by rw [h4_s _ _ (show 2 < 4 by omega), h4_s _ _ (show 2 + 1 < 4 by omega)]; rfl
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 4 + τ.n at hk
    by_cases hj : k < 4
    · rw [mpm_s _ (by simp only; split_ifs <;> omega), h4_s _ _ hj]
      interval_cases k <;> rfl
    · rw [tail_s mpm _ (by simp only; split_ifs <;> first | omega | (show 3 ≤ k - 1; omega)),
        tail_s (H4 false) _ (by show 4 ≤ k; omega)]
      congr 2; simp only [ite_eq_right (show ¬ k ≤ 2 by omega)]; show k - 1 - 3 = k - 4; omega

section Exp

variable {D : Dat W 𝒞 (cat (H4 false) τ) x y} (BD : BwdData D)

lemma eE (A : 𝒞) (k : Fin ((cat mpm τ).n + 1)) :
    (mrgDat M23 D).ob A k = (mrgDat M23 (o'Dat BD)).ob A k := by
  change D.ob A _ = (oR BD).ob A _
  by_cases h1 : ((M23 (τ := τ)).d k).val = 1
  · rw [(oR BD).ob1 h1]; exact congrArg (D.ob A) (Fin.ext h1)
  by_cases h2 : ((M23 (τ := τ)).d k).val = 2
  · rw [(oR BD).ob2 h2]; exact congrArg (D.ob A) (Fin.ext h2)
  · rw [(oR BD).obn h1 h2 (by rw [Mrg.dv]; split_ifs <;> simp [M23] at * <;> omega)]

/-- **The expansion** of the backward composite `w i = j p'`. -/
def expHom : mkF (mrgDat M23 D) ⟶ mkF (mrgDat M23 (o'Dat BD)) :=
  datHom _ _ (eE BD)
    (fun A p h => by
      have hp : p.val = 1 ∨ 3 ≤ p.val := by
        by_cases h3 : p.val < 3
        · rw [mpm_s p h3] at h; simp at h; omega
        · omega
      rcases hp with h1 | h3
      · obtain rfl : p = ⟨1, show 1 < (cat mpm τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 3 τ.n)⟩ := Fin.ext h1
        rw [mrgDat_cf_ne _ _ _ _ _ (by simp [M23]), mrgDat_cf_ne _ _ _ _ _ (by simp [M23]),
          hmB_cf1 _ _ _ _ (by simp [Mrg.posv, M23])]
        exact cj_sq_ee2 _ _ _ _ _ _ _ _ _
      · rw [mrgDat_cf_ne _ _ _ _ _ (by simp [M23]; omega),
          mrgDat_cf_ne _ _ _ _ _ (by simp [M23]; omega),
          hmB_cfn _ _ _ _ (by
            show (if p.val < 2 then p.val else p.val + 1) ≠ 1; split_ifs <;> omega)]
        exact cj_sq_ee2 _ _ _ _ _ _ _ _ _)
    (fun A p h => by
      have hp : p.val = 0 ∨ p.val = 2 ∨ 3 ≤ p.val := by
        by_cases h3 : p.val < 3
        · rw [mpm_s p h3] at h; simp at h; omega
        · omega
      rcases hp with h0 | h2 | h3
      · obtain rfl : p = ⟨0, show 0 < (cat mpm τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 3 τ.n)⟩ := Fin.ext h0
        rw [mrgDat_cb_ne _ _ _ _ _ (by simp [M23]), mrgDat_cb_ne _ _ _ _ _ (by simp [M23]),
          hmB_cb0 _ _ _ _ (by simp [Mrg.posv, M23])]
        exact cj_sq_ee2 _ _ _ _ _ _ _ _ _
      · obtain rfl : p = ⟨2, show 2 < (cat mpm τ).n from Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 3 τ.n)⟩ := Fin.ext h2
        rw [mrgDat_cb_m _ _ _ _ _ (by simp [M23]), mrgDat_cb_m _ _ _ _ _ (by simp [M23]),
          hmB_cb3 _ _ _ _ (by simp [M23]), hmB_cb2 _ _ _ _ (by simp [M23])]
        exact cj_fac (BD.fac A) _ _ _ _ _ _ _ _ _ _
      · rw [mrgDat_cb_ne _ _ _ _ _ (by simp [M23]; omega),
          mrgDat_cb_ne _ _ _ _ _ (by simp [M23]; omega),
          hmB_cbn _ _ _ _
            (by show (if p.val < 2 then p.val else p.val + 1) ≠ 0; split_ifs <;> omega)
            (by show (if p.val < 2 then p.val else p.val + 1) ≠ 2; split_ifs <;> omega)
            (by show (if p.val < 2 then p.val else p.val + 1) ≠ 3; split_ifs <;> omega)]
        exact cj_sq_ee2 _ _ _ _ _ _ _ _ _)
    (fun {A A'} φ k => by
      rw [mrgDat_v, mrgDat_v]
      by_cases h1 : ((M23 (τ := τ)).d k).val = 1
      · rw [hmB_v1 _ _ _ h1]
        refine D.tail_v φ ?_ _ _ _ _
        exact Fin.ext h1
      by_cases h2 : ((M23 (τ := τ)).d k).val = 2
      · rw [hmB_v2 _ _ _ h2]
        refine D.tail_v φ ?_ _ _ _ _
        exact Fin.ext h2
      · rw [hmB_vn _ _ _ h1 h2 (by rw [Mrg.dv]; split_ifs <;> simp [M23] at * <;> omega)]
        exact D.tail_v φ rfl _ _ _ _)

end Exp

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (mpm ZigzagHomotopic Cyl)

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {τ : SWord} {x y : C}

/-- The new roof `X ←(u p) U' →g T ←j B ⋯` of the backward crossing. -/
abbrev f'Dat {𝒞 : Type u'} [Category.{v'} 𝒞] {D : Dat W 𝒞 (cat (H4 false) τ) x y}
    (BD : BwdData D) : Dat W 𝒞 (cat mpm τ) x y :=
  mrgDat M23 (n'Dat BD)

/-- **The backward crossing zigzag**: the normalization maps of `X ← U → V ← A ← B ⋯` and of
the new roof `X ←(u p) U' →g T ←j B ⋯` are joined by a finite zigzag of `Δ[1]`-cylinders
(composition of the backward columns, the expansion `w i = j p'`, the prism `N' ⟶ O'`, and the
removal of the identity column). -/
theorem bwd_zigzag {𝒞 : Type (max u v)} [Category.{v} 𝒞] (D : Dat W 𝒞 (cat (H4 false) τ) x y)
    (BD : BwdData D) :
    ZigzagHomotopic (nerveMap (mkF D) ≫ normMap W (cat (H4 false) τ) x y)
      (nerveMap (mkF (f'Dat BD)) ≫ normMap W (cat mpm τ) x y) := by
  have e1 := normMap_wordMap (W := W) (M23 (τ := τ)).map (mkF D)
  have c1 := cyl_normMap (mrgHom M23 D)
  have c2 := cyl_normMap (expHom BD)
  have c3 := cyl_normMap (mrgHom M23 (o'Dat BD))
  have e3 := normMap_wordMap (W := W) (M23 (τ := τ)).map (mkF (o'Dat BD))
  have c4 := cyl_normMap (prismB BD)
  have e5 := normMap_wordMap (W := W) (M23 (τ := τ)).map (mkF (n'Dat BD))
  have c5 := cyl_normMap (mrgHom M23 (n'Dat BD))
  rw [← e1]
  refine (Relation.EqvGen.rel _ _ c1).trans _ _ _ ((Relation.EqvGen.rel _ _ c2).trans _ _ _ ?_)
  refine (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ c3)).trans _ _ _ ?_
  rw [e3]
  refine (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ c4)).trans _ _ _ ?_
  rw [← e5]
  exact Relation.EqvGen.rel _ _ c5

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
