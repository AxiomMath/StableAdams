module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Hammocks by positions; concatenation of signed words


* `mkPre`: a prefunctor on the zigzag quiver `Vtx w` from its objects and its forward/backward
  columns position by position (`mkPre_map_fwd`, `mkPre_map_bwd`); `pre_ext`: prefunctors on
  `Vtx w` agree when objects and columns agree (up to the canonical `eqToHom`s).
* `ham_heq`: hammocks with different endpoint indices are heterogeneously equal when their
  prefunctors agree.
* `cat s t`: the concatenation of signed words, with the vertex and position embeddings
  `vl`, `vr`, `pl`, `pr` and the quiver embeddings `ιl`, `ιr`.
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C]

/-! ### Prefunctors on `Vtx w` by positions -/

section Pos

variable (w : SWord)

lemma gen_fwd {i j : Vtx w} (e : i ⟶ j) (h : w.s (show Gen w i j from e).p = true) :
    i = (show Gen w i j from e).p.castSucc ∧ j = (show Gen w i j from e).p.succ := by
  obtain ⟨p, hp⟩ := e
  rcases hp with ⟨_, h1, h2⟩ | ⟨hs, _, _⟩
  · exact ⟨h1, h2⟩
  · exact absurd (hs.symm.trans h) Bool.false_ne_true

lemma gen_bwd {i j : Vtx w} (e : i ⟶ j) (h : w.s (show Gen w i j from e).p = false) :
    i = (show Gen w i j from e).p.succ ∧ j = (show Gen w i j from e).p.castSucc := by
  obtain ⟨p, hp⟩ := e
  rcases hp with ⟨hs, _, _⟩ | ⟨_, h1, h2⟩
  · exact absurd (hs.symm.trans h) Bool.noConfusion
  · exact ⟨h1, h2⟩

variable {w}

/-- A prefunctor on `Vtx w` from objects and columns. -/
def mkPre (ob : Fin (w.n + 1) → C)
    (cf : ∀ p : Fin w.n, w.s p = true → (ob p.castSucc ⟶ ob p.succ))
    (cb : ∀ p : Fin w.n, w.s p = false → (ob p.succ ⟶ ob p.castSucc)) : Vtx w ⥤q C where
  obj := ob
  map {i j} e :=
    if h : w.s (show Gen w i j from e).p = true then
      eqToHom (congrArg ob (gen_fwd w e h).1) ≫ cf _ h ≫
        eqToHom (congrArg ob (gen_fwd w e h).2).symm
    else
      eqToHom (congrArg ob (gen_bwd w e (by simpa using h)).1) ≫ cb _ (by simpa using h) ≫
        eqToHom (congrArg ob (gen_bwd w e (by simpa using h)).2).symm

@[simp] lemma mkPre_obj (ob : Fin (w.n + 1) → C) cf cb (i : Vtx w) :
    (mkPre ob cf cb).obj i = ob i := rfl

lemma mkPre_map_fwd (ob : Fin (w.n + 1) → C) cf cb (p : Fin w.n) (h : w.s p = true) :
    (mkPre ob cf cb).map (fwdGen w p h) = cf p h := by
  simp [mkPre, fwdGen, h]

lemma mkPre_map_bwd (ob : Fin (w.n + 1) → C) cf cb (p : Fin w.n) (h : w.s p = false) :
    (mkPre ob cf cb).map (bwdGen w p h) = cb p h := by
  have : ¬ w.s p = true := by simp [h]
  simp [mkPre, bwdGen, this]

/-- **Extensionality** of prefunctors on `Vtx w` by objects and columns. -/
lemma pre_ext {G G' : Vtx w ⥤q C} (hob : ∀ i, G.obj i = G'.obj i)
    (hf : ∀ p (h : w.s p = true), G.map (fwdGen w p h) =
      eqToHom (hob _) ≫ G'.map (fwdGen w p h) ≫ eqToHom (hob _).symm)
    (hb : ∀ p (h : w.s p = false), G.map (bwdGen w p h) =
      eqToHom (hob _) ≫ G'.map (bwdGen w p h) ≫ eqToHom (hob _).symm) : G = G' := by
  obtain ⟨Gobj, Gmap⟩ := G
  obtain ⟨G'obj, G'map⟩ := G'
  obtain rfl : Gobj = G'obj := funext hob
  congr
  funext i j e
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · have := hf p h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at this
    exact this
  · have := hb p h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at this
    exact this

end Pos

/-! ### Heterogeneous equality of hammocks -/

variable {W : MorphismProperty C}

lemma ham_heq {w : SWord} {x y x' y' : C} {A : Ham W w x y} {B : Ham W w x' y'} (hx : x = x')
    (hy : y = y') (h : A.G = B.G) : HEq A B := by
  subst hx hy
  exact heq_of_eq (Ham.ext h)

/-! ### Concatenation -/

/-- The concatenation `st` of two signed words. -/
def cat (s t : SWord) : SWord := ⟨s.n + t.n, Fin.append s.s t.s⟩

variable (s t : SWord)

/-- Vertices of `s` in `st`. -/
def vl (i : Fin (s.n + 1)) : Fin ((cat s t).n + 1) := ⟨i.val, by simp [cat]; omega⟩

/-- Vertices of `t` in `st`. -/
def vr (j : Fin (t.n + 1)) : Fin ((cat s t).n + 1) := ⟨s.n + j.val, by simp [cat]; omega⟩

/-- Positions of `s` in `st`. -/
def pl (q : Fin s.n) : Fin (cat s t).n := Fin.castAdd t.n q

/-- Positions of `t` in `st`. -/
def pr (r : Fin t.n) : Fin (cat s t).n := Fin.natAdd s.n r

@[simp] lemma sign_pl (q : Fin s.n) : (cat s t).s (pl s t q) = s.s q := Fin.append_left _ _ q
@[simp] lemma sign_pr (r : Fin t.n) : (cat s t).s (pr s t r) = t.s r := Fin.append_right _ _ r

@[simp] lemma vl_val (i : Fin (s.n + 1)) : (vl s t i).val = i.val := rfl
@[simp] lemma vr_val (j : Fin (t.n + 1)) : (vr s t j).val = s.n + j.val := rfl
@[simp] lemma pl_val (q : Fin s.n) : (pl s t q).val = q.val := rfl
@[simp] lemma pr_val (r : Fin t.n) : (pr s t r).val = s.n + r.val := rfl

lemma vl_last_eq_vr_zero : vl s t (Fin.last s.n) = vr s t 0 := Fin.ext (by simp)

lemma vl_zero : vl s t 0 = 0 := Fin.ext rfl

lemma vr_last : vr s t (Fin.last t.n) = Fin.last (cat s t).n := Fin.ext (by simp [cat])

lemma vl_castSucc (q : Fin s.n) : vl s t q.castSucc = (pl s t q).castSucc := Fin.ext rfl
lemma vl_succ (q : Fin s.n) : vl s t q.succ = (pl s t q).succ := Fin.ext rfl
lemma vr_castSucc (r : Fin t.n) : vr s t r.castSucc = (pr s t r).castSucc := Fin.ext rfl
lemma vr_succ (r : Fin t.n) : vr s t r.succ = (pr s t r).succ := Fin.ext (by simp; omega)

/-- The quiver embedding of `s` into `st`. -/
def ιl : Vtx s ⥤q Vtx (cat s t) where
  obj := vl s t
  map {i j} e := ⟨pl s t (show Gen s i j from e).p, by
    obtain ⟨p, hp⟩ := e
    rcases hp with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
    · exact Or.inl ⟨by simpa using h, vl_castSucc s t p, vl_succ s t p⟩
    · exact Or.inr ⟨by simpa using h, vl_succ s t p, vl_castSucc s t p⟩⟩

/-- The quiver embedding of `t` into `st`. -/
def ιr : Vtx t ⥤q Vtx (cat s t) where
  obj := vr s t
  map {i j} e := ⟨pr s t (show Gen t i j from e).p, by
    obtain ⟨p, hp⟩ := e
    rcases hp with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
    · exact Or.inl ⟨by simpa using h, vr_castSucc s t p, vr_succ s t p⟩
    · exact Or.inr ⟨by simpa using h, vr_succ s t p, vr_castSucc s t p⟩⟩

/-- Every position of `st` is in `s` or in `t`. -/
lemma pos_cases (p : Fin (cat s t).n) : (∃ q, p = pl s t q) ∨ ∃ r, p = pr s t r := by
  by_cases hp : p.val < s.n
  · exact Or.inl ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨p.val - s.n, by have := p.2; simp [cat] at this; omega⟩,
      Fin.ext (by simp; omega)⟩

/-- Every vertex of `st` is in `s` or in `t`. -/
lemma vtx_cases (i : Fin ((cat s t).n + 1)) : (∃ a, i = vl s t a) ∨ ∃ b, i = vr s t b := by
  by_cases hi : i.val ≤ s.n
  · exact Or.inl ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - s.n, by have := i.2; simp [cat] at this; omega⟩,
      Fin.ext (by simp; omega)⟩

end StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
