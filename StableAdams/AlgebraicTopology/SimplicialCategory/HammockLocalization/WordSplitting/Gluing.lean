module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.Concatenation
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
# Gluing hammock prefunctors of a concatenated word at the middle object

For prefunctors `Bq : Vtx s ⥤q C` and `Aq : Vtx t ⥤q C` that agree at the middle object,
`glueG` is the prefunctor on `Vtx (cat s t)` whose restrictions to the two factors are `Bq` and
`Aq` (`glue_l`, `glue_r`); every prefunctor on `Vtx (cat s t)` is glued from its two restrictions
(`res_glue`).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C]

/-- Collapsing conjugations by `eqToHom`s. -/
lemma conj_eq {X X' X'' Y Y' Y'' : C} (f : X ⟶ Y) (a : X'' = X') (b : X' = X) (c : Y = Y')
    (d : Y' = Y'') (e : X'' = X) (g : Y = Y'') :
    eqToHom a ≫ (eqToHom b ≫ f ≫ eqToHom c) ≫ eqToHom d = eqToHom e ≫ f ≫ eqToHom g := by
  subst a b c d; simp

@[simp] lemma val_toV {w : SWord} (i : Fin (w.n + 1)) :
    ((toV i : Vtx w) : Fin (w.n + 1)).val = i.val := rfl

/-! ### Gluing prefunctors -/

section Glue

variable {s t : SWord} (Bq : Vtx s ⥤q C) (Aq : Vtx t ⥤q C)

lemma lt_cat (i : Fin ((cat s t).n + 1)) : i.val < s.n + t.n + 1 := i.2

/-- The objects of the glued prefunctor. -/
def gob (i : Fin ((cat s t).n + 1)) : C :=
  if h : i.val ≤ s.n then Bq.obj (toV ⟨i.val, by omega⟩)
  else Aq.obj (toV ⟨i.val - s.n, by have := lt_cat i; omega⟩)

lemma gob_l (a : Fin (s.n + 1)) : gob Bq Aq (vl s t a) = Bq.obj a := by
  unfold gob
  rw [dite_eq_left (show (vl s t a).val ≤ s.n from Nat.lt_succ_iff.1 a.2)]
  rfl

variable {Bq Aq} (hz : Bq.obj (toV (Fin.last s.n)) = Aq.obj (toV 0))
include hz

lemma gob_r (b : Fin (t.n + 1)) : gob Bq Aq (vr s t b) = Aq.obj b := by
  unfold gob
  by_cases hb : b.val = 0
  · rw [dite_eq_left (show (vr s t b).val ≤ s.n by simp [hb])]
    have h1 : (toV ⟨(vr s t b).val, by simp [hb]⟩ : Vtx s) = toV (Fin.last s.n) :=
      Fin.ext (by simp [hb])
    have h2 : (toV 0 : Vtx t) = b := Fin.ext (by simp [hb])
    rw [h1, hz, h2]
  · rw [dite_eq_right (show ¬ (vr s t b).val ≤ s.n from fun h' => hb (by
      have : s.n + b.val ≤ s.n := h'
      omega))]
    congr 1
    exact Fin.ext (by simp)

/-- Forward columns of the glued prefunctor. -/
def gcf (p : Fin (cat s t).n) (h : (cat s t).s p = true) :
    gob Bq Aq p.castSucc ⟶ gob Bq Aq p.succ :=
  if hp : p.val < s.n then
    eqToHom ((congrArg (gob Bq Aq) (Fin.ext rfl : p.castSucc =
        vl s t (⟨p.val, hp⟩ : Fin s.n).castSucc)).trans (gob_l Bq Aq _)) ≫
      Bq.map (fwdGen s ⟨p.val, hp⟩ (by rw [← sign_pl s t]; exact h)) ≫
      eqToHom ((congrArg (gob Bq Aq) (Fin.ext rfl : p.succ =
        vl s t (⟨p.val, hp⟩ : Fin s.n).succ)).trans (gob_l Bq Aq _)).symm
  else
    have hr : p.val - s.n < t.n := by have := p.2; simp [cat] at this; omega
    have hpr : p = pr s t ⟨p.val - s.n, hr⟩ := Fin.ext (by simp; omega)
    eqToHom ((congrArg (gob Bq Aq) (Fin.ext (by simp; omega))).trans
        (gob_r hz _)) ≫
      Aq.map (fwdGen t ⟨p.val - s.n, hr⟩ (by rw [← sign_pr s t, ← hpr]; exact h)) ≫
      eqToHom ((congrArg (gob Bq Aq) (Fin.ext (by simp; omega))).trans
        (gob_r hz _)).symm

/-- Backward columns of the glued prefunctor. -/
def gcb (p : Fin (cat s t).n) (h : (cat s t).s p = false) :
    gob Bq Aq p.succ ⟶ gob Bq Aq p.castSucc :=
  if hp : p.val < s.n then
    eqToHom ((congrArg (gob Bq Aq) (Fin.ext rfl : p.succ =
        vl s t (⟨p.val, hp⟩ : Fin s.n).succ)).trans (gob_l Bq Aq _)) ≫
      Bq.map (bwdGen s ⟨p.val, hp⟩ (by rw [← sign_pl s t]; exact h)) ≫
      eqToHom ((congrArg (gob Bq Aq) (Fin.ext rfl : p.castSucc =
        vl s t (⟨p.val, hp⟩ : Fin s.n).castSucc)).trans (gob_l Bq Aq _)).symm
  else
    have hr : p.val - s.n < t.n := by have := p.2; simp [cat] at this; omega
    have hpr : p = pr s t ⟨p.val - s.n, hr⟩ := Fin.ext (by simp; omega)
    eqToHom ((congrArg (gob Bq Aq) (Fin.ext (by simp; omega))).trans
        (gob_r hz _)) ≫
      Aq.map (bwdGen t ⟨p.val - s.n, hr⟩ (by rw [← sign_pr s t, ← hpr]; exact h)) ≫
      eqToHom ((congrArg (gob Bq Aq) (Fin.ext (by simp; omega))).trans
        (gob_r hz _)).symm

/-- **The glued prefunctor** on `Vtx (st)`. -/
def glueG : Vtx (cat s t) ⥤q C := mkPre (gob Bq Aq) (gcf hz) (gcb hz)

omit hz in
lemma map_fwd_congr {w : SWord} (G : Vtx w ⥤q C) {p p' : Fin w.n} (hp : p = p')
    (h : w.s p = true) (h' : w.s p' = true) :
    G.map (fwdGen w p h) = eqToHom (by rw [hp]) ≫ G.map (fwdGen w p' h') ≫ eqToHom (by rw [hp]) := by
  subst hp; simp

omit hz in
lemma map_bwd_congr {w : SWord} (G : Vtx w ⥤q C) {p p' : Fin w.n} (hp : p = p')
    (h : w.s p = false) (h' : w.s p' = false) :
    G.map (bwdGen w p h) = eqToHom (by rw [hp]) ≫ G.map (bwdGen w p' h') ≫ eqToHom (by rw [hp]) := by
  subst hp; simp

lemma glue_l : ιl s t ⋙q glueG hz = Bq := by
  refine pre_ext (fun a => gob_l Bq Aq a) (fun q h => ?_) (fun q h => ?_)
  · change (glueG hz).map (fwdGen (cat s t) (pl s t q) (by simpa using h)) = _
    unfold glueG; rw [mkPre_map_fwd, gcf, dite_eq_left (show (pl s t q).val < s.n from q.2)]
    rfl
  · change (glueG hz).map (bwdGen (cat s t) (pl s t q) (by simpa using h)) = _
    unfold glueG; rw [mkPre_map_bwd, gcb, dite_eq_left (show (pl s t q).val < s.n from q.2)]
    rfl

lemma glue_r : ιr s t ⋙q glueG hz = Aq := by
  refine pre_ext (fun b => gob_r hz b) (fun r h => ?_) (fun r h => ?_)
  · change (glueG hz).map (fwdGen (cat s t) (pr s t r) (by simpa using h)) = _
    unfold glueG; rw [mkPre_map_fwd, gcf, dite_eq_right (by simp)]
    have hr : (⟨(pr s t r).val - s.n, by simp⟩ : Fin t.n) = r := Fin.ext (by simp)
    dsimp only
    rw [map_fwd_congr Aq hr _ h]
    exact conj_eq _ _ _ _ _ _ _
  · change (glueG hz).map (bwdGen (cat s t) (pr s t r) (by simpa using h)) = _
    unfold glueG; rw [mkPre_map_bwd, gcb, dite_eq_right (by simp)]
    have hr : (⟨(pr s t r).val - s.n, by simp⟩ : Fin t.n) = r := Fin.ext (by simp)
    dsimp only
    rw [map_bwd_congr Aq hr _ h]
    exact conj_eq _ _ _ _ _ _ _

end Glue

/-- Gluing the two restrictions recovers the prefunctor. -/
lemma res_glue {s t : SWord} (G : Vtx (cat s t) ⥤q C) :
    glueG (Bq := ιl s t ⋙q G) (Aq := ιr s t ⋙q G)
      (congrArg G.obj (vl_last_eq_vr_zero s t)) = G := by
  have hob : ∀ i, gob (ιl s t ⋙q G) (ιr s t ⋙q G) i = G.obj i := fun i => by
    unfold gob
    split_ifs with h
    · rfl
    · exact congrArg G.obj (Fin.ext (show s.n + (i.val - s.n) = i.val by omega))
  refine pre_ext hob (fun p h => ?_) (fun p h => ?_)
  · unfold glueG; rw [mkPre_map_fwd]; unfold gcf
    split_ifs with hp
    · rfl
    · have hr : p.val - s.n < t.n := by have := p.2; simp [cat] at this; omega
      change _ ≫ G.map (fwdGen (cat s t) (pr s t ⟨p.val - s.n, hr⟩) (by
        rw [show pr s t ⟨p.val - s.n, hr⟩ = p from Fin.ext (by simp; omega)]; exact h)) ≫ _ = _
      rw [map_fwd_congr G (show pr s t ⟨p.val - s.n, hr⟩ = p from Fin.ext (by simp; omega)) _ h]
      exact conj_eq _ _ _ _ _ _ _
  · unfold glueG; rw [mkPre_map_bwd]; unfold gcb
    split_ifs with hp
    · rfl
    · have hr : p.val - s.n < t.n := by have := p.2; simp [cat] at this; omega
      change _ ≫ G.map (bwdGen (cat s t) (pr s t ⟨p.val - s.n, hr⟩) (by
        rw [show pr s t ⟨p.val - s.n, hr⟩ = p from Fin.ext (by simp; omega)]; exact h)) ≫ _ = _
      rw [map_bwd_congr G (show pr s t ⟨p.val - s.n, hr⟩ = p from Fin.ext (by simp; omega)) _ h]
      exact conj_eq _ _ _ _ _ _ _

end StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
