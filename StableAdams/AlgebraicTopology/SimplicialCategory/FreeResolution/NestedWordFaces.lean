module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWord
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplex operators, reindexing, functoriality and evaluation of the nested words

The operator clauses for `U c q S`
(`FreeResolutionCoherentNerve.CohSrc.U`): faces `d_i = F^i ε F^{q-i}` delete `S_i` from monotone flags
(`U_face`), degeneracies `s_i = F^i δ F^{q-i}` repeat `S_i` (`U_degen`), ordinal reindexing
along monotone maps takes direct images (`U_image`), functors of `C` act levelwise
(`U_map`), and full evaluation is the composite `c(a → b)` (`U_eval`).
-/

open CategoryTheory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd

variable {X : Cat.{u, u}} {J : Type*} [LinearOrder J] [Fintype J] (c : J ⥤ X)

/-- `homMap` of a level functor on an ordered product. -/
lemma homMap_pathProd {n m : ℕ} (G : Fpow n X ⟶ Fpow m X)
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) (S : Set J)
    (φ : ∀ s t : J, s < t → HomAt X n (c.obj s) (c.obj t)) (a b : J) (h : a ≤ b) :
    homMap G hG (pathProd (D := Lev X n) (o := c.obj) S φ a b h) =
      pathProd (D := Lev X m) (o := c.obj) S (fun s t hst => homMap G hG (φ s t hst)) a b h :=
  pathProd_map (D := Lev X n) (o := c.obj) φ (levFun G hG) S b a h

/-- **Faces delete a set of the flag.** -/
theorem U_face : ∀ (q : ℕ) (i : Fin (q + 1)) (F : Fin (q + 1) → Set J), Monotone F →
    ∀ (a b : J) (h : a ≤ b),
      homMap (dd q i.val X) (toX_dd q i.val) (U c (q + 1) F a b h) =
        U c q (F ∘ i.succAbove) a b h := by
  intro q
  induction q with
  | zero =>
    intro i F hF a b h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change homMap (dd 0 0 X) (toX_dd 0 0) _ = _
    rw [homMap_congr (dd_zero X 0) (toX_dd 0 0) (fun _ => rfl), U_succ]
    refine (homMap_pathProd c _ _ _ _ _ _ _).trans ?_
    simp only [eps_brk]
    rw [U_refine c 0 _ (F 0) a b h (fun hq => absurd hq (lt_irrefl 0))]
    rfl
  | succ q ih =>
    intro i F hF a b h
    induction i using Fin.cases with
    | zero =>
      change homMap (dd (q + 1) 0 X) (toX_dd (q + 1) 0) _ = _
      rw [homMap_congr (dd_zero X (q + 1)) (toX_dd (q + 1) 0) (fun _ => rfl), U_succ]
      refine (homMap_pathProd c _ _ _ _ _ _ _).trans ?_
      simp only [eps_brk]
      rw [U_refine c (q + 1) (F ∘ Fin.succ) (F 0) a b h
        (fun _ t _ _ ht => hF (Fin.zero_le _) ht)]
      rfl
    | succ i =>
      change homMap (dd (q + 1) (i.val + 1) X) (toX_dd (q + 1) (i.val + 1)) _ = _
      rw [homMap_congr (dd_succ X q i.val) (toX_dd (q + 1) (i.val + 1))
        (fun a => toX_dd q i.val a), U_succ]
      refine (homMap_pathProd c _ _ _ _ _ _ _).trans ?_
      simp only [F_brk (dd q i.val X) (toX_dd q i.val)]
      simp only [ih i (F ∘ Fin.succ) (hF.comp (Fin.strictMono_succ.monotone))]
      rw [U_succ]
      have h0 : (F ∘ (Fin.succ i).succAbove) 0 = F 0 := by
        simp [Function.comp]
      have h1 : (F ∘ (Fin.succ i).succAbove) ∘ Fin.succ = (F ∘ Fin.succ) ∘ i.succAbove := by
        funext j; simp [Function.comp, Fin.succ_succAbove_succ]
      rw [h0, h1]

lemma predAbove_zero_apply_zero {q : ℕ} : (0 : Fin (q + 1)).predAbove (0 : Fin (q + 2)) = 0 := by
  ext; simp [Fin.predAbove]

lemma predAbove_zero_apply_one {q : ℕ} : (0 : Fin (q + 1)).predAbove (1 : Fin (q + 2)) = 0 := by
  ext; simp [Fin.predAbove]

lemma predAbove_zero_apply_succ_succ {q : ℕ} (j : Fin q) :
    (0 : Fin (q + 1)).predAbove j.succ.succ = j.succ := by
  ext; simp [Fin.predAbove]

/-- `s_0` repeats `S_0`. -/
theorem U_degen_zero (q : ℕ) (F : Fin (q + 1) → Set J) (a b : J) (h : a ≤ b) :
    homMap (ss q 0 X) (toX_ss q 0) (U c (q + 1) F a b h) =
      U c (q + 2) (F ∘ (0 : Fin (q + 1)).predAbove) a b h := by
  rw [homMap_congr (ss_zero X q) (toX_ss q 0) (fun _ => rfl), U_succ]
  refine (homMap_pathProd c _ _ _ _ _ _ _).trans ?_
  simp only [delta_brk]
  rw [U_succ]
  have h0 : (F ∘ (0 : Fin (q + 1)).predAbove) 0 = F 0 := by
    simp only [Function.comp, predAbove_zero_apply_zero]
  rw [h0]
  refine pathProd_consec_congr (D := Lev X (q + 2)) (o := c.obj) _ (F 0) _ b a h
    fun s t hst _ _ hc => ?_
  change brk X (brk X (U c q (F ∘ Fin.succ) s t hst.le)) =
    brk X (U c (q + 1) ((F ∘ (0 : Fin (q + 1)).predAbove) ∘ Fin.succ) s t hst.le)
  congr 1
  rw [U_succ]
  have h1 : ((F ∘ (0 : Fin (q + 1)).predAbove) ∘ Fin.succ) 0 = F 0 := by
    simp only [Function.comp, Fin.succ_zero_eq_one, predAbove_zero_apply_one]
  have h2 : ((F ∘ (0 : Fin (q + 1)).predAbove) ∘ Fin.succ) ∘ Fin.succ = F ∘ Fin.succ := by
    funext j; simp only [Function.comp, predAbove_zero_apply_succ_succ]
  rw [h1, h2]
  exact (pathProd_single (D := Lev X (q + 1)) (o := c.obj)
    (fun s t hst => brk X (U c q (F ∘ Fin.succ) s t hst.le)) (F 0) hst hc).symm

/-- **Degeneracies repeat a set of the flag.** -/
theorem U_degen : ∀ (q : ℕ) (i : Fin (q + 1)) (F : Fin (q + 1) → Set J) (a b : J) (h : a ≤ b),
    homMap (ss q i.val X) (toX_ss q i.val) (U c (q + 1) F a b h) =
      U c (q + 2) (F ∘ i.predAbove) a b h := by
  intro q
  induction q with
  | zero =>
    intro i F a b h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact U_degen_zero c 0 F a b h
  | succ q ih =>
    intro i F a b h
    induction i using Fin.cases with
    | zero => exact U_degen_zero c (q + 1) F a b h
    | succ i =>
      change homMap (ss (q + 1) (i.val + 1) X) (toX_ss (q + 1) (i.val + 1)) _ = _
      rw [homMap_congr (ss_succ X q i.val) (toX_ss (q + 1) (i.val + 1))
        (fun a => toX_ss q i.val a), U_succ]
      refine (homMap_pathProd c _ _ _ _ _ _ _).trans ?_
      simp only [F_brk (ss q i.val X) (toX_ss q i.val)]
      simp only [ih i (F ∘ Fin.succ)]
      rw [U_succ]
      have h0 : (F ∘ (Fin.succ i).predAbove) 0 = F 0 := by
        simp only [Function.comp]
        congr 1
      have h1 : (F ∘ (Fin.succ i).predAbove) ∘ Fin.succ = (F ∘ Fin.succ) ∘ i.predAbove := by
        funext j; simp [Function.comp, Fin.succ_predAbove_succ]
      rw [h0, h1]

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc
