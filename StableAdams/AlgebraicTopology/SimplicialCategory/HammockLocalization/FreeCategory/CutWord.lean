module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactor
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Normalization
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
# Words cut at their `E` letters

In `C = Path(M ⊔ E)`,
`W = Path(M)`, at a fixed width `q`:

* `eNat e`, `eCol e`: the constant column of an `E` letter `e : a ⟶ b`, between the constant
  chains at `a` and `b`, with identity verticals;
* `EW F G`: a cut word: a sequence of blocks (words of columns) separated by `E` letters,
  `blk p` or `ex r e p` (`r`, then the constant `E` column `e`, then the last block `p`);
  `toPath` (the word obtained by inserting the `E` columns), `append` (joining the last block of
  the first with the first block of the second), `bnorm` (normalizing every block);
* `bnorm_append_bnorm_left/right`: block normalization ignores inner block normalizations.
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

/-- A chain of `C` with marked verticals. -/
abbrev Ch (M E : V → V → Type w) (q : ℕ) : Type _ := VChain (WM M E) q

/-- The constant chain at a vertex. -/
abbrev cc (q : ℕ) (a : V) : Ch M E q := VChain.const q (vx a : Cf M E)

/-- The constant transformation of an `E` letter. -/
def eNat {a b : V} (e : E a b) : (cc (M := M) (E := E) q a).F ⟶ (cc q b).F where
  app _ := eArr e
  naturality _ _ _ := by
    change 𝟙 _ ≫ eArr e = eArr e ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

@[simp] lemma eNat_app {a b : V} (e : E a b) (j : Fin (q + 1)) :
    (eNat (M := M) (q := q) e).app j = eArr e := rfl

/-- **The constant column of an `E` letter.** -/
def eCol {a b : V} (e : E a b) : (cc (M := M) (E := E) q a) ⟶ cc q b := Column.fwd (eNat e)

/-- **A word cut at its `E` letters.** -/
inductive EW : Ch M E q → Ch M E q → Type _
  /-- A single block. -/
  | blk {F G : Ch M E q} (p : Path F G) : EW F G
  /-- A cut word, an `E` letter, and a last block. -/
  | ex {F : Ch M E q} {a b : V} {G : Ch M E q} (r : EW F (cc q a)) (e : E a b)
      (p : Path (cc q b) G) : EW F G

namespace EW

/-- The word obtained by inserting the `E` columns. -/
def toPath {F : Ch M E q} : {G : Ch M E q} → EW F G → Path F G
  | _, blk p => p
  | _, ex r e p => ((toPath r).cons (eCol e)).comp p

/-- Extend the last block by a word. -/
def appendBlk {F G H : Ch M E q} : EW F G → Path G H → EW F H
  | blk p', p => blk (p'.comp p)
  | ex r e p', p => ex r e (p'.comp p)

/-- **Joining two cut words**, the last block of the first with the first block of the second. -/
def append {F G : Ch M E q} (r : EW F G) : {H : Ch M E q} → EW G H → EW F H
  | _, blk p => appendBlk r p
  | _, ex r' e p => ex (append r r') e p

/-- **Normalize every block.** -/
noncomputable def bnorm {F : Ch M E q} : {G : Ch M E q} → EW F G → EW F G
  | _, blk p => blk (norm p)
  | _, ex r e p => ex (bnorm r) e (norm p)

lemma toPath_appendBlk {F G H : Ch M E q} (r : EW F G) (p : Path G H) :
    toPath (appendBlk r p) = (toPath r).comp p := by
  cases r with
  | blk p' => rfl
  | ex r e p' => simp [appendBlk, toPath, Path.comp_assoc]

lemma toPath_append {F G : Ch M E q} (r : EW F G) : ∀ {H : Ch M E q} (r' : EW G H),
    toPath (append r r') = (toPath r).comp (toPath r')
  | _, blk p => toPath_appendBlk r p
  | _, ex r' e p => by
    simp only [append, toPath]
    rw [toPath_append r r', ← Path.comp_cons, Path.comp_assoc]

lemma appendBlk_comp {F G H K : Ch M E q} (r : EW F G) (p : Path G H) (p' : Path H K) :
    appendBlk (appendBlk r p) p' = appendBlk r (p.comp p') := by
  cases r <;> simp [appendBlk, Path.comp_assoc]

lemma appendBlk_nil {F G : Ch M E q} (r : EW F G) : appendBlk r Path.nil = r := by
  cases r <;> simp [appendBlk]

lemma append_appendBlk {F G H K : Ch M E q} (r : EW F G) (r' : EW G H) (p : Path H K) :
    append r (appendBlk r' p) = appendBlk (append r r') p := by
  cases r' with
  | blk p' =>
    change appendBlk r (p'.comp p) = appendBlk (appendBlk r p') p
    rw [appendBlk_comp]
  | ex r' e p' => rfl

lemma append_assoc {F G H : Ch M E q} (r : EW F G) (r' : EW G H) :
    ∀ {K : Ch M E q} (r'' : EW H K), append (append r r') r'' = append r (append r' r'')
  | _, blk p => (append_appendBlk r r' p).symm
  | _, ex r'' e p => by simp only [append]; rw [append_assoc r r' r'']

lemma append_blk_nil {F G : Ch M E q} (r : EW F G) : append r (blk Path.nil) = r :=
  appendBlk_nil r

lemma bnorm_bnorm {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G), bnorm (bnorm r) = bnorm r
  | _, blk p => by simp [bnorm, HammockColumnNormalization.Hammock.norm_norm]
  | _, ex r e p => by simp only [bnorm]; rw [bnorm_bnorm r, HammockColumnNormalization.Hammock.norm_norm]

lemma bnorm_appendBlk_bnorm {F G H : Ch M E q} (r : EW F G) (p : Path G H) :
    bnorm (appendBlk (bnorm r) p) = bnorm (appendBlk r p) := by
  cases r with
  | blk p' => simp only [bnorm, appendBlk]; rw [norm_comp_norm_left]
  | ex r e p' => simp only [bnorm, appendBlk]; rw [norm_comp_norm_left, bnorm_bnorm]

lemma bnorm_appendBlk_norm {F G H : Ch M E q} (r : EW F G) (p : Path G H) :
    bnorm (appendBlk r (norm p)) = bnorm (appendBlk r p) := by
  cases r with
  | blk p' => simp only [bnorm, appendBlk]; rw [norm_comp_norm_right]
  | ex r e p' => simp only [bnorm, appendBlk]; rw [norm_comp_norm_right]

lemma bnorm_append_bnorm_left {F G : Ch M E q} (r : EW F G) : ∀ {H : Ch M E q} (r' : EW G H),
    bnorm (append (bnorm r) r') = bnorm (append r r')
  | _, blk p => bnorm_appendBlk_bnorm r p
  | _, ex r' e p => by simp only [append, bnorm]; rw [bnorm_append_bnorm_left r r']

lemma bnorm_append_bnorm_right {F G : Ch M E q} (r : EW F G) : ∀ {H : Ch M E q} (r' : EW G H),
    bnorm (append r (bnorm r')) = bnorm (append r r')
  | _, blk p => bnorm_appendBlk_norm r p
  | _, ex r' e p => by
    simp only [append, bnorm]; rw [bnorm_append_bnorm_right r r', HammockColumnNormalization.Hammock.norm_norm]

/-- Normalizing the blocks does not change the normal form of the word. -/
lemma norm_toPath_bnorm {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G),
    norm (toPath (bnorm r)) = norm (toPath r)
  | _, blk p => HammockColumnNormalization.Hammock.norm_norm p
  | _, ex r e p => by
    simp only [bnorm, toPath]
    rw [norm_comp_norm_right, ← Path.comp_toPath_eq_cons, ← Path.comp_toPath_eq_cons,
      Path.comp_assoc, Path.comp_assoc, ← norm_comp_norm_left, norm_toPath_bnorm r,
      norm_comp_norm_left]

end EW

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
