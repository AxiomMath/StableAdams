module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.NormalizationSurjective
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.PathLifting

@[expose] public section

/-!
# A chain of signed-word hammocks is determined by its word

* `chain_ext`: a chain `[p] ⥤ Z_s(C, W; x, y)` is determined by its vertical chains and columns;
* `decomp`: a presented word whose path agrees with the word of a chain has the same vertices
  and columns;
* **`rep_eq_tr`**: if the word of `c : [p] ⥤ Z_s(C, W; x, y)` is the path of a presented word
  `u`, then `(s, c)` is literally the transpose `(sw u, tr u)`; in particular two representatives
  with the same word are equal.
-/

open CategoryTheory Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordRep

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative] {x y : C}
  {p : ℕ}

/-! ### Generic transport lemmas -/

lemma prefunctor_hext {V : Type*} [Quiver V] {D : Type*} [Quiver D] {F G : V ⥤q D}
    (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ (X Y : V) (f : X ⟶ Y), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨Fo, Fm⟩ := F
  obtain ⟨Go, Gm⟩ := G
  obtain rfl : Fo = Go := funext h_obj
  have : @Fm = @Gm := by
    funext X Y f
    exact eq_of_heq (h_map X Y f)
  subst this; rfl

lemma cons_heq_inv {Q : Type*} [Quiver Q] {a a' b b' z z' : Q} (ha : a = a') (hz : z = z')
    (r : Path a b) (e : b ⟶ z) (r' : Path a' b') (e' : b' ⟶ z') (h : HEq (r.cons e) (r'.cons e')) :
    b = b' ∧ HEq r r' ∧ HEq e e' := by
  subst ha hz
  have h' := eq_of_heq h
  exact ⟨Path.obj_eq_of_cons_eq_cons h', Path.heq_of_cons_eq_cons h',
    Path.hom_heq_of_cons_eq_cons h'⟩

lemma heq_length {Q : Type*} [Quiver Q] {a a' b b' : Q} (ha : a = a') (hb : b = b')
    {r : Path a b} {r' : Path a' b'} (h : HEq r r') : r.length = r'.length := by
  subst ha hb; rw [eq_of_heq h]

omit [W.IsMultiplicative] in
lemma heq_fwd_app {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (α : F.F ⟶ G.F)
    (α' : F'.F ⟶ G'.F) (h : HEq (Column.fwd α : Column F G) (Column.fwd α' : Column F' G'))
    (k : Fin (p + 1)) : HEq (α.app k) (α'.app k) := by
  subst hF hG
  have h' := eq_of_heq h
  injection h' with h''
  rw [h'']

omit [W.IsMultiplicative] in
lemma heq_bwd_app {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (β : G.F ⟶ F.F)
    (β' : G'.F ⟶ F'.F) (hβ : ∀ k, W (β.app k)) (hβ' : ∀ k, W (β'.app k))
    (h : HEq (Column.bwd β hβ : Column F G) (Column.bwd β' hβ' : Column F' G'))
    (k : Fin (p + 1)) : HEq (β.app k) (β'.app k) := by
  subst hF hG
  have h' := eq_of_heq h
  injection h' with h''
  rw [h'']

omit [W.IsMultiplicative] in
lemma isFwd_heq {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (e : Column F G)
    (e' : Column F' G') (h : HEq e e') : e.IsFwd = e'.IsFwd := by
  subst hF hG; rw [eq_of_heq h]

omit [W.IsMultiplicative] in
lemma hamHom_hext {s : SWord} {A A' B B' : Ham W s x y} (hA : A = A') (hB : B = B')
    (f : HamHom A B) (g : HamHom A' B') (h : ∀ i, HEq (f.v i) (g.v i)) : HEq f g := by
  subst hA hB
  exact heq_of_eq (HamHom.ext (funext fun i => eq_of_heq (h i)))

/-! ### A chain is determined by its chains and columns -/

variable {s : SWord}

lemma isFwd_col (c : Fin (p + 1) ⥤ Ham W s x y) (q : Fin s.n) : (col c q).IsFwd = s.s q := by
  by_cases h : s.s q = true
  · rw [col_fwd c q h, h]; rfl
  · have h' : s.s q = false := by simpa using h
    rw [col_bwd c q h', h']; rfl

lemma G_map_heq {c d : Fin (p + 1) ⥤ Ham W s x y} (hv : ∀ i, chain c i = chain d i)
    (he : ∀ q, HEq (col c q) (col d q)) (k : Fin (p + 1)) {i j : Vtx s} (g : i ⟶ j) :
    HEq ((c.obj k).G.map g) ((d.obj k).G.map g) := by
  obtain ⟨q, hq⟩ := g
  rcases hq with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · have h1 := he q
    rw [col_fwd c q hs, col_fwd d q hs] at h1
    have h2 := heq_fwd_app (hv _) (hv _) _ _ h1 k
    change HEq ((c.obj k).G.map (fwdGen s q hs)) ((d.obj k).G.map (fwdGen s q hs))
    refine HEq.trans (heq_of_eq ?_) (h2.trans (heq_of_eq ?_))
    · exact (Paths.lift_toPath _ _).symm
    · exact Paths.lift_toPath _ _
  · have h1 := he q
    rw [col_bwd c q hs, col_bwd d q hs] at h1
    have h2 := heq_bwd_app (hv _) (hv _) _ _ _ _ h1 k
    change HEq ((c.obj k).G.map (bwdGen s q hs)) ((d.obj k).G.map (bwdGen s q hs))
    refine HEq.trans (heq_of_eq ?_) (h2.trans (heq_of_eq ?_))
    · exact (Paths.lift_toPath _ _).symm
    · exact Paths.lift_toPath _ _

/-- **A chain of hammocks is determined by its vertical chains and its columns.** -/
theorem chain_ext {c d : Fin (p + 1) ⥤ Ham W s x y} (hv : ∀ i, chain c i = chain d i)
    (he : ∀ q, HEq (col c q) (col d q)) : c = d := by
  have hobj : ∀ k, c.obj k = d.obj k := fun k => Ham.ext (prefunctor_hext
    (fun i => congrArg (fun F : VChain W p => F.F.obj k) (hv i))
    (fun i j g => G_map_heq hv he k g))
  refine CategoryTheory.Functor.hext hobj fun k l f => ?_
  exact hamHom_hext (hobj k) (hobj l) _ _ fun i => CoverLift.map_heq_of_eq (hv i) f

/-! ### Presented words with the same path -/

lemma length_pwN {Q : Type*} [Quiver Q] {X Y : Q} (u : NW X Y) (a : ℕ) :
    ∀ (d : ℕ) (h : a + d ≤ u.n), (pwN u a d h).length = d
  | 0, _ => rfl
  | d + 1, h => by
    change (pwN u a d _).length + 1 = d + 1
    rw [length_pwN u a d]

lemma length_pf (c : Fin (p + 1) ⥤ Ham W s x y) (a : ℕ) :
    ∀ (d : ℕ) (h : a + d ≤ s.n), (pf c a d h).length = d
  | 0, _ => rfl
  | d + 1, h => by
    change (pf c a d _).length + 1 = d + 1
    rw [length_pf c a d]

lemma col_heq_idx (c : Fin (p + 1) ⥤ Ham W s x y) {i i' : ℕ} (h : i = i') (hi : i < s.n)
    (hi' : i' < s.n) : HEq (col c ⟨i, hi⟩) (col c ⟨i', hi'⟩) := by
  subst h; rfl

omit [W.IsMultiplicative] in
lemma E_heq_idx {X Y : VChain W p} (u : NW X Y) {i i' : ℕ} (h : i = i') (hi : i < u.n)
    (hi' : i' < u.n) : HEq (u.E i hi) (u.E i' hi') := by
  subst h; rfl

/-- A presented word whose path agrees with the word of a chain has the same vertices and
columns. -/
lemma decomp (c : Fin (p + 1) ⥤ Ham W s x y) (u : NW (VChain.const (W := W) p x) (VChain.const p y))
    (h0 : vtx c 0 (Nat.zero_le _) = u.V 0) :
    ∀ (d : ℕ) (hd : d ≤ s.n) (hd' : d ≤ u.n),
      vtx c (0 + d) (by omega) = u.V (0 + d) →
      HEq (pf c 0 d (by omega)) (pwN u 0 d (by omega)) →
      (∀ i (hi : i ≤ d), vtx c i (by omega) = u.V i) ∧
        (∀ i (hi : i < d), HEq (col c ⟨i, by omega⟩) (u.E i (by omega)))
  | 0, _, _, _, _ => ⟨fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | d + 1, hd, hd', hz, h => by
    obtain ⟨hb, hr, he⟩ := cons_heq_inv h0 hz _ _ _ _ h
    obtain ⟨ih1, ih2⟩ := decomp c u h0 d (by omega) (by omega) hb hr
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i (d + 1) with h' | h'
      · exact ih1 i (by omega)
      · obtain rfl : i = d + 1 := by omega
        exact (vtx_congr c (by omega) _ _).trans (hz.trans (congrArg u.V (by omega)))
    · rcases Nat.lt_or_ge i d with h' | h'
      · exact ih2 i h'
      · obtain rfl : i = d := by omega
        exact (col_heq_idx c (Nat.zero_add i).symm _ _).trans
          (he.trans (E_heq_idx u (Nat.zero_add i) _ _))

/-- **A representative is the transpose of its word.** -/
theorem rep_eq_tr (c : Fin (p + 1) ⥤ Ham W s x y)
    (u : NW (VChain.const (W := W) p x) (VChain.const p y))
    (h : HEq (pwN u 0 u.n (by omega)) (word c)) :
    (⟨s, c⟩ : Σ s : SWord, Fin (p + 1) ⥤ Ham W s x y) = ⟨sw u, tr u⟩ := by
  have h' : HEq (pf c 0 s.n (by omega)) (pwN u 0 u.n (by omega)) :=
    ((Quiver.Path.cast_heq _ _ _).symm.trans h.symm)
  have hn : s.n = u.n := by
    have := heq_length (vtx_zero c |>.trans u.h0.symm) ((vtx_last c).trans
      (u.hn.symm.trans (congrArg u.V (Nat.zero_add _).symm))) h'
    rwa [length_pf, length_pwN] at this
  obtain ⟨n, f⟩ := s
  change n = u.n at hn
  subst hn
  have h0 : vtx c 0 (Nat.zero_le _) = u.V 0 := (vtx_zero c).trans u.h0.symm
  have hz : vtx c (0 + u.n) (by change 0 + u.n ≤ u.n; omega) = u.V (0 + u.n) :=
    (vtx_last c).trans (u.hn.symm.trans (congrArg u.V (Nat.zero_add _).symm))
  obtain ⟨hV, hE⟩ := decomp c u h0 u.n (le_refl _) (le_refl _) hz h'
  have hf : f = (sw u).s := funext fun q => by
    have := isFwd_heq (hV q.val (Nat.le_of_lt q.isLt)) (hV (q.val + 1) q.isLt) _ _
      (hE q.val q.isLt)
    rw [isFwd_col] at this
    exact this
  subst hf
  refine Sigma.ext rfl (heq_of_eq (chain_ext (fun i => ?_) (fun q => ?_)))
  · exact (hV i.val (Nat.lt_succ_iff.mp i.isLt)).trans (chain_tr u i).symm
  · exact (hE q.val q.isLt).trans (heq_of_eq (col_tr u q).symm)

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordRep
