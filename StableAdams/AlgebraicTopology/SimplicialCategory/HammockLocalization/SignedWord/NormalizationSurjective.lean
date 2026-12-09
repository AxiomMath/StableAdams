module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Normalization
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
# Every reduced hammock is the normalization of a signed-word diagram


* `NW Q X Y`: a word of a quiver presented by its length, its vertices (indexed by `ℕ`) and its
  arrows; `pwN` its path and `exists_nw`: every path has such a presentation;
* `tr u`: the transpose of a width-`p` hammock word `u`, a chain `[p] ⥤ Z_s(C, W; x, y)` for the
  sign word `s` of its columns, whose word is `u` again (`chain_tr`, `col_tr`, `pf_tr`);
* **`normMap_surjective`**: the normalization maps `A_s ⟶ H(C, W)(x, y)` are jointly surjective in
  every degree; a reduced hammock is the normalization of its own transpose.
-/

open CategoryTheory Quiver

universe v u w₁ w₂

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

/-! ### Presented words of a quiver -/

section NWord

variable {Q : Type w₁} [Quiver.{w₂} Q]

/-- A word of a quiver from `X` to `Y`: its length, vertices and arrows. -/
structure NW (X Y : Q) where
  /-- The length. -/
  n : ℕ
  /-- The vertices (junk beyond `n`). -/
  V : ℕ → Q
  /-- The arrows. -/
  E : ∀ i, i < n → (V i ⟶ V (i + 1))
  h0 : V 0 = X
  hn : V n = Y

/-- The path of the arrows from vertex `a` to vertex `a + d`. -/
def pwN {X Y : Q} (u : NW X Y) (a : ℕ) : (d : ℕ) → a + d ≤ u.n → Path (u.V a) (u.V (a + d))
  | 0, _ => Path.nil
  | d + 1, h => (pwN u a d (by omega)).cons (u.E (a + d) (by omega))

lemma heq_consQ {a a' b b' d d' : Q} (ha : a = a') (hb : b = b') (hd : d = d')
    {r : Path a b} {r' : Path a' b'} {e : b ⟶ d} {e' : b' ⟶ d'} (hr : HEq r r') (he : HEq e e') :
    HEq (r.cons e) (r'.cons e') := by
  subst ha hb hd; rw [eq_of_heq hr, eq_of_heq he]

/-- **Every path has a presentation.** -/
theorem exists_nw : ∀ {X Y : Q} (w : Path X Y), ∃ u : NW X Y, HEq (pwN u 0 u.n (by omega)) w
  | X, _, Path.nil => ⟨⟨0, fun _ => X, fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩, HEq.rfl⟩
  | X, Y, Path.cons (b := Z) w e => by
    classical
    obtain ⟨u, hu⟩ := exists_nw w
    let V' : ℕ → Q := fun i => if i ≤ u.n then u.V i else Y
    have hV : ∀ i, i ≤ u.n → V' i = u.V i := fun i h => ite_eq_left h
    have hVn : V' (u.n + 1) = Y := ite_eq_right (by omega)
    let E' : ∀ i, i < u.n + 1 → (V' i ⟶ V' (i + 1)) := fun i h =>
      if h' : i < u.n then (u.E i h').cast (hV i (by omega)).symm (hV (i + 1) h').symm
      else (e.cast (by rw [hV i (by omega), show i = u.n by omega]; exact u.hn.symm)
        (by rw [show i = u.n by omega]; exact hVn.symm))
    have hE : ∀ i (h : i < u.n), HEq (E' i (by omega)) (u.E i h) := fun i h => by
      change HEq (dite _ _ _) _
      rw [dite_eq_left h]
      exact Quiver.Hom.cast_heq _ _ _
    have hEn : HEq (E' u.n (by omega)) e := by
      change HEq (dite _ _ _) _
      rw [dite_eq_right (lt_irrefl _)]
      exact Quiver.Hom.cast_heq _ _ _
    let u' : NW X Y := ⟨u.n + 1, V', E', (hV 0 (Nat.zero_le _)).trans u.h0, hVn⟩
    have key : ∀ (d : ℕ) (hd : d ≤ u.n), HEq (pwN u' 0 d (by change 0 + d ≤ u.n + 1; omega))
        (pwN u 0 d (by omega)) := by
      intro d hd
      induction d with
      | zero => exact (by
          have : V' 0 = u.V 0 := hV 0 (Nat.zero_le _)
          change HEq (Path.nil : Path (V' 0) (V' 0)) (Path.nil : Path (u.V 0) (u.V 0))
          rw [this])
      | succ d ih =>
        exact heq_consQ (hV 0 (Nat.zero_le _)) (hV _ (by omega)) (hV _ (by omega)) (ih (by omega))
          (hE _ (by omega))
    refine ⟨u', ?_⟩
    change HEq ((pwN u' 0 u.n (by change 0 + u.n ≤ u.n + 1; omega)).cons
      (E' (0 + u.n) (by omega))) _
    have h1 : HEq (pwN u' 0 u.n (by change 0 + u.n ≤ u.n + 1; omega)) w :=
      (key u.n le_rfl).trans hu
    refine heq_consQ ((hV 0 (Nat.zero_le _)).trans u.h0)
      ((hV _ (by omega)).trans ((congrArg u.V (Nat.zero_add _)).trans u.hn)) (by
        change V' (0 + u.n + 1) = Y; rw [Nat.zero_add]; exact hVn) h1 ?_
    have : ∀ (i : ℕ) (hi : i = u.n) (h : i < u.n + 1), HEq (E' i h) e := by
      rintro i rfl h; exact hEn
    exact this _ (Nat.zero_add _) (by omega)

end NWord

/-! ### The transpose of a hammock word -/

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative] {x y : C}
  {p : ℕ}

lemma eqToHom_mem {X Y : C} (h : X = Y) : W (eqToHom h) := by
  subst h; exact W.id_mem _

section Apps

omit [W.IsMultiplicative]
variable {F G : VChain W p}

/-- The components of a forward column. -/
def fApp : (e : Column F G) → e.IsFwd = true → ∀ k, F.F.obj k ⟶ G.F.obj k
  | Column.fwd α, _, k => α.app k
  | Column.bwd _ _, h, _ => absurd h (by simp [Column.IsFwd])

/-- The components of a backward column. -/
def bApp : (e : Column F G) → e.IsFwd = false → ∀ k, G.F.obj k ⟶ F.F.obj k
  | Column.bwd β _, _, k => β.app k
  | Column.fwd _, h, _ => absurd h (by simp [Column.IsFwd])

lemma bApp_mem : ∀ (e : Column F G) (h : e.IsFwd = false) (k : Fin (p + 1)), W (bApp e h k)
  | Column.bwd _ hβ, _, k => hβ k
  | Column.fwd _, h, _ => absurd h (by simp [Column.IsFwd])

lemma fApp_nat : ∀ (e : Column F G) (h : e.IsFwd = true) {k l : Fin (p + 1)} (f : k ⟶ l),
    F.F.map f ≫ fApp e h l = fApp e h k ≫ G.F.map f
  | Column.fwd α, _, _, _, f => α.naturality f
  | Column.bwd _ _, h, _, _, _ => absurd h (by simp [Column.IsFwd])

lemma bApp_nat : ∀ (e : Column F G) (h : e.IsFwd = false) {k l : Fin (p + 1)} (f : k ⟶ l),
    G.F.map f ≫ bApp e h l = bApp e h k ≫ F.F.map f
  | Column.bwd β _, _, _, _, f => β.naturality f
  | Column.fwd _, h, _, _, _ => absurd h (by simp [Column.IsFwd])

end Apps

variable (u : NW (VChain.const (W := W) p x) (VChain.const p y))

/-- The sign word of a hammock word. -/
def sw : SWord := ⟨u.n, fun q => (u.E q.val q.isLt).IsFwd⟩

lemma gen_fwd {i j : Vtx (sw u)} (g : Gen (sw u) i j) (h : (sw u).s g.p = true) :
    i = g.p.castSucc ∧ j = g.p.succ := by
  rcases g.cond with ⟨_, h1, h2⟩ | ⟨h', _, _⟩
  · exact ⟨h1, h2⟩
  · exact absurd (h'.symm.trans h) Bool.false_ne_true

lemma gen_bwd {i j : Vtx (sw u)} (g : Gen (sw u) i j) (h : (sw u).s g.p = false) :
    i = g.p.succ ∧ j = g.p.castSucc := by
  rcases g.cond with ⟨h', _, _⟩ | ⟨_, h1, h2⟩
  · exact absurd (h.symm.trans h') Bool.false_ne_true
  · exact ⟨h1, h2⟩

/-- The row `k` of the transpose: objects and columns of the word at row `k`. -/
def trG (k : Fin (p + 1)) : Vtx (sw u) ⥤q C where
  obj i := (u.V (i : Fin _).val).F.obj k
  map {i j} g :=
    if h : (sw u).s (show Gen (sw u) i j from g).p = true then
      eqToHom (congrArg (fun i : Fin _ => (u.V i.val).F.obj k) (gen_fwd u g h).1) ≫
        fApp (u.E _ (show Gen (sw u) i j from g).p.isLt) h k ≫
          eqToHom (congrArg (fun i : Fin _ => (u.V i.val).F.obj k) (gen_fwd u g h).2).symm
    else
      eqToHom (congrArg (fun i : Fin _ => (u.V i.val).F.obj k) (gen_bwd u g (Bool.eq_false_iff.mpr h)).1) ≫
        bApp (u.E _ (show Gen (sw u) i j from g).p.isLt) (Bool.eq_false_iff.mpr h) k ≫
          eqToHom (congrArg (fun i : Fin _ => (u.V i.val).F.obj k)
            (gen_bwd u g (Bool.eq_false_iff.mpr h)).2).symm

lemma trG_map_fwd (k : Fin (p + 1)) (q : Fin u.n) (h : (sw u).s q = true) :
    (trG u k).map (fwdGen (sw u) q h) = fApp (u.E q.val q.isLt) h k := by
  change dite _ _ _ = _
  refine (dite_eq_left h).trans ?_
  dsimp only [fwdGen]
  erw [eqToHom_refl, Category.id_comp]
  simp
  rfl

lemma trG_map_bwd (k : Fin (p + 1)) (q : Fin u.n) (h : (sw u).s q = false) :
    (trG u k).map (bwdGen (sw u) q h) = bApp (u.E q.val q.isLt) h k := by
  change dite _ _ _ = _
  refine (dite_eq_right (by change ¬ (sw u).s q = true; simp [h])).trans ?_
  dsimp only [bwdGen]
  erw [eqToHom_refl, Category.id_comp]
  simp
  rfl

lemma map_eq_of_const {F : VChain W p} {z : C} (h : F = VChain.const p z) {k l : Fin (p + 1)}
    (f : k ⟶ l) : F.F.map f = eqToHom ((congrArg (fun F : VChain W p => F.F.obj k) h).trans
      (congrArg (fun F : VChain W p => F.F.obj l) h).symm) := by
  subst h; exact (eqToHom_refl _ _).symm

lemma V_zero : u.V (toV (0 : Fin ((sw u).n + 1))).val = VChain.const p x :=
  (congrArg u.V (Nat.zero_mod _)).trans u.h0

/-- The hammock of row `k` of the transpose. -/
def trObj (k : Fin (p + 1)) : Ham W (sw u) x y where
  G := trG u k
  src := congrArg (fun F : VChain W p => F.F.obj k) (V_zero u)
  tgt := congrArg (fun F : VChain W p => F.F.obj k) u.hn
  bwd {i j} g hg := by
    have hn : ¬ (sw u).s (show Gen (sw u) i j from g).p = true := by simpa [sign] using hg
    change W (dite _ _ _)
    erw [dite_eq_right hn]
    exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ (bApp_mem _ _ _) (eqToHom_mem _))

/-- The vertical arrows of the transpose. -/
def trMap {k l : Fin (p + 1)} (f : k ⟶ l) : HamHom (trObj u k) (trObj u l) where
  v i := (u.V (i : Fin _).val).F.map f
  mem i := (u.V (i : Fin _).val).mem f
  nat {i j} g := by
    obtain ⟨q, hq⟩ := g
    rcases hq with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · change (trG u k).map (fwdGen (sw u) q hs) ≫ _ = _ ≫ (trG u l).map (fwdGen (sw u) q hs)
      erw [trG_map_fwd, trG_map_fwd]
      exact (fApp_nat _ hs f).symm
    · change (trG u k).map (bwdGen (sw u) q hs) ≫ _ = _ ≫ (trG u l).map (bwdGen (sw u) q hs)
      erw [trG_map_bwd, trG_map_bwd]
      exact (bApp_nat _ hs f).symm
  src := map_eq_of_const (V_zero u) f
  tgt := map_eq_of_const u.hn f

/-- **The transpose** `[p] ⥤ Z_s(C, W; x, y)` of a width-`p` hammock word. -/
def tr : Fin (p + 1) ⥤ Ham W (sw u) x y where
  obj k := trObj u k
  map f := trMap u f
  map_id k := hom_ext fun i => (u.V (i : Fin _).val).F.map_id k
  map_comp f g := hom_ext fun i => (u.V (i : Fin _).val).F.map_comp f g

lemma chain_tr (i : Vtx (sw u)) : chain (tr u) i = u.V (i : Fin _).val := rfl

lemma col_tr (q : Fin u.n) : col (tr u) q = u.E q.val q.isLt := by
  unfold col
  split_ifs with h
  · have key : ∀ (e : Column (u.V q.val) (u.V (q.val + 1))) (he : e.IsFwd = true)
        (β : (chain (tr u) (toV q.castSucc)).F ⟶ (chain (tr u) (toV q.succ)).F),
        (∀ k, β.app k = fApp e he k) → Column.fwd β = e := by
      intro e he β hβ
      cases e with
      | fwd α =>
        congr 1
        exact NatTrans.ext (funext hβ)
      | bwd _ _ => exact absurd he (by simp [Column.IsFwd])
    refine key _ h _ fun k => ?_
    change (Paths.lift (trG u k)).map (fwdGen (sw u) q h).toPath = _
    erw [Paths.lift_toPath, trG_map_fwd]
  · have h' : (sw u).s q = false := by simpa using h
    have key : ∀ (e : Column (u.V q.val) (u.V (q.val + 1))) (he : e.IsFwd = false)
        (β : (chain (tr u) (toV q.succ)).F ⟶ (chain (tr u) (toV q.castSucc)).F)
        (hβ' : ∀ k, W (β.app k)), (∀ k, β.app k = bApp e he k) → Column.bwd β hβ' = e := by
      intro e he β hβ' hβ
      cases e with
      | bwd β' _ =>
        have : β = β' := NatTrans.ext (funext hβ)
        subst this; rfl
      | fwd _ => exact absurd he (by simp [Column.IsFwd])
    refine key _ h' _ _ fun k => ?_
    change (Paths.lift (trG u k)).map (bwdGen (sw u) q h').toPath = _
    erw [Paths.lift_toPath, trG_map_bwd]

lemma pf_tr (a : ℕ) : ∀ (d : ℕ) (h : a + d ≤ u.n), pf (tr u) a d h = pwN u a d h
  | 0, _ => rfl
  | d + 1, h => by
    have hn : (sw u).n = u.n := rfl
    change (pf (tr u) a d (by omega)).cons (col (tr u) ⟨a + d, by omega⟩) =
      (pwN u a d (by omega)).cons (u.E (a + d) (by omega))
    exact (congrArg (fun r => Path.cons r (col (tr u) ⟨a + d, by omega⟩)) (pf_tr a d (by omega))).trans
      (congrArg (Path.cons (pwN u a d (by omega))) (col_tr u ⟨a + d, by omega⟩))

/-! ### Joint surjectivity -/

/-- **Every reduced hammock is a representative**: it is the normalization of the word of its own
transpose. -/
theorem normMap_surjective (n : SimplexCategoryᵒᵖ) (w : (hom W x y).obj n) :
    ∃ (s : SWord) (c : (nerve (Ham W s x y)).obj n), (normMap W s x y).app n c = w := by
  obtain ⟨u, hu⟩ := exists_nw (Q := VChain W n.unop.len) w.1
  refine ⟨sw u, tr u, Subtype.ext ?_⟩
  change norm (word (tr u)) = w.1
  have : word (tr u) = w.1 := by
    apply eq_of_heq
    unfold word
    refine (Quiver.Path.cast_heq _ _ _).trans ?_
    exact (heq_of_eq (pf_tr u 0 _ _)).trans hu
  rw [this]
  exact norm_of_isReduced w.2

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim
