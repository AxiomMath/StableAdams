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
# Normalization of signed-word hammock diagrams

For a relative category `(C, W)`,
objects `x, y` and a signed word `s`, a `p`-simplex of `A_s = N Z_s(C, W; x, y)` is a chain
`c : [p] ⥤ Z_s(C, W; x, y)`; reading it vertex by vertex gives the width-`p` vertical chains
(`chain c i`, the composite `c ⋙ ev i`) and reading it position by position the columns
(`col c q`, forward at `+` positions and backward, marked, at `-` positions). Their composable
word is `word c : HammockWord p x y`.

* `normMap s : A_s ⟶ H(C, W)(x, y)`, `c ↦ HammockColumnNormalization.Hammock.norm (word c)`: a map of simplicial sets
  (`word_restrict`: restricting the chain restricts the word);
-/

open CategoryTheory Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {s : SWord} {x y : C}

/-! ### Evaluation at a vertex -/

variable (W s x y) in
/-- Evaluation of hammocks at a vertex. -/
def ev (i : Vtx s) : Ham W s x y ⥤ C where
  obj A := A.G.obj i
  map f := (f : HamHom _ _).v i
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A path of the shape acts naturally on hammocks. -/
def liftNat {i j : Vtx s} (P : Path i j) : ev W s x y i ⟶ ev W s x y j where
  app A := (Paths.lift A.G).map P
  naturality _ _ f := (HamHom.nat_path f P).symm

lemma liftNat_app {i j : Vtx s} (P : Path i j) (A : Ham W s x y) :
    (liftNat P).app A = (Paths.lift A.G).map P := rfl

/-! ### Chains, columns and the word of a chain of hammocks -/

variable {p : ℕ} (c : Fin (p + 1) ⥤ Ham W s x y)

/-- The vertical chain at a vertex. -/
def chain (i : Vtx s) : VChain W p where
  F := c ⋙ ev W s x y i
  mem h := (c.map h : HamHom _ _).mem i

lemma bwd_mem (q : Fin s.n) (h : s.s q = false) (A : Ham W s x y) :
    W ((liftNat (W := W) (x := x) (y := y) (bwdGen s q h).toPath).app A) :=
  lift_mem_of_bwd W A.G A.bwd (bwdGen s q h).toPath
    (by change (q.castSucc : Fin (s.n + 1)).val ≤ (q.succ : Fin (s.n + 1)).val; simp)

/-- The column at a position: forward at `+`, backward (marked) at `-`. -/
def col (q : Fin s.n) : Column (chain c (toV q.castSucc)) (chain c (toV q.succ)) :=
  if h : s.s q = true then Column.fwd (Functor.whiskerLeft c (liftNat (fwdGen s q h).toPath))
  else Column.bwd (Functor.whiskerLeft c (liftNat (bwdGen s q (by simpa using h)).toPath))
    (fun k => bwd_mem q _ (c.obj k))

/-- The vertical chain at vertex `i`, indexed by a natural number. -/
abbrev vtx (i : ℕ) (h : i ≤ s.n) : VChain W p := chain c (toV ⟨i, Nat.lt_succ_of_le h⟩)

/-- The word of the columns from vertex `a` to vertex `a + d`. -/
def pf (a : ℕ) : (d : ℕ) → (h : a + d ≤ s.n) →
    Path (vtx c a (by omega)) (vtx c (a + d) h)
  | 0, _ => Path.nil
  | d + 1, h => (pf a d (by omega)).cons (col c ⟨a + d, by omega⟩)

lemma vtx_zero : vtx c 0 (Nat.zero_le _) = VChain.const p x := by
  refine VChain.ext (CategoryTheory.Functor.ext (fun k => ?_) (fun k l f => ?_))
  · refine (congrArg (c.obj k).G.obj (show (toV ⟨0, _⟩ : Vtx s) = toV 0 from
      Fin.ext (Nat.zero_mod _).symm)).trans (c.obj k).src
  · change (c.map f : HamHom _ _).v _ = _
    rw [v_congr (c.map f) (show (toV ⟨0, Nat.lt_succ_of_le (Nat.zero_le s.n)⟩ : Vtx s) = toV 0 from
      Fin.ext (Nat.zero_mod _).symm), (c.map f : HamHom _ _).src]
    simp only [eqToHom_trans, VChain.const_map]
    erw [Category.id_comp, eqToHom_trans]
    rfl

lemma vtx_last : vtx c (0 + s.n) (by omega) = VChain.const p y := by
  refine VChain.ext (CategoryTheory.Functor.ext (fun k => ?_) (fun k l f => ?_))
  · refine (congrArg (c.obj k).G.obj (show (toV ⟨0 + s.n, _⟩ : Vtx s) = toV (Fin.last s.n) from
      Fin.ext (Nat.zero_add _))).trans (c.obj k).tgt
  · change (c.map f : HamHom _ _).v _ = _
    rw [v_congr (c.map f) (show (toV ⟨0 + s.n, Nat.lt_succ_of_le (by omega)⟩ : Vtx s) =
      toV (Fin.last s.n) from Fin.ext (Nat.zero_add _)), (c.map f : HamHom _ _).tgt]
    simp only [eqToHom_trans, VChain.const_map]
    erw [Category.id_comp, eqToHom_trans]
    rfl

/-- **The word of a chain of hammocks**, the unnormalized width-`p` hammock. -/
def word : HammockWord (W := W) p x y :=
  (pf c 0 s.n (by omega)).cast (vtx_zero c) (vtx_last c)

/-! ### Restriction -/

lemma restrict_col {p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) (q : Fin s.n) :
    (restrictQ θ).map (col c q) =
      col ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) q := by
  unfold col
  split_ifs <;> rfl

lemma restrict_pf {p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) (a : ℕ) :
    ∀ (d : ℕ) (h : a + d ≤ s.n), (restrictQ θ).mapPath (pf c a d h) =
      pf ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) a d h
  | 0, _ => rfl
  | d + 1, h => by
    change ((restrictQ θ).mapPath (pf c a d (by omega))).cons
      ((restrictQ θ).map (col c ⟨a + d, by omega⟩)) = _
    rw [restrict_pf θ a d, restrict_col]
    rfl

lemma word_restrict {p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p) :
    HammockWord.restrict θ (word c) = word ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) := by
  unfold word HammockWord.restrict
  refine (prefunctor_mapPath_cast (restrictQ θ) _ _ _).trans ?_
  apply eq_of_heq
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  exact heq_of_eq (restrict_pf c θ 0 s.n _)

variable (W s x y) in
/-- **The normalization map** `A_s = N Z_s(C, W; x, y) ⟶ H(C, W)(x, y)`, `c ↦ HammockColumnNormalization.Hammock.norm (word c)`. -/
noncomputable def normMap : nerve (Ham W s x y) ⟶ hom W x y where
  app n := TypeCat.ofHom fun c => ⟨HammockColumnNormalization.Hammock.norm (word (s := s) c), norm_isReduced _⟩
  naturality n m θ := by
    ext c
    apply Subtype.ext
    change HammockColumnNormalization.Hammock.norm (word ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c)) =
      HammockColumnNormalization.Hammock.norm (HammockWord.restrict θ.unop (HammockColumnNormalization.Hammock.norm (word c)))
    exact (congrArg HammockColumnNormalization.Hammock.norm (word_restrict c θ.unop)).symm.trans (norm_restrict_norm θ.unop _).symm

lemma normMap_app (n : SimplexCategoryᵒᵖ) (c : (nerve (Ham W s x y)).obj n) :
    ((normMap W s x y).app n c).1 = HammockColumnNormalization.Hammock.norm (word c) := rfl


/-! ### Generic transport lemmas -/

section Transport

omit [W.IsMultiplicative]
variable {q : ℕ}

lemma heq_cons' {a a' b b' d d' : VChain W q} (ha : a = a') (hb : b = b') (hd : d = d')
    {r : Path a b} {r' : Path a' b'} {e : b ⟶ d} {e' : b' ⟶ d'} (hr : HEq r r') (he : HEq e e') :
    HEq (r.cons e) (r'.cons e') := by
  subst ha hb hd; rw [eq_of_heq hr, eq_of_heq he]

lemma heq_comp' {a a' b b' d d' : VChain W q} (ha : a = a') (hb : b = b') (hd : d = d')
    {r : Path a b} {r' : Path a' b'} {t : Path b d} {t' : Path b' d'} (hr : HEq r r')
    (ht : HEq t t') : HEq (r.comp t) (r'.comp t') := by
  subst ha hb hd; rw [eq_of_heq hr, eq_of_heq ht]

lemma heq_norm [W.IsMultiplicative] {a a' b b' : VChain W q} (ha : a = a') (hb : b = b') {r : Path a b}
    {r' : Path a' b'} (hr : HEq r r') : HEq (norm r) (norm r') := by
  subst ha hb; rw [eq_of_heq hr]

lemma norm_cons_isId [W.IsMultiplicative] {a b d : VChain W q} (h : b = d) (r : Path a b) (e : b ⟶ d)
    (he : Column.IsId e) : HEq (norm (r.cons e)) (norm r) := by
  subst h
  exact heq_of_eq (norm_eq_of_step (Step.del r e he Path.nil))

end Transport

/-! ### Composition of the words of consecutive segments -/

lemma pf_congr (a : ℕ) {d d' : ℕ} (hd : d = d') (h : a + d ≤ s.n) (h' : a + d' ≤ s.n) :
    HEq (pf c a d h) (pf c a d' h') := by
  subst hd; rfl

lemma vtx_congr {i i' : ℕ} (h : i = i') (hi : i ≤ s.n) (hi' : i' ≤ s.n) :
    vtx c i hi = vtx c i' hi' := by
  subst h; rfl

lemma pf_add (a d₁ : ℕ) : ∀ (d₂ : ℕ) (h : a + (d₁ + d₂) ≤ s.n),
    HEq (pf c a (d₁ + d₂) h) ((pf c a d₁ (by omega)).comp (pf c (a + d₁) d₂ (by omega)))
  | 0, _ => HEq.rfl
  | d₂ + 1, h => by
    change HEq ((pf c a (d₁ + d₂) (by omega)).cons (col c ⟨a + (d₁ + d₂), by omega⟩))
      (((pf c a d₁ (by omega)).comp (pf c (a + d₁) d₂ (by omega))).cons
        (col c ⟨a + d₁ + d₂, by omega⟩))
    have hn : a + (d₁ + d₂) = a + d₁ + d₂ := (Nat.add_assoc _ _ _).symm
    refine heq_cons' (d := vtx c (a + (d₁ + d₂) + 1) (by omega))
      (d' := vtx c (a + d₁ + d₂ + 1) (by omega)) rfl (vtx_congr c hn _ _)
      (vtx_congr c (by omega) _ _) (pf_add a d₁ d₂ (by omega)) ?_
    have : ∀ (i i' : ℕ) (hii : i = i') (hi : i < s.n) (hi' : i' < s.n),
        HEq (col c ⟨i, hi⟩) (col c ⟨i', hi'⟩) := by
      intro i i' hii _ _; subst hii; rfl
    exact this _ _ hn _ _

/-! ### Blocks of equal sign compose to one column -/

lemma liftNat_comp {i j k : Vtx s} (P : Path i j) (Q : Path j k) :
    liftNat (W := W) (x := x) (y := y) P ≫ liftNat Q = liftNat (P.comp Q) :=
  NatTrans.ext (funext fun A => ((Paths.lift A.G).map_comp P Q).symm)

lemma col_fwd (q : Fin s.n) (h : s.s q = true) :
    col c q = Column.fwd (Functor.whiskerLeft c (liftNat (fwdGen s q h).toPath)) := by
  unfold col; rw [dite_eq_left h]; rfl

lemma col_bwd (q : Fin s.n) (h : s.s q = false) :
    col c q = Column.bwd (Functor.whiskerLeft c (liftNat (bwdGen s q h).toPath))
      (fun k => bwd_mem q h (c.obj k)) := by
  unfold col; rw [dite_eq_right (by simp [h])]; rfl

lemma rtg_congr {q : ℕ} {a b : VChain W q} {r r' t t' : Path a b} (hr : r = r') (ht : t = t')
    (h : Relation.ReflTransGen Step r t) : Relation.ReflTransGen Step r' t' := by
  subst hr ht; exact h

/-- A block of `+` positions reduces to the single forward column of its composite path. -/
lemma block_fwd (a : ℕ) : ∀ (d : ℕ) (h : a + (d + 1) ≤ s.n)
    (hs : ∀ r : Fin s.n, a ≤ r.val → r.val < a + (d + 1) → s.s r = true)
    (P : Path (toV ⟨a, by omega⟩ : Vtx s) (toV ⟨a + (d + 1), by omega⟩)),
    Relation.ReflTransGen Step (pf c a (d + 1) h)
      (Path.nil.cons (Column.fwd (Functor.whiskerLeft c (liftNat P))))
  | 0, h, hs, P => by
    have h0 := hs ⟨a + 0, by omega⟩ le_rfl (Nat.lt_succ_self a)
    refine rtg_congr (r := Path.nil.cons (col c ⟨a + 0, by omega⟩)) rfl ?_
      Relation.ReflTransGen.refl
    exact congrArg (Path.cons Path.nil) ((col_fwd c _ h0).trans
      (congrArg (fun Q : Path (toV ⟨a, by omega⟩ : Vtx s) (toV ⟨a + (0 + 1), by omega⟩) =>
        Column.fwd (F := vtx c a (by omega)) (G := vtx c (a + (0 + 1)) h)
          (Functor.whiskerLeft c (liftNat Q))) (path_subsingleton s _ P)))
  | d + 1, h, hs, P => by
    have hd := hs ⟨a + (d + 1), by omega⟩ (by simp) (by simp)
    let P' : Path (toV ⟨a, by omega⟩ : Vtx s) (toV ⟨a + (d + 1), by omega⟩) :=
      Classical.choice ((nonempty_path_iff s _ _).2 (Or.inl ⟨show a ≤ a + (d + 1) by omega,
        fun r h1 h2 => hs r h1 (by change r.val < a + (d + 1) at h2; omega)⟩))
    have ih := block_fwd a d (by omega) (fun r h1 h2 => hs r h1 (by omega)) P'
    have hP : P'.comp (fwdGen s ⟨a + (d + 1), by omega⟩ hd).toPath = P := path_subsingleton s _ _
    have st := Step.compFwd (x := vtx c a (by omega)) (y := vtx c (a + (d + 1)) (by omega))
      (z := vtx c (a + (d + 1 + 1)) h) Path.nil (Functor.whiskerLeft c (liftNat P'))
      (Functor.whiskerLeft c (liftNat (fwdGen s ⟨a + (d + 1), by omega⟩ hd).toPath)) Path.nil
    refine rtg_congr (congrArg (Path.cons (pf c a (d + 1) (by omega))) (col_fwd c _ hd).symm)
      ?_ ((reflTransGen_cons ih _).tail st)
    exact congrArg (Path.cons Path.nil) (congrArg Column.fwd
      ((Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft c)
        ((liftNat_comp _ _).trans (congrArg liftNat hP)))))

/-- A block of `-` positions reduces to the single backward column of its composite path. -/
lemma block_bwd (a : ℕ) : ∀ (d : ℕ) (h : a + (d + 1) ≤ s.n)
    (hs : ∀ r : Fin s.n, a ≤ r.val → r.val < a + (d + 1) → s.s r = false)
    (P : Path (toV ⟨a + (d + 1), by omega⟩ : Vtx s) (toV ⟨a, by omega⟩))
    (hP : ∀ k, W ((Functor.whiskerLeft c (liftNat P)).app k)),
    Relation.ReflTransGen Step (pf c a (d + 1) h)
      (Path.nil.cons (Column.bwd (Functor.whiskerLeft c (liftNat P)) hP))
  | 0, h, hs, P, hP => by
    have h0 := hs ⟨a + 0, by omega⟩ le_rfl (Nat.lt_succ_self a)
    refine rtg_congr (r := Path.nil.cons (col c ⟨a + 0, by omega⟩)) rfl ?_
      Relation.ReflTransGen.refl
    refine congrArg (Path.cons Path.nil) ((col_bwd c _ h0).trans ?_)
    have e : (bwdGen s ⟨a + 0, by omega⟩ h0).toPath = P := path_subsingleton s _ _
    subst e
    rfl
  | d + 1, h, hs, P, hP => by
    have hd := hs ⟨a + (d + 1), by omega⟩ (by simp) (by simp)
    let P' : Path (toV ⟨a + (d + 1), by omega⟩ : Vtx s) (toV ⟨a, by omega⟩) :=
      Classical.choice ((nonempty_path_iff s _ _).2 (Or.inr ⟨show a ≤ a + (d + 1) by omega,
        fun r h1 h2 => hs r h1 (by change r.val < a + (d + 1) at h2; omega)⟩))
    have hP' : ∀ k, W ((Functor.whiskerLeft c (liftNat P')).app k) := fun k =>
      lift_mem_of_bwd W (c.obj k).G (c.obj k).bwd P' (by change a ≤ a + (d + 1); omega)
    have ih := block_bwd a d (by omega) (fun r h1 h2 => hs r h1 (by omega)) P' hP'
    have e : (bwdGen s ⟨a + (d + 1), by omega⟩ hd).toPath.comp P' = P := path_subsingleton s _ _
    have st := Step.compBwd (x := vtx c a (by omega)) (y := vtx c (a + (d + 1)) (by omega))
      (z := vtx c (a + (d + 1 + 1)) h) Path.nil (Functor.whiskerLeft c (liftNat P')) hP'
      (Functor.whiskerLeft c (liftNat (bwdGen s ⟨a + (d + 1), by omega⟩ hd).toPath))
      (fun k => bwd_mem _ hd (c.obj k)) Path.nil
    refine rtg_congr (congrArg (Path.cons (pf c a (d + 1) (by omega))) (col_bwd c _ hd).symm)
      ?_ ((reflTransGen_cons ih _).tail st)
    refine congrArg (Path.cons Path.nil) ?_
    have key : ∀ (β β' : (vtx c (a + (d + 1 + 1)) h).F ⟶ (vtx c a (by omega)).F)
        (hβ : ∀ k, W (β.app k)) (hβ' : ∀ k, W (β'.app k)), β = β' →
        Column.bwd β hβ = Column.bwd β' hβ' := by
      rintro β _ hβ _ rfl; rfl
    exact key _ _ _ _ ((Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg
      (Functor.whiskerLeft c) ((liftNat_comp _ _).trans (congrArg liftNat e))))


/-! ### Naturality in word maps -/

section HEqCols

omit [W.IsMultiplicative]
variable {q : ℕ}

lemma col_fwd_heq2 {F F' G G' : VChain W q} (hF : F = F') (hG : G = G') (β : F.F ⟶ G.F)
    (β' : F'.F ⟶ G'.F) (h : ∀ k, HEq (β.app k) (β'.app k)) :
    HEq (Column.fwd β : Column F G) (Column.fwd β' : Column F' G') := by
  subst hF hG
  have : β = β' := NatTrans.ext (funext fun k => eq_of_heq (h k))
  subst this; rfl

lemma col_bwd_heq2 {F F' G G' : VChain W q} (hF : F = F') (hG : G = G') (β : G.F ⟶ F.F)
    (β' : G'.F ⟶ F'.F) (hβ : ∀ k, W (β.app k)) (hβ' : ∀ k, W (β'.app k))
    (h : ∀ k, HEq (β.app k) (β'.app k)) :
    HEq (Column.bwd β hβ : Column F G) (Column.bwd β' hβ' : Column F' G') := by
  subst hF hG
  have : β = β' := NatTrans.ext (funext fun k => eq_of_heq (h k))
  subst this; rfl

lemma isId_fwd_of {F G : VChain W q} (h : F = G) (β : F.F ⟶ G.F)
    (hβ : ∀ k, HEq (β.app k) (𝟙 (F.F.obj k))) : Column.IsId (Column.fwd β : Column F G) := by
  subst h
  have : β = 𝟙 _ := NatTrans.ext (funext fun k => eq_of_heq (hβ k))
  subst this; exact Column.IsId.fwd F

lemma isId_bwd_of {F G : VChain W q} (h : F = G) (β : G.F ⟶ F.F) (hβ' : ∀ k, W (β.app k))
    (hβ : ∀ k, HEq (β.app k) (𝟙 (F.F.obj k))) : Column.IsId (Column.bwd β hβ' : Column F G) := by
  subst h
  have : β = 𝟙 _ := NatTrans.ext (funext fun k => eq_of_heq (hβ k))
  subst this; exact Column.IsId.bwd F hβ'

lemma heq_nil' {F G : VChain W q} (h : F = G) :
    HEq (Path.nil : Path F F) (Path.nil : Path G G) := by
  subst h; rfl

end HEqCols

omit [W.IsMultiplicative] in
lemma lift_heq {i i' j j' : Vtx s} (hi : i = i') (hj : j = j') (P : Path i j) (P' : Path i' j')
    (A : Ham W s x y) : HEq ((Paths.lift A.G).map P) ((Paths.lift A.G).map P') := by
  subst hi hj; rw [path_subsingleton s P P']

section WordMap

variable {a b : SWordCat} (α : a ⟶ b) (c : Fin (p + 1) ⥤ Ham W a x y)

lemma wordMap_G_map (A : Ham W a x y) {i j : Vtx b} (e : i ⟶ j) :
    ((wordMap W α x y).obj A).G.map e = (Paths.lift A.G).map (fiberPath α e) := by
  change (Paths.lift A.G).map ((shapeMap α).map e.toPath) = _
  unfold shapeMap
  rw [Paths.lift_toPath]
  rfl

/-- The vertex `#{α < j}` of `s` over the vertex `j` of `t`. -/
abbrev mv (j : ℕ) (hj : j ≤ b.n) : ℕ := (vmap α ⟨j, by omega⟩).val

lemma mv_le (j : ℕ) (hj : j ≤ b.n) : mv α j hj ≤ a.n :=
  Nat.lt_succ_iff.mp (vmap α ⟨j, by omega⟩).isLt

lemma mv_mono {j j' : ℕ} (hjj : j ≤ j') (hj' : j' ≤ b.n) :
    mv α j (by omega) ≤ mv α j' hj' := vmap_mono α hjj

lemma mv_zero : mv α 0 (Nat.zero_le _) = 0 := by
  have := vmap_zero α; exact congrArg Fin.val this

lemma mv_last : mv α b.n le_rfl = a.n := by
  have := vmap_last α; exact congrArg Fin.val this

lemma vtx_c' (j : ℕ) (hj : j ≤ b.n) :
    vtx (c ⋙ wordMap W α x y) j hj = vtx c (mv α j hj) (mv_le α j hj) := rfl

lemma sign_block (j : ℕ) (hj : j < b.n) (r : Fin a.n) (h1 : mv α j hj.le ≤ r.val)
    (h2 : r.val < mv α (j + 1) hj) : a.s r = b.s ⟨j, hj⟩ := by
  have : α.f r = ⟨j, hj⟩ := (mem_fiber_iff α ⟨j, hj⟩ r).1 ⟨h1, h2⟩
  rw [← α.sign r, this]

/-- One step of the main induction: the column of `c ⋙ α` at position `j` and the block of `c`
over it have the same normalization after any prefix. -/
lemma step_block (j : ℕ) (hj : j < b.n) {F : VChain W p}
    (l : Path F (vtx c (mv α j hj.le) (mv_le α j hj.le))) :
    HEq (norm (l.cons (col (c ⋙ wordMap W α x y) ⟨j, hj⟩)))
      (norm (l.comp (pf c (mv α j hj.le) (mv α (j + 1) hj - mv α j hj.le)
        (by have := mv_mono α (show j ≤ j + 1 by omega) hj; have := mv_le α (j + 1) hj; omega)))) := by
  have hmono := mv_mono α (show j ≤ j + 1 by omega) hj
  have hle := mv_le α (j + 1) hj
  set m := mv α j hj.le with hm
  set m' := mv α (j + 1) hj with hm'
  have hend : m + (m' - m) = m' := by omega
  have hvtx : vtx c (m + (m' - m)) (by omega) = vtx c m' hle := vtx_congr c hend _ _
  rcases Nat.eq_zero_or_pos (m' - m) with hd | hd
  · -- empty fiber: the column is an identity column
    have hmm : m = m' := by omega
    have hV : vtx c m (mv_le α j hj.le) = vtx c m' hle := vtx_congr c hmm _ _
    have hpf : HEq (l.comp (pf c m (m' - m) (by omega))) l := by
      have : ∀ (d : ℕ) (hd0 : d = 0) (hdd : m + d ≤ a.n),
          HEq (l.comp (pf c m d hdd)) l := by
        rintro d rfl hdd; rfl
      exact this _ hd _
    refine HEq.trans ?_ (heq_norm rfl (vtx_congr c (by omega) _ _) hpf).symm
    refine norm_cons_isId hV l _ ?_
    by_cases hs : b.s ⟨j, hj⟩ = true
    · rw [col_fwd _ _ hs]
      refine isId_fwd_of hV _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
        (fwdGen b ⟨j, hj⟩ hs).toPath) _
      erw [Paths.lift_toPath, wordMap_G_map]
      exact (lift_heq rfl (Fin.ext (show mv α (j + 1) hj = m by omega)) _ Path.nil
        (c.obj k)).trans (heq_of_eq (Paths.lift_nil _ _))
    · have hs' : b.s ⟨j, hj⟩ = false := by simpa using hs
      rw [col_bwd _ _ hs']
      refine isId_bwd_of hV _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
        (bwdGen b ⟨j, hj⟩ hs').toPath) _
      erw [Paths.lift_toPath, wordMap_G_map]
      exact (lift_heq (Fin.ext (show mv α (j + 1) hj = m by omega)) rfl _ Path.nil
        (c.obj k)).trans (heq_of_eq (Paths.lift_nil _ _))
  · -- nonempty fiber: the block reduces to the column
    obtain ⟨d, hdd⟩ : ∃ d, m' - m = d + 1 := ⟨m' - m - 1, by omega⟩
    have hsgn : ∀ r : Fin a.n, m ≤ r.val → r.val < m + (d + 1) → a.s r = b.s ⟨j, hj⟩ :=
      fun r h1 h2 => sign_block α j hj r h1 (by omega)
    have hpf : HEq (pf c m (m' - m) (by omega)) (pf c m (d + 1) (by omega)) :=
      pf_congr c m hdd _ _
    by_cases hs : b.s ⟨j, hj⟩ = true
    · let P : Path (toV ⟨m, by omega⟩ : Vtx a) (toV ⟨m + (d + 1), by omega⟩) :=
        Classical.choice ((nonempty_path_iff a _ _).2 (Or.inl ⟨show m ≤ m + (d + 1) by omega,
          fun r h1 h2 => (hsgn r h1 (by change r.val < m + (d + 1) at h2; omega)).trans hs⟩))
      have hb := block_fwd c m d (by omega) (fun r h1 h2 => (hsgn r h1 h2).trans hs) P
      have e1 := norm_eq_of_reflTransGen (reflTransGen_comp_left hb l)
      refine HEq.trans ?_ (heq_norm rfl (vtx_congr c (by omega) _ _)
        (heq_comp' rfl rfl (vtx_congr c (by omega) _ _) HEq.rfl hpf)).symm
      refine HEq.trans ?_ (heq_of_eq e1).symm
      refine heq_norm rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
        (heq_cons' rfl rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
          HEq.rfl ?_)
      rw [col_fwd _ _ hs]
      refine col_fwd_heq2 rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
        _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
        (fwdGen b ⟨j, hj⟩ hs).toPath) ((Paths.lift (c.obj k).G).map P)
      erw [Paths.lift_toPath, wordMap_G_map]
      exact lift_heq rfl (Fin.ext (show mv α (j + 1) hj = m + (d + 1) by omega)) _ _ _
    · have hs' : b.s ⟨j, hj⟩ = false := by simpa using hs
      let P : Path (toV ⟨m + (d + 1), by omega⟩ : Vtx a) (toV ⟨m, by omega⟩) :=
        Classical.choice ((nonempty_path_iff a _ _).2 (Or.inr ⟨show m ≤ m + (d + 1) by omega,
          fun r h1 h2 => (hsgn r h1 (by change r.val < m + (d + 1) at h2; omega)).trans hs'⟩))
      have hP : ∀ k, W ((Functor.whiskerLeft c (liftNat P)).app k) := fun k =>
        lift_mem_of_bwd W (c.obj k).G (c.obj k).bwd P (by change m ≤ m + (d + 1); omega)
      have hb := block_bwd c m d (by omega) (fun r h1 h2 => (hsgn r h1 h2).trans hs') P hP
      have e1 := norm_eq_of_reflTransGen (reflTransGen_comp_left hb l)
      refine HEq.trans ?_ (heq_norm rfl (vtx_congr c (by omega) _ _)
        (heq_comp' rfl rfl (vtx_congr c (by omega) _ _) HEq.rfl hpf)).symm
      refine HEq.trans ?_ (heq_of_eq e1).symm
      refine heq_norm rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
        (heq_cons' rfl rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
          HEq.rfl ?_)
      rw [col_bwd _ _ hs']
      refine col_bwd_heq2 rfl (vtx_congr c (show mv α (j + 1) hj = m + (d + 1) by omega) (mv_le α (j + 1) hj) (by omega))
        _ _ _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
        (bwdGen b ⟨j, hj⟩ hs').toPath) ((Paths.lift (c.obj k).G).map P)
      erw [Paths.lift_toPath, wordMap_G_map]
      exact lift_heq (Fin.ext (show mv α (j + 1) hj = m + (d + 1) by omega)) rfl _ _ _


lemma pf_congr_start {a₀ a₀' : ℕ} (h : a₀ = a₀') (d : ℕ) (h₁ : a₀ + d ≤ a.n) (h₂ : a₀' + d ≤ a.n) :
    HEq (pf c a₀ d h₁) (pf c a₀' d h₂) := by
  subst h; rfl

/-- The prefix of the word of `c` up to the vertex over `j`. -/
def Lp (j : ℕ) (hj : j ≤ b.n) :
    Path (vtx c 0 (Nat.zero_le _)) (vtx c (mv α j hj) (mv_le α j hj)) :=
  (pf c 0 (mv α j hj) (by have := mv_le α j hj; omega)).cast rfl
    (vtx_congr c (Nat.zero_add _) _ _)

lemma main_ind : ∀ (j : ℕ) (hj : 0 + j ≤ b.n),
    HEq (norm (pf (c ⋙ wordMap W α x y) 0 j hj)) (norm (Lp α c (0 + j) hj))
  | 0, hj => by
    have h0 : mv α 0 hj = 0 := mv_zero α
    refine (heq_nil' (vtx_congr c h0 (mv_le α 0 hj) (Nat.zero_le _))).trans ?_
    refine (heq_norm rfl (vtx_congr c (by omega) _ _) ((Quiver.Path.cast_heq _ _ _).trans
      (pf_congr c 0 h0 _ (by omega)))).symm
  | j + 1, hj => by
    have ih := main_ind j (by omega)
    have hj' : 0 + j < b.n := by omega
    have e1 : norm (pf (c ⋙ wordMap W α x y) 0 (j + 1) hj) =
        norm ((norm (pf (c ⋙ wordMap W α x y) 0 j (by omega))).cons
          (col (c ⋙ wordMap W α x y) ⟨0 + j, hj'⟩)) := by
      have := norm_comp_norm_left (pf (c ⋙ wordMap W α x y) 0 j (by omega))
        (Path.nil.cons (col (c ⋙ wordMap W α x y) ⟨0 + j, hj'⟩))
      exact this.symm
    rw [e1]
    have hv0 : vtx c (mv α 0 (Nat.zero_le _)) (mv_le α 0 (Nat.zero_le _)) =
        vtx c 0 (Nat.zero_le _) := vtx_congr c (mv_zero α) _ _
    refine (heq_norm hv0 rfl (heq_cons' hv0 rfl rfl ih HEq.rfl)).trans ?_
    refine (heq_of_eq (norm_comp_norm_left (Lp α c (0 + j) (by omega))
      (Path.nil.cons (col (c ⋙ wordMap W α x y) ⟨0 + j, hj'⟩)))).trans ?_
    refine (step_block α c (0 + j) hj' (Lp α c (0 + j) (by omega))).trans ?_
    have hmono := mv_mono α (show 0 + j ≤ 0 + j + 1 by omega) hj
    have hle := mv_le α (0 + j + 1) hj
    have hmv : mv α (0 + (j + 1)) hj = mv α (0 + j + 1) hj := rfl
    refine heq_norm rfl (vtx_congr c (by omega) _ _) ?_
    refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
    refine HEq.trans ?_ (pf_congr c 0 (show mv α (0 + j) (by omega) +
      (mv α (0 + j + 1) hj - mv α (0 + j) (by omega)) = mv α (0 + j + 1) hj by omega)
      (by omega) (by omega))
    refine HEq.trans ?_ (pf_add c 0 _ _ (by omega)).symm
    exact heq_comp' rfl (vtx_congr c (by omega) (by omega) (by omega))
      (vtx_congr c (by omega) (by omega) (by omega))
      (Quiver.Path.cast_heq _ _ _) (pf_congr_start c (by omega) _ (by omega) (by omega))

/-- **Naturality in word maps**: the normalization of the word of `α_* c` is that of `c`. -/
theorem norm_word_wordMap :
    norm (word (c ⋙ wordMap W α x y)) = norm (word c) := by
  apply eq_of_heq
  unfold word
  rw [norm_cast, norm_cast]
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  refine (main_ind α c b.n (by omega)).trans ?_
  have hl : mv α (0 + b.n) (by omega) = a.n := by
    have := mv_last α
    exact (congrArg (fun j => (vmap α j).val) (Fin.ext (Nat.zero_add b.n))).trans this
  refine heq_norm rfl (vtx_congr c (by omega) _ _) ?_
  exact (Quiver.Path.cast_heq _ _ _).trans (pf_congr c 0 hl _ _)

end WordMap

variable (W x y) in
/-- **The normalization cocone** `A_s ⟶ H(C, W)(x, y)` over the word category `Π`: the maps
`normMap s` are compatible with all word maps. -/
noncomputable def normCocone : Limits.Cocone (A W x y) where
  pt := hom W x y
  ι :=
    { app := fun s => normMap W s x y
      naturality := fun a b α => by
        ext n c
        apply Subtype.ext
        exact norm_word_wordMap α c }

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
