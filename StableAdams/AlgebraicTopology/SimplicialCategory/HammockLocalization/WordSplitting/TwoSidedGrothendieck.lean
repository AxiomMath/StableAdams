module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.EndpointAction
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.Basic
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.SplitCategory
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
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Hammock word splitting as two-sided Grothendieck constructions

For nonempty words `s`, `t`, the split category
`HammockWordSplitting.HSplit.SObj W s t x y` (isomorphic to `Z_{st}(x, y)` by `splitF`/`glueF`) is isomorphic
to the two-sided Grothendieck construction `SignedWordHammockDiagram.TwoSided.Obj F G` over the marked arrows `W`
(`WCat W`) of the endpoint actions `P = Z_s(x, -)`, `Q = Z_t(-, y)` (`HammockTwoSidedGrothendieck.HamEnd`), in the four
sign cases of the last sign of `s` and the first sign of `t`.

The vertical data over the middle marked arrow `u` are converted, side by side, into arrows
`P(u) B → B'`, `B → P(u) B'`, `A → Q(u) A'` or `Q(u) A → A'` (`toCovL`, `toContraL`,
`toContraF`, `toCovF` and their inverses): each assertion is its final or initial commuting
square, with every other vertical square unchanged.
-/

open CategoryTheory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### Generic tools -/

omit [W.IsMultiplicative] in
lemma heq_eqToHom_comp {A A' B : C} (h : A' = A) (f : A ⟶ B) : HEq (eqToHom h ≫ f) f := by
  subst h; simp

omit [W.IsMultiplicative] in
lemma heq_comp_eqToHom {A B B' : C} (f : A ⟶ B) (h : B = B') : HEq (f ≫ eqToHom h) f := by
  subst h; simp

omit [W.IsMultiplicative] in
lemma heq_eqToHom_eqToHom {A B A' B' : C} (h : A = B) (h' : A' = B') (hA : A = A') :
    HEq (eqToHom h) (eqToHom h') := by
  subst hA h h'; rfl

/-! ### Left side, last sign `+`: data over `u` versus arrows `P(u) B ⟶ B'` -/

section LeftCov

variable {s : SWord} (hs : 0 < s.n) (hl : s.s (lp hs) = true) {x z z' : C}

/-- The vertical maps of `P(u) B ⟶ B'` from data over `u`. -/
def vbTo {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    (i : Vtx s) : obL B z' i ⟶ B'.G.obj i :=
  if hi : (show Fin (s.n + 1) from i) = Fin.last s.n then
    eqToHom (by rw [show i = Fin.last s.n from hi, obL_last]; exact B'.tgt.symm)
  else eqToHom (obL_ne B z' hi) ≫ vb i

lemma vbTo_ne {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    {i : Fin (s.n + 1)} (hi : i ≠ Fin.last s.n) :
    vbTo vb i = eqToHom (obL_ne B z' hi) ≫ vb i := by
  unfold vbTo; rw [dite_eq_right hi]

lemma vbTo_lp {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) :
    vbTo vb (lp hs).succ = eqToHom (by rw [lp_succ hs, obL_last]; exact B'.tgt.symm) := by
  unfold vbTo; rw [dite_eq_left (lp_succ hs)]

lemma vbTo_last {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) :
    vbTo vb (Fin.last s.n) = eqToHom (by rw [obL_last]; exact B'.tgt.symm) := by
  unfold vbTo; rw [dite_eq_left rfl]

omit [W.IsMultiplicative] in
lemma sq_conj_l {P Q P' Q' : C} {F : P ⟶ Q} {G : P ⟶ P'} {G' : Q ⟶ Q'} {F' : P' ⟶ Q'}
    (h : F ≫ G' = G ≫ F') {P₀ Q₀ : C} (a : P₀ = P) (b : Q = Q₀) (b' : Q₀ = Q) (a' : P₀ = P) :
    (eqToHom a ≫ F ≫ eqToHom b) ≫ (eqToHom b' ≫ G') = (eqToHom a' ≫ G) ≫ F' := by
  subst a b; simpa using h

omit [W.IsMultiplicative] in
lemma sq_conj_l_last {P Q P' Q' Z Z' : C} {F : P ⟶ Q} {G : P ⟶ P'} {F' : P' ⟶ Q'} {u : Z ⟶ Z'}
    (hQ : Q = Z) (hQ' : Q' = Z') (h : F ≫ eqToHom hQ ≫ u ≫ eqToHom hQ'.symm = G ≫ F')
    {P₀ Z₀ : C} (a : P₀ = P) (b : Z' = Z₀) (c : Z₀ = Q') (a' : P₀ = P) :
    (eqToHom a ≫ (F ≫ eqToHom hQ ≫ u) ≫ eqToHom b) ≫ eqToHom c = (eqToHom a' ≫ G) ≫ F' := by
  subst a b hQ hQ'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h

variable {B : Ham W s x z} {B' : Ham W s x z'} {u : z ⟶ z'}
  (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) (mb : ∀ a, W (vb a))
  (nb : ∀ {i j : Vtx s} (e : i ⟶ j), B.G.map e ≫ vb j = vb i ≫ B'.G.map e)
  (sb : vb (toV 0) = eqToHom (B.src.trans B'.src.symm))
  (tb : vb (toV (Fin.last s.n)) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm)

include tb in
lemma vb_lp : vb (lp hs).succ =
    eqToHom (tgt_lp hs B) ≫ u ≫ eqToHom (tgt_lp hs B').symm := by
  have : ∀ {i i' : Vtx s} (h : i = i'), vb i = eqToHom (congrArg B.G.obj h) ≫ vb i' ≫
      eqToHom (congrArg B'.G.obj h.symm) := fun h => by subst h; simp
  rw [this (show ((lp hs).succ : Vtx s) = toV (Fin.last s.n) from lp_succ hs), tb]
  simp

include mb nb sb tb in
/-- **Data over `u` give an arrow `P(u) B ⟶ B'`.** -/
def toCovL : covL hs hl u B ⟶ B' where
  v i := vbTo vb i
  mem i := by
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vbTo_last]; exact eqToHom_mem _
    · rw [vbTo_ne vb hi]; exact W.comp_mem _ _ (eqToHom_mem _) (mb i)
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (fwdGen s p h) ≫ vbTo vb p.succ =
        vbTo vb p.castSucc ≫ B'.G.map (fwdGen s p h)
      rw [mkPre_map_fwd, vbTo_ne vb (Fin.castSucc_ne_last p)]
      by_cases hp : p = lp hs
      · subst hp
        rw [cfL_lp, vbTo_lp]
        refine sq_conj_l_last (tgt_lp hs B) (tgt_lp hs B') ?_ _ _ _ _
        have := nb (fwdGen s (lp hs) h)
        rwa [vb_lp hs vb tb] at this
      · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
        rw [cfL_ne hs u B h hp, vbTo_ne vb hp']
        exact sq_conj_l (nb (fwdGen s p h)) _ _ _ _
    · change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (bwdGen s p h) ≫
        vbTo vb p.castSucc = vbTo vb p.succ ≫ B'.G.map (bwdGen s p h)
      rw [mkPre_map_bwd, vbTo_ne vb (Fin.castSucc_ne_last p),
        vbTo_ne vb (succ_ne_last_of_bwd hs hl h)]
      exact sq_conj_l (nb (bwdGen s p h)) _ _ _ _
  src := by
    change vbTo vb (0 : Fin (s.n + 1)) = _
    rw [vbTo_ne vb (zero_ne_last hs)]
    change _ ≫ vb (toV 0) = _
    rw [sb]; exact eqToHom_trans _ _
  tgt := by
    change vbTo vb (Fin.last s.n) = _
    rw [vbTo_last]; rfl

omit [W.IsMultiplicative] in
lemma sq_unconj {P Q P' Q' P₀ Q₀ : C} {F : P ⟶ Q} {H : P₀ ⟶ P'} {H' : Q₀ ⟶ Q'}
    {F' : P' ⟶ Q'} (a : P₀ = P) (b : Q = Q₀) (b' : Q = Q₀) (a' : P = P₀)
    (h : (eqToHom a ≫ F ≫ eqToHom b) ≫ H' = H ≫ F') :
    F ≫ (eqToHom b' ≫ H') = (eqToHom a' ≫ H) ≫ F' := by
  subst a b; simpa using h

omit [W.IsMultiplicative] in
lemma sq_unconj_last {P Q P' Q' Z Z' P₀ Z₀ : C} {F : P ⟶ Q} {H : P₀ ⟶ P'} {F' : P' ⟶ Q'}
    {u : Z ⟶ Z'} (hQ : Q = Z) (hQ' : Q' = Z') (a : P₀ = P) (b : Z' = Z₀)
    (c : Z₀ = Q') (a' : P = P₀)
    (h : (eqToHom a ≫ (F ≫ eqToHom hQ ≫ u) ≫ eqToHom b) ≫ eqToHom c = H ≫ F') :
    F ≫ eqToHom hQ ≫ u ≫ eqToHom hQ'.symm = (eqToHom a' ≫ H) ≫ F' := by
  subst a b hQ hQ'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h

omit [W.IsMultiplicative] in
lemma comp_eqToHom_eqToHom' {A B D : C} (f : A ⟶ B) (h1 : B = D) (h2 : D = B) :
    (f ≫ eqToHom h1) ≫ eqToHom h2 = f := by
  subst h1; simp

omit [W.IsMultiplicative] in
lemma eqToHom_eqToHom_comp {A B D : C} (h1 : A = B) (h2 : B = A) (f : A ⟶ D) :
    eqToHom h1 ≫ eqToHom h2 ≫ f = f := by
  subst h1; simp

omit [W.IsMultiplicative] in
lemma heq_conj4 {P₀ P₁ P Q Q₁ Q₂ R : C} (X : P ⟶ Q) (Y : Q₂ ⟶ R) (a : P₀ = P₁) (b : P₁ = P)
    (c : Q = Q₁) (d : Q₁ = Q₂) (hQ : Q = Q₂) :
    HEq ((eqToHom a ≫ (eqToHom b ≫ X) ≫ eqToHom c) ≫ (eqToHom d ≫ Y)) (X ≫ eqToHom hQ ≫ Y) := by
  cases a; cases b; cases c; cases d; simp

omit [W.IsMultiplicative] in
lemma heq_eqToHom_comp_eqToHom {A B D A' D' : C} (h1 : A' = B) (h2 : B = D') (h : A = D)
    (hA : A = A') (hD : D = D') : HEq (eqToHom h) (eqToHom h1 ≫ eqToHom h2) := by
  cases hA; cases hD; cases h1; cases h2; simp

/-- The data over `u` of an arrow `P(u) B ⟶ B'`. -/
def vbOf (b : covL hs hl u B ⟶ B') (a : Vtx s) : B.G.obj a ⟶ B'.G.obj a :=
  if ha : (show Fin (s.n + 1) from a) = Fin.last s.n then
    eqToHom (by rw [show a = Fin.last s.n from ha]; exact B.tgt) ≫ u ≫
      eqToHom (by rw [show a = Fin.last s.n from ha]; exact B'.tgt.symm)
  else eqToHom (obL_ne B z' ha).symm ≫ (b : HamHom _ B').v a

lemma vbOf_ne (b : covL hs hl u B ⟶ B') {a : Fin (s.n + 1)} (ha : a ≠ Fin.last s.n) :
    vbOf hs hl b a = eqToHom (obL_ne B z' ha).symm ≫ (b : HamHom _ B').v a := by
  unfold vbOf; rw [dite_eq_right ha]

lemma vbOf_last (b : covL hs hl u B ⟶ B') :
    vbOf hs hl b (Fin.last s.n) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm := by
  unfold vbOf; rw [dite_eq_left rfl]; rfl

lemma vbOf_lp (b : covL hs hl u B ⟶ B') :
    vbOf hs hl b (lp hs).succ = eqToHom (tgt_lp hs B) ≫ u ≫ eqToHom (tgt_lp hs B').symm := by
  unfold vbOf; rw [dite_eq_left (lp_succ hs)]

lemma b_lp (b : covL hs hl u B ⟶ B') :
    (b : HamHom _ B').v (lp hs).succ =
      eqToHom (by rw [lp_succ hs]; exact (obL_last B z').trans B'.tgt.symm) := by
  have e := v_congr b (i := (lp hs).succ) (i' := toV (Fin.last s.n)) (lp_succ hs)
  rw [b.tgt] at e
  rw [e]; exact eqToHom3 _ _ _ _

lemma vbOf_mem (b : covL hs hl u B ⟶ B') (hu : W u) (a : Vtx s) : W (vbOf hs hl b a) := by
  by_cases ha : (show Fin (s.n + 1) from a) = Fin.last s.n
  · rw [show a = Fin.last s.n from ha, vbOf_last]
    exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ hu (eqToHom_mem _))
  · rw [vbOf_ne hs hl b ha]; exact W.comp_mem _ _ (eqToHom_mem _) ((b : HamHom _ B').mem a)

lemma vbOf_nat (b : covL hs hl u B ⟶ B') {i j : Vtx s} (e : i ⟶ j) :
    B.G.map e ≫ vbOf hs hl b j = vbOf hs hl b i ≫ B'.G.map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change B.G.map (fwdGen s p h) ≫ vbOf hs hl b p.succ =
      vbOf hs hl b p.castSucc ≫ B'.G.map (fwdGen s p h)
    have hb := (b : HamHom _ B').nat (fwdGen s p h)
    change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (fwdGen s p h) ≫
      (b : HamHom _ B').v p.succ = (b : HamHom _ B').v p.castSucc ≫ B'.G.map (fwdGen s p h) at hb
    rw [mkPre_map_fwd] at hb
    rw [vbOf_ne hs hl b (Fin.castSucc_ne_last p)]
    by_cases hp : p = lp hs
    · subst hp
      rw [cfL_lp, b_lp] at hb
      rw [vbOf_lp]
      exact sq_unconj_last (tgt_lp hs B) (tgt_lp hs B') _ _ _ _ hb
    · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
      rw [cfL_ne hs u B h hp] at hb
      rw [vbOf_ne hs hl b hp']
      exact sq_unconj _ _ _ _ hb
  · change B.G.map (bwdGen s p h) ≫ vbOf hs hl b p.castSucc =
      vbOf hs hl b p.succ ≫ B'.G.map (bwdGen s p h)
    have hb := (b : HamHom _ B').nat (bwdGen s p h)
    change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (bwdGen s p h) ≫
      (b : HamHom _ B').v p.castSucc = (b : HamHom _ B').v p.succ ≫ B'.G.map (bwdGen s p h) at hb
    rw [mkPre_map_bwd] at hb
    unfold cbL at hb
    rw [vbOf_ne hs hl b (Fin.castSucc_ne_last p), vbOf_ne hs hl b (succ_ne_last_of_bwd hs hl h)]
    exact sq_unconj _ _ _ _ hb

lemma vbOf_src (b : covL hs hl u B ⟶ B') :
    vbOf hs hl b (toV 0) = eqToHom (B.src.trans B'.src.symm) := by
  unfold vbOf
  split_ifs with ha
  · exact absurd ha (zero_ne_last hs)
  have := (b : HamHom _ B').src
  rw [this]; exact eqToHom_trans _ _

lemma vbOf_tgt (b : covL hs hl u B ⟶ B') :
    vbOf hs hl b (toV (Fin.last s.n)) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm :=
  vbOf_last hs hl b

lemma toCovL_vbOf (b : covL hs hl u B ⟶ B') (hu : W u) :
    toCovL hs hl (vbOf hs hl b) (vbOf_mem hs hl b hu) (vbOf_nat hs hl b) (vbOf_src hs hl b)
      (vbOf_tgt hs hl b) = b := by
  apply hom_ext; intro i
  change vbTo (vbOf hs hl b) i = _
  unfold vbTo
  split_ifs with hi
  · obtain rfl : i = Fin.last s.n := hi
    rw [show (b : HamHom _ B').v (Fin.last s.n) = _ from (b : HamHom _ B').tgt]; rfl
  · rw [vbOf_ne hs hl b hi]; exact eqToHom_eqToHom_comp _ _ _

include tb in
lemma vbOf_toCovL (a : Vtx s) :
    vbOf hs hl (toCovL hs hl vb mb nb sb tb) a = vb a := by
  unfold vbOf
  split_ifs with ha
  · obtain rfl : a = Fin.last s.n := ha
    exact (tb.trans rfl).symm
  · change _ ≫ vbTo vb a = _
    rw [vbTo_ne vb ha]; exact eqToHom_eqToHom_comp _ _ _

end LeftCov


/-! ### Left side, last sign `-`: data over `u` versus arrows `B ⟶ P(u) B'` -/

omit [W.IsMultiplicative] in
lemma sq_conj_r {P Q Q' Q₀ P' P₁ : C} {F : P ⟶ Q} {G : Q ⟶ Q'} {H : P ⟶ P'}
    {F' : P' ⟶ Q'} (h : F ≫ G = H ≫ F') (c : Q' = Q₀) (d : P' = P₁) (e : P₁ = P') (f : Q' = Q₀) :
    F ≫ (G ≫ eqToHom c) = (H ≫ eqToHom d) ≫ (eqToHom e ≫ F' ≫ eqToHom f) := by
  subst c d; simpa using h

omit [W.IsMultiplicative] in
lemma sq_conj_r_last {P Q Q' Q₀ P₁ Z Z' R : C} {F : P ⟶ Q} {G : Q ⟶ Q'} {F' : R ⟶ Q'}
    {u : Z ⟶ Z'} (q₁ : P = Z) (q₂ : Z' = R)
    (h : F ≫ G = (eqToHom q₁ ≫ u ≫ eqToHom q₂) ≫ F') (c : Q' = Q₀) (d : P = P₁) (a : P₁ = Z)
    (b : Q' = Q₀) :
    F ≫ (G ≫ eqToHom c) = eqToHom d ≫ (eqToHom a ≫ (u ≫ eqToHom q₂ ≫ F') ≫ eqToHom b) := by
  subst q₁ q₂ c d; simpa using h

omit [W.IsMultiplicative] in
lemma sq_unconj_r {P Q Q' Q₀ P' P₁ : C} {F : P ⟶ Q} {G : Q ⟶ Q₀} {H : P ⟶ P₁}
    {F' : P' ⟶ Q'} (c : Q₀ = Q') (d : P₁ = P') (e : P₁ = P') (f : Q' = Q₀)
    (h : F ≫ G = H ≫ (eqToHom e ≫ F' ≫ eqToHom f)) :
    F ≫ (G ≫ eqToHom c) = (H ≫ eqToHom d) ≫ F' := by
  subst c d; simpa using h

omit [W.IsMultiplicative] in
lemma sq_unconj_r_last {P Q Q' Q₀ P₁ Z Z' R : C} {F : P ⟶ Q} {G : Q ⟶ Q₀} {F' : R ⟶ Q'}
    {u : Z ⟶ Z'} (q₁ : P = Z) (q₂ : Z' = R) (c : Q₀ = Q') (d : P = P₁) (a : P₁ = Z)
    (b : Q' = Q₀)
    (h : F ≫ G = eqToHom d ≫ (eqToHom a ≫ (u ≫ eqToHom q₂ ≫ F') ≫ eqToHom b)) :
    F ≫ (G ≫ eqToHom c) = (eqToHom q₁ ≫ u ≫ eqToHom q₂) ≫ F' := by
  subst q₁ q₂ c d; simpa using h

omit [W.IsMultiplicative] in
lemma heq_conj5 {P Q Q₁ Q₂ Q₃ R R₁ : C} (X : P ⟶ Q) (Y : Q₂ ⟶ R) (a : Q = Q₁) (b : Q₁ = Q₂)
    (c : R = R₁) (d : R₁ = Q₃) (hQ : Q = Q₂) :
    HEq ((X ≫ eqToHom a) ≫ (eqToHom b ≫ (Y ≫ eqToHom c) ≫ eqToHom d)) (X ≫ eqToHom hQ ≫ Y) := by
  cases a; cases b; cases c; cases d; simp

section LeftContra

variable {s : SWord} (hs : 0 < s.n) (hl : s.s (lp hs) = false) {x z z' : C}

/-- The vertical maps of `B ⟶ P(u) B'` from data over `u`. -/
def vbToC {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    (i : Vtx s) : B.G.obj i ⟶ obL B' z i :=
  if hi : (show Fin (s.n + 1) from i) = Fin.last s.n then
    eqToHom (by rw [show i = Fin.last s.n from hi, obL_last]; exact B.tgt)
  else vb i ≫ eqToHom (obL_ne B' z hi).symm

lemma vbToC_ne {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    {i : Fin (s.n + 1)} (hi : i ≠ Fin.last s.n) :
    vbToC vb i = vb i ≫ eqToHom (obL_ne B' z hi).symm := by
  unfold vbToC; rw [dite_eq_right hi]

lemma vbToC_lp {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) :
    vbToC vb (lp hs).succ = eqToHom (by rw [lp_succ hs, obL_last]; exact B.tgt) := by
  unfold vbToC; rw [dite_eq_left (lp_succ hs)]

lemma vbToC_last {B : Ham W s x z} {B' : Ham W s x z'} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) :
    vbToC vb (Fin.last s.n) = eqToHom (by rw [obL_last]; exact B.tgt) := by
  unfold vbToC; rw [dite_eq_left rfl]

variable {B : Ham W s x z} {B' : Ham W s x z'} {u : z ⟶ z'} (hu : W u)
  (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a) (mb : ∀ a, W (vb a))
  (nb : ∀ {i j : Vtx s} (e : i ⟶ j), B.G.map e ≫ vb j = vb i ≫ B'.G.map e)
  (sb : vb (toV 0) = eqToHom (B.src.trans B'.src.symm))
  (tb : vb (toV (Fin.last s.n)) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm)

include mb nb sb tb in
/-- **Data over `u` give an arrow `B ⟶ P(u) B'`.** -/
def toContraL : B ⟶ contraL hs hl u hu B' where
  v i := vbToC vb i
  mem i := by
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vbToC_last]; exact eqToHom_mem _
    · rw [vbToC_ne vb hi]; exact W.comp_mem _ _ (mb i) (eqToHom_mem _)
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change B.G.map (fwdGen s p h) ≫ vbToC vb p.succ =
        vbToC vb p.castSucc ≫ (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (fwdGen s p h)
      rw [mkPre_map_fwd, vbToC_ne vb (Fin.castSucc_ne_last p),
        vbToC_ne vb (succ_ne_last_of_fwd hs hl h)]
      exact sq_conj_r (nb (fwdGen s p h)) _ _ _ _
    · change B.G.map (bwdGen s p h) ≫ vbToC vb p.castSucc =
        vbToC vb p.succ ≫ (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (bwdGen s p h)
      rw [mkPre_map_bwd, vbToC_ne vb (Fin.castSucc_ne_last p)]
      by_cases hp : p = lp hs
      · subst hp
        rw [cbM_lp, vbToC_lp]
        refine sq_conj_r_last (tgt_lp hs B) (tgt_lp hs B').symm ?_ _ _ _ _
        have := nb (bwdGen s (lp hs) h)
        rw [vb_lp hs vb tb] at this
        simpa only [Category.assoc] using this
      · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
        rw [cbM_ne hs u B' h hp, vbToC_ne vb hp']
        exact sq_conj_r (nb (bwdGen s p h)) _ _ _ _
  src := by
    change vbToC vb (0 : Fin (s.n + 1)) = _
    rw [vbToC_ne vb (zero_ne_last hs)]
    change vb (toV 0) ≫ _ = _
    rw [sb]; exact eqToHom_trans _ _
  tgt := by
    change vbToC vb (Fin.last s.n) = _
    rw [vbToC_last]; rfl

/-- The data over `u` of an arrow `B ⟶ P(u) B'`. -/
def vbOfC (a : B ⟶ contraL hs hl u hu B') (i : Vtx s) : B.G.obj i ⟶ B'.G.obj i :=
  if hi : (show Fin (s.n + 1) from i) = Fin.last s.n then
    eqToHom (by rw [show i = Fin.last s.n from hi]; exact B.tgt) ≫ u ≫
      eqToHom (by rw [show i = Fin.last s.n from hi]; exact B'.tgt.symm)
  else (a : HamHom B _).v i ≫ eqToHom (obL_ne B' z hi)

lemma vbOfC_ne (a : B ⟶ contraL hs hl u hu B') {i : Fin (s.n + 1)} (hi : i ≠ Fin.last s.n) :
    vbOfC hs hl hu a i = (a : HamHom B _).v i ≫ eqToHom (obL_ne B' z hi) := by
  unfold vbOfC; rw [dite_eq_right hi]

lemma vbOfC_last (a : B ⟶ contraL hs hl u hu B') :
    vbOfC hs hl hu a (Fin.last s.n) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm := by
  unfold vbOfC; rw [dite_eq_left rfl]; rfl

lemma vbOfC_lp (a : B ⟶ contraL hs hl u hu B') :
    vbOfC hs hl hu a (lp hs).succ = eqToHom (tgt_lp hs B) ≫ u ≫ eqToHom (tgt_lp hs B').symm := by
  unfold vbOfC; rw [dite_eq_left (lp_succ hs)]

lemma a_lp (a : B ⟶ contraL hs hl u hu B') :
    (a : HamHom B _).v (lp hs).succ =
      eqToHom (by rw [lp_succ hs]; exact B.tgt.trans (obL_last B' z).symm) := by
  have e := v_congr a (i := (lp hs).succ) (i' := toV (Fin.last s.n)) (lp_succ hs)
  rw [a.tgt] at e
  rw [e]; exact eqToHom3 _ _ _ _

lemma vbOfC_mem (a : B ⟶ contraL hs hl u hu B') (i : Vtx s) : W (vbOfC hs hl hu a i) := by
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · rw [show i = Fin.last s.n from hi, vbOfC_last]
    exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ hu (eqToHom_mem _))
  · rw [vbOfC_ne hs hl hu a hi]; exact W.comp_mem _ _ ((a : HamHom B _).mem i) (eqToHom_mem _)

lemma vbOfC_nat (a : B ⟶ contraL hs hl u hu B') {i j : Vtx s} (e : i ⟶ j) :
    B.G.map e ≫ vbOfC hs hl hu a j = vbOfC hs hl hu a i ≫ B'.G.map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change B.G.map (fwdGen s p h) ≫ vbOfC hs hl hu a p.succ =
      vbOfC hs hl hu a p.castSucc ≫ B'.G.map (fwdGen s p h)
    have ha := (a : HamHom B _).nat (fwdGen s p h)
    change B.G.map (fwdGen s p h) ≫ (a : HamHom B _).v p.succ = (a : HamHom B _).v p.castSucc ≫
      (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (fwdGen s p h) at ha
    rw [mkPre_map_fwd] at ha
    unfold cfM at ha
    rw [vbOfC_ne hs hl hu a (Fin.castSucc_ne_last p), vbOfC_ne hs hl hu a (succ_ne_last_of_fwd hs hl h)]
    exact sq_unconj_r _ _ _ _ ha
  · change B.G.map (bwdGen s p h) ≫ vbOfC hs hl hu a p.castSucc =
      vbOfC hs hl hu a p.succ ≫ B'.G.map (bwdGen s p h)
    have ha := (a : HamHom B _).nat (bwdGen s p h)
    change B.G.map (bwdGen s p h) ≫ (a : HamHom B _).v p.castSucc = (a : HamHom B _).v p.succ ≫
      (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (bwdGen s p h) at ha
    rw [mkPre_map_bwd] at ha
    rw [vbOfC_ne hs hl hu a (Fin.castSucc_ne_last p)]
    by_cases hp : p = lp hs
    · subst hp
      rw [cbM_lp, a_lp] at ha
      rw [vbOfC_lp]
      exact sq_unconj_r_last (tgt_lp hs B) (tgt_lp hs B').symm _ _ _ _ ha
    · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
      rw [cbM_ne hs u B' h hp] at ha
      rw [vbOfC_ne hs hl hu a hp']
      exact sq_unconj_r _ _ _ _ ha

lemma vbOfC_src (a : B ⟶ contraL hs hl u hu B') :
    vbOfC hs hl hu a (toV 0) = eqToHom (B.src.trans B'.src.symm) := by
  unfold vbOfC
  split_ifs with ha
  · exact absurd ha (zero_ne_last hs)
  have := (a : HamHom B _).src
  rw [this]; exact eqToHom_trans _ _

lemma vbOfC_tgt (a : B ⟶ contraL hs hl u hu B') :
    vbOfC hs hl hu a (toV (Fin.last s.n)) = eqToHom B.tgt ≫ u ≫ eqToHom B'.tgt.symm :=
  vbOfC_last hs hl hu a

lemma toContraL_vbOfC (a : B ⟶ contraL hs hl u hu B') :
    toContraL hs hl hu (vbOfC hs hl hu a) (vbOfC_mem hs hl hu a) (vbOfC_nat hs hl hu a)
      (vbOfC_src hs hl hu a) (vbOfC_tgt hs hl hu a) = a := by
  apply hom_ext; intro i
  change vbToC (vbOfC hs hl hu a) i = _
  unfold vbToC
  split_ifs with hi
  · obtain rfl : i = Fin.last s.n := hi
    rw [show (a : HamHom B _).v (Fin.last s.n) = _ from (a : HamHom B _).tgt]; rfl
  · rw [vbOfC_ne hs hl hu a hi]; exact comp_eqToHom_eqToHom' _ _ _

include tb in
lemma vbOfC_toContraL (i : Vtx s) :
    vbOfC hs hl hu (toContraL hs hl hu vb mb nb sb tb) i = vb i := by
  unfold vbOfC
  split_ifs with hi
  · obtain rfl : i = Fin.last s.n := hi
    exact (tb.trans rfl).symm
  · change vbToC vb i ≫ _ = _
    rw [vbToC_ne vb hi]; exact comp_eqToHom_eqToHom' _ _ _

end LeftContra

section LeftContraCompat

variable {s : SWord} (hs : 0 < s.n) (hl : s.s (lp hs) = false) {x z z' z'' : C}

lemma toContraL_id (B : Ham W s x z) (mb nb sb tb) :
    HEq (toContraL hs hl (u := 𝟙 z) (W.id_mem z) (B := B) (B' := B) (fun a => 𝟙 _) mb nb sb tb)
      (𝟙 B) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraL_id hs hl B)) _ _ fun i => ?_
  change HEq (vbToC (fun a => 𝟙 _) i) (𝟙 _)
  unfold vbToC
  split_ifs with hi
  · obtain rfl : i = Fin.last s.n := hi
    exact eqToHom_heq_id _ rfl
  · simpa using heq_comp_eqToHom (𝟙 _) (obL_ne B z hi).symm

lemma toContraL_comp {B : Ham W s x z} {B' : Ham W s x z'} {B'' : Ham W s x z''}
    {u : z ⟶ z'} {u' : z' ⟶ z''} (hu : W u) (hu' : W u') (huu' : W (u ≫ u'))
    (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    (vb' : ∀ a : Vtx s, B'.G.obj a ⟶ B''.G.obj a) (mb nb sb tb mb' nb' sb' tb' mb'' nb'' sb''
      tb'') :
    HEq (toContraL hs hl (u := u ≫ u') huu' (fun a => vb a ≫ vb' a) mb'' nb'' sb'' tb'')
      (toContraL hs hl (u := u) hu vb mb nb sb tb ≫
        contraLMap hs hl u hu (toContraL hs hl (u := u') hu' vb' mb' nb' sb' tb')) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraL_comp hs hl u hu u' hu' B'')) _ _
    fun i => ?_
  change HEq (vbToC (fun a => vb a ≫ vb' a) i)
    (vbToC vb i ≫ vL (toContraL hs hl (u := u') hu' vb' mb' nb' sb' tb') i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vbToC_last, vL_lastE, vbToC_last]
    exact heq_eqToHom_comp_eqToHom _ _ _ rfl ((obL_last _ _).trans (obL_last _ _).symm)
  · rw [vbToC_ne _ hi, vL_ne _ hi, vbToC_ne _ hi]
    change HEq _ (_ ≫ (eqToHom _ ≫ vbToC vb' i ≫ eqToHom _))
    rw [vbToC_ne _ hi]
    refine (heq_comp_eqToHom _ _).trans (HEq.trans ?_
      (heq_conj5 _ _ _ _ _ _ rfl).symm)
    simp

end LeftContraCompat


/-! ### Right side, first sign `+`: data over `u` versus arrows `A ⟶ Q(u) A'` -/

section RightContra

variable {t : SWord} (ht : 0 < t.n) (hl : t.s (fp ht) = true) {y z z' : C}

/-- The vertical maps of `A ⟶ Q(u) A'` from data over `u`. -/
def vaToC {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    (i : Vtx t) : A.G.obj i ⟶ obF A' z i :=
  if hi : (show Fin (t.n + 1) from i) = 0 then
    eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero]; exact A.src)
  else va i ≫ eqToHom (obF_ne A' z hi).symm

omit [W.IsMultiplicative] in
lemma vaToC_ne {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    {i : Fin (t.n + 1)} (hi : i ≠ 0) :
    vaToC va i = va i ≫ eqToHom (obF_ne A' z hi).symm := by
  unfold vaToC; rw [dite_eq_right hi]

omit [W.IsMultiplicative] in
lemma vaToC_fp {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) :
    vaToC va (fp ht).castSucc = eqToHom (by rw [fp_castSucc ht, obF_zero]; exact A.src) := by
  unfold vaToC; rw [dite_eq_left (fp_castSucc ht)]

omit [W.IsMultiplicative] in
lemma vaToC_zero {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) :
    vaToC va (0 : Fin (t.n + 1)) = eqToHom (by rw [obF_zero]; exact A.src) := by
  unfold vaToC; rw [dite_eq_left rfl]

variable {A : Ham W t z y} {A' : Ham W t z' y} {u : z ⟶ z'}
  (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) (ma : ∀ b, W (va b))
  (na : ∀ {i j : Vtx t} (e : i ⟶ j), A.G.map e ≫ va j = va i ≫ A'.G.map e)
  (sa : va (toV 0) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm)
  (ta : va (toV (Fin.last t.n)) = eqToHom (A.tgt.trans A'.tgt.symm))

omit [W.IsMultiplicative] in
include sa in
lemma va_fp : va (fp ht).castSucc =
    eqToHom (src_fp ht A) ≫ u ≫ eqToHom (src_fp ht A').symm := by
  have : ∀ {i i' : Vtx t} (h : i = i'), va i = eqToHom (congrArg A.G.obj h) ≫ va i' ≫
      eqToHom (congrArg A'.G.obj h.symm) := fun h => by subst h; simp
  rw [this (show ((fp ht).castSucc : Vtx t) = toV (0 : Fin (t.n + 1)) from fp_castSucc ht), sa]
  simp

include ma na sa ta in
/-- **Data over `u` give an arrow `A ⟶ Q(u) A'`.** -/
def toContraF : A ⟶ contraF ht hl u A' where
  v i := vaToC va i
  mem i := by
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vaToC_zero]; exact eqToHom_mem _
    · rw [vaToC_ne va hi]; exact W.comp_mem _ _ (ma i) (eqToHom_mem _)
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change A.G.map (fwdGen t p h) ≫ vaToC va p.succ =
        vaToC va p.castSucc ≫ (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (fwdGen t p h)
      rw [mkPre_map_fwd, vaToC_ne va (Fin.succ_ne_zero p)]
      by_cases hp : p = fp ht
      · subst hp
        rw [cfR_fp, vaToC_fp]
        refine sq_conj_r_last (src_fp ht A) (src_fp ht A').symm ?_ _ _ _ _
        have := na (fwdGen t (fp ht) h)
        rw [va_fp ht va sa] at this
        simpa only [Category.assoc] using this
      · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
        rw [cfR_ne ht u A' h hp, vaToC_ne va hp']
        exact sq_conj_r (na (fwdGen t p h)) _ _ _ _
    · change A.G.map (bwdGen t p h) ≫ vaToC va p.castSucc =
        vaToC va p.succ ≫ (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (bwdGen t p h)
      rw [mkPre_map_bwd, vaToC_ne va (Fin.succ_ne_zero p),
        vaToC_ne va (castSucc_ne_zero_of_bwd ht hl h)]
      exact sq_conj_r (na (bwdGen t p h)) _ _ _ _
  src := by
    change vaToC va (0 : Fin (t.n + 1)) = _
    rw [vaToC_zero]; rfl
  tgt := by
    change vaToC va (Fin.last t.n) = _
    rw [vaToC_ne va (last_ne_zero ht)]
    change va (toV (Fin.last t.n)) ≫ _ = _
    rw [ta]; exact eqToHom_trans _ _

/-- The data over `u` of an arrow `A ⟶ Q(u) A'`. -/
def vaOfC (a : A ⟶ contraF ht hl u A') (i : Vtx t) : A.G.obj i ⟶ A'.G.obj i :=
  if hi : (show Fin (t.n + 1) from i) = 0 then
    eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi]; exact A.src) ≫ u ≫
      eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi]; exact A'.src.symm)
  else (a : HamHom A _).v i ≫ eqToHom (obF_ne A' z hi)

lemma vaOfC_ne (a : A ⟶ contraF ht hl u A') {i : Fin (t.n + 1)} (hi : i ≠ 0) :
    vaOfC ht hl a i = (a : HamHom A _).v i ≫ eqToHom (obF_ne A' z hi) := by
  unfold vaOfC; rw [dite_eq_right hi]

lemma vaOfC_zero (a : A ⟶ contraF ht hl u A') :
    vaOfC ht hl a (0 : Fin (t.n + 1)) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm := by
  unfold vaOfC; rw [dite_eq_left rfl]; rfl

lemma vaOfC_fp (a : A ⟶ contraF ht hl u A') :
    vaOfC ht hl a (fp ht).castSucc = eqToHom (src_fp ht A) ≫ u ≫ eqToHom (src_fp ht A').symm := by
  unfold vaOfC; rw [dite_eq_left (fp_castSucc ht)]

lemma a_fp (a : A ⟶ contraF ht hl u A') :
    (a : HamHom A _).v (fp ht).castSucc =
      eqToHom (by rw [fp_castSucc ht]; exact A.src.trans (obF_zero A' z).symm) := by
  have e := v_congr a (i := (fp ht).castSucc) (i' := toV (0 : Fin (t.n + 1))) (fp_castSucc ht)
  rw [a.src] at e
  rw [e]; exact eqToHom3 _ _ _ _

lemma vaOfC_mem (a : A ⟶ contraF ht hl u A') (hu : W u) (i : Vtx t) : W (vaOfC ht hl a i) := by
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · rw [show i = (0 : Fin (t.n + 1)) from hi, vaOfC_zero]
    exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ hu (eqToHom_mem _))
  · rw [vaOfC_ne ht hl a hi]; exact W.comp_mem _ _ ((a : HamHom A _).mem i) (eqToHom_mem _)

lemma vaOfC_nat (a : A ⟶ contraF ht hl u A') {i j : Vtx t} (e : i ⟶ j) :
    A.G.map e ≫ vaOfC ht hl a j = vaOfC ht hl a i ≫ A'.G.map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change A.G.map (fwdGen t p h) ≫ vaOfC ht hl a p.succ =
      vaOfC ht hl a p.castSucc ≫ A'.G.map (fwdGen t p h)
    have ha := (a : HamHom A _).nat (fwdGen t p h)
    change A.G.map (fwdGen t p h) ≫ (a : HamHom A _).v p.succ = (a : HamHom A _).v p.castSucc ≫
      (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (fwdGen t p h) at ha
    rw [mkPre_map_fwd] at ha
    rw [vaOfC_ne ht hl a (Fin.succ_ne_zero p)]
    by_cases hp : p = fp ht
    · subst hp
      rw [cfR_fp, a_fp] at ha
      rw [vaOfC_fp]
      exact sq_unconj_r_last (src_fp ht A) (src_fp ht A').symm _ _ _ _ ha
    · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
      rw [cfR_ne ht u A' h hp] at ha
      rw [vaOfC_ne ht hl a hp']
      exact sq_unconj_r _ _ _ _ ha
  · change A.G.map (bwdGen t p h) ≫ vaOfC ht hl a p.castSucc =
      vaOfC ht hl a p.succ ≫ A'.G.map (bwdGen t p h)
    have ha := (a : HamHom A _).nat (bwdGen t p h)
    change A.G.map (bwdGen t p h) ≫ (a : HamHom A _).v p.castSucc = (a : HamHom A _).v p.succ ≫
      (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (bwdGen t p h) at ha
    rw [mkPre_map_bwd] at ha
    unfold cbR at ha
    rw [vaOfC_ne ht hl a (Fin.succ_ne_zero p), vaOfC_ne ht hl a (castSucc_ne_zero_of_bwd ht hl h)]
    exact sq_unconj_r _ _ _ _ ha

lemma vaOfC_src (a : A ⟶ contraF ht hl u A') :
    vaOfC ht hl a (toV 0) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm :=
  vaOfC_zero ht hl a

lemma vaOfC_tgt (a : A ⟶ contraF ht hl u A') :
    vaOfC ht hl a (toV (Fin.last t.n)) = eqToHom (A.tgt.trans A'.tgt.symm) := by
  unfold vaOfC
  split_ifs with ha
  · exact absurd ha (last_ne_zero ht)
  have := (a : HamHom A _).tgt
  rw [this]; exact eqToHom_trans _ _

lemma toContraF_vaOfC (a : A ⟶ contraF ht hl u A') (hu : W u) :
    toContraF ht hl (vaOfC ht hl a) (vaOfC_mem ht hl a hu) (vaOfC_nat ht hl a)
      (vaOfC_src ht hl a) (vaOfC_tgt ht hl a) = a := by
  apply hom_ext; intro i
  change vaToC (vaOfC ht hl a) i = _
  unfold vaToC
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [show (a : HamHom A _).v (0 : Fin (t.n + 1)) = _ from (a : HamHom A _).src]; rfl
  · rw [vaOfC_ne ht hl a hi]; exact comp_eqToHom_eqToHom' _ _ _

include sa in
lemma vaOfC_toContraF (i : Vtx t) :
    vaOfC ht hl (toContraF ht hl va ma na sa ta) i = va i := by
  unfold vaOfC
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact (sa.trans rfl).symm
  · change vaToC va i ≫ _ = _
    rw [vaToC_ne va hi]; exact comp_eqToHom_eqToHom' _ _ _

end RightContra

section RightContraCompat

variable {t : SWord} (ht : 0 < t.n) (hl : t.s (fp ht) = true) {y z z' z'' : C}

lemma toContraF_id (A : Ham W t z y) (ma na sa ta) :
    HEq (toContraF ht hl (u := 𝟙 z) (A := A) (A' := A) (fun b => 𝟙 _) ma na sa ta) (𝟙 A) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraF_id ht hl A)) _ _ fun i => ?_
  change HEq (vaToC (fun b => 𝟙 _) i) (𝟙 _)
  unfold vaToC
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact eqToHom_heq_id _ rfl
  · simpa using heq_comp_eqToHom (𝟙 _) (obF_ne A z hi).symm

lemma toContraF_comp {A : Ham W t z y} {A' : Ham W t z' y} {A'' : Ham W t z'' y}
    {u : z ⟶ z'} {u' : z' ⟶ z''} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    (va' : ∀ b : Vtx t, A'.G.obj b ⟶ A''.G.obj b) (ma na sa ta ma' na' sa' ta' ma'' na'' sa''
      ta'') :
    HEq (toContraF ht hl (u := u ≫ u') (fun b => va b ≫ va' b) ma'' na'' sa'' ta'')
      (toContraF ht hl (u := u) va ma na sa ta ≫
        contraFMap ht hl u (toContraF ht hl (u := u') va' ma' na' sa' ta')) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraF_comp ht hl u u' A'')) _ _
    fun i => ?_
  change HEq (vaToC (fun b => va b ≫ va' b) i)
    (vaToC va i ≫ vF (toContraF ht hl (u := u') va' ma' na' sa' ta') i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vaToC_zero, vF_zeroE, vaToC_zero]
    exact heq_eqToHom_comp_eqToHom _ _ _ rfl ((obF_zero _ _).trans (obF_zero _ _).symm)
  · rw [vaToC_ne _ hi, vF_ne _ hi, vaToC_ne _ hi]
    change HEq _ (_ ≫ (eqToHom _ ≫ vaToC va' i ≫ eqToHom _))
    rw [vaToC_ne _ hi]
    refine (heq_comp_eqToHom _ _).trans (HEq.trans ?_
      (heq_conj5 _ _ _ _ _ _ rfl).symm)
    simp

end RightContraCompat


/-! ### Right side, first sign `-`: data over `u` versus arrows `Q(u) A ⟶ A'` -/

section RightCov

variable {t : SWord} (ht : 0 < t.n) (hl : t.s (fp ht) = false) {y z z' : C}

/-- The vertical maps of `Q(u) A ⟶ A'` from data over `u`. -/
def vaTo {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    (i : Vtx t) : obF A z' i ⟶ A'.G.obj i :=
  if hi : (show Fin (t.n + 1) from i) = 0 then
    eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero]; exact A'.src.symm)
  else eqToHom (obF_ne A z' hi) ≫ va i

omit [W.IsMultiplicative] in
lemma vaTo_ne {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    {i : Fin (t.n + 1)} (hi : i ≠ 0) :
    vaTo va i = eqToHom (obF_ne A z' hi) ≫ va i := by
  unfold vaTo; rw [dite_eq_right hi]

omit [W.IsMultiplicative] in
lemma vaTo_fp {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) :
    vaTo va (fp ht).castSucc = eqToHom (by rw [fp_castSucc ht, obF_zero]; exact A'.src.symm) := by
  unfold vaTo; rw [dite_eq_left (fp_castSucc ht)]

omit [W.IsMultiplicative] in
lemma vaTo_zero {A : Ham W t z y} {A' : Ham W t z' y} (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) :
    vaTo va (0 : Fin (t.n + 1)) = eqToHom (by rw [obF_zero]; exact A'.src.symm) := by
  unfold vaTo; rw [dite_eq_left rfl]

variable {A : Ham W t z y} {A' : Ham W t z' y} {u : z ⟶ z'} (hu : W u)
  (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b) (ma : ∀ b, W (va b))
  (na : ∀ {i j : Vtx t} (e : i ⟶ j), A.G.map e ≫ va j = va i ≫ A'.G.map e)
  (sa : va (toV 0) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm)
  (ta : va (toV (Fin.last t.n)) = eqToHom (A.tgt.trans A'.tgt.symm))

include ma na sa ta in
/-- **Data over `u` give an arrow `Q(u) A ⟶ A'`.** -/
def toCovF : covF ht hl u hu A ⟶ A' where
  v i := vaTo va i
  mem i := by
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vaTo_zero]; exact eqToHom_mem _
    · rw [vaTo_ne va hi]; exact W.comp_mem _ _ (eqToHom_mem _) (ma i)
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (fwdGen t p h) ≫ vaTo va p.succ =
        vaTo va p.castSucc ≫ A'.G.map (fwdGen t p h)
      rw [mkPre_map_fwd, vaTo_ne va (Fin.succ_ne_zero p),
        vaTo_ne va (castSucc_ne_zero_of_fwd ht hl h)]
      exact sq_conj_l (na (fwdGen t p h)) _ _ _ _
    · change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (bwdGen t p h) ≫
        vaTo va p.castSucc = vaTo va p.succ ≫ A'.G.map (bwdGen t p h)
      rw [mkPre_map_bwd, vaTo_ne va (Fin.succ_ne_zero p)]
      by_cases hp : p = fp ht
      · subst hp
        rw [cbQ_fp, vaTo_fp]
        refine sq_conj_l_last (src_fp ht A) (src_fp ht A') ?_ _ _ _ _
        have := na (bwdGen t (fp ht) h)
        rwa [va_fp ht va sa] at this
      · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
        rw [cbQ_ne ht u A h hp, vaTo_ne va hp']
        exact sq_conj_l (na (bwdGen t p h)) _ _ _ _
  src := by
    change vaTo va (0 : Fin (t.n + 1)) = _
    rw [vaTo_zero]; rfl
  tgt := by
    change vaTo va (Fin.last t.n) = _
    rw [vaTo_ne va (last_ne_zero ht)]
    change _ ≫ va (toV (Fin.last t.n)) = _
    rw [ta]; exact eqToHom_trans _ _

/-- The data over `u` of an arrow `Q(u) A ⟶ A'`. -/
def vaOf (b : covF ht hl u hu A ⟶ A') (i : Vtx t) : A.G.obj i ⟶ A'.G.obj i :=
  if hi : (show Fin (t.n + 1) from i) = 0 then
    eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi]; exact A.src) ≫ u ≫
      eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi]; exact A'.src.symm)
  else eqToHom (obF_ne A z' hi).symm ≫ (b : HamHom _ A').v i

lemma vaOf_ne (b : covF ht hl u hu A ⟶ A') {i : Fin (t.n + 1)} (hi : i ≠ 0) :
    vaOf ht hl hu b i = eqToHom (obF_ne A z' hi).symm ≫ (b : HamHom _ A').v i := by
  unfold vaOf; rw [dite_eq_right hi]

lemma vaOf_zero (b : covF ht hl u hu A ⟶ A') :
    vaOf ht hl hu b (0 : Fin (t.n + 1)) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm := by
  unfold vaOf; rw [dite_eq_left rfl]; rfl

lemma vaOf_fp (b : covF ht hl u hu A ⟶ A') :
    vaOf ht hl hu b (fp ht).castSucc = eqToHom (src_fp ht A) ≫ u ≫ eqToHom (src_fp ht A').symm := by
  unfold vaOf; rw [dite_eq_left (fp_castSucc ht)]

lemma b_fp (b : covF ht hl u hu A ⟶ A') :
    (b : HamHom _ A').v (fp ht).castSucc =
      eqToHom (by rw [fp_castSucc ht]; exact (obF_zero A z').trans A'.src.symm) := by
  have e := v_congr b (i := (fp ht).castSucc) (i' := toV (0 : Fin (t.n + 1))) (fp_castSucc ht)
  rw [b.src] at e
  rw [e]; exact eqToHom3 _ _ _ _

lemma vaOf_mem (b : covF ht hl u hu A ⟶ A') (i : Vtx t) : W (vaOf ht hl hu b i) := by
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · rw [show i = (0 : Fin (t.n + 1)) from hi, vaOf_zero]
    exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ hu (eqToHom_mem _))
  · rw [vaOf_ne ht hl hu b hi]; exact W.comp_mem _ _ (eqToHom_mem _) ((b : HamHom _ A').mem i)

lemma vaOf_nat (b : covF ht hl u hu A ⟶ A') {i j : Vtx t} (e : i ⟶ j) :
    A.G.map e ≫ vaOf ht hl hu b j = vaOf ht hl hu b i ≫ A'.G.map e := by
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change A.G.map (fwdGen t p h) ≫ vaOf ht hl hu b p.succ =
      vaOf ht hl hu b p.castSucc ≫ A'.G.map (fwdGen t p h)
    have hb := (b : HamHom _ A').nat (fwdGen t p h)
    change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (fwdGen t p h) ≫
      (b : HamHom _ A').v p.succ = (b : HamHom _ A').v p.castSucc ≫ A'.G.map (fwdGen t p h) at hb
    rw [mkPre_map_fwd] at hb
    unfold cfQ at hb
    rw [vaOf_ne ht hl hu b (Fin.succ_ne_zero p), vaOf_ne ht hl hu b (castSucc_ne_zero_of_fwd ht hl h)]
    exact sq_unconj _ _ _ _ hb
  · change A.G.map (bwdGen t p h) ≫ vaOf ht hl hu b p.castSucc =
      vaOf ht hl hu b p.succ ≫ A'.G.map (bwdGen t p h)
    have hb := (b : HamHom _ A').nat (bwdGen t p h)
    change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (bwdGen t p h) ≫
      (b : HamHom _ A').v p.castSucc = (b : HamHom _ A').v p.succ ≫ A'.G.map (bwdGen t p h) at hb
    rw [mkPre_map_bwd] at hb
    rw [vaOf_ne ht hl hu b (Fin.succ_ne_zero p)]
    by_cases hp : p = fp ht
    · subst hp
      rw [cbQ_fp, b_fp] at hb
      rw [vaOf_fp]
      exact sq_unconj_last (src_fp ht A) (src_fp ht A') _ _ _ _ hb
    · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
      rw [cbQ_ne ht u A h hp] at hb
      rw [vaOf_ne ht hl hu b hp']
      exact sq_unconj _ _ _ _ hb

lemma vaOf_src (b : covF ht hl u hu A ⟶ A') :
    vaOf ht hl hu b (toV 0) = eqToHom A.src ≫ u ≫ eqToHom A'.src.symm :=
  vaOf_zero ht hl hu b

lemma vaOf_tgt (b : covF ht hl u hu A ⟶ A') :
    vaOf ht hl hu b (toV (Fin.last t.n)) = eqToHom (A.tgt.trans A'.tgt.symm) := by
  unfold vaOf
  split_ifs with ha
  · exact absurd ha (last_ne_zero ht)
  have := (b : HamHom _ A').tgt
  rw [this]; exact eqToHom_trans _ _

lemma toCovF_vaOf (b : covF ht hl u hu A ⟶ A') :
    toCovF ht hl hu (vaOf ht hl hu b) (vaOf_mem ht hl hu b) (vaOf_nat ht hl hu b)
      (vaOf_src ht hl hu b) (vaOf_tgt ht hl hu b) = b := by
  apply hom_ext; intro i
  change vaTo (vaOf ht hl hu b) i = _
  unfold vaTo
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [show (b : HamHom _ A').v (0 : Fin (t.n + 1)) = _ from (b : HamHom _ A').src]; rfl
  · rw [vaOf_ne ht hl hu b hi]; exact eqToHom_eqToHom_comp _ _ _

include sa in
lemma vaOf_toCovF (i : Vtx t) :
    vaOf ht hl hu (toCovF ht hl hu va ma na sa ta) i = va i := by
  unfold vaOf
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact (sa.trans rfl).symm
  · change _ ≫ vaTo va i = _
    rw [vaTo_ne va hi]; exact eqToHom_eqToHom_comp _ _ _

end RightCov

section RightCovCompat

variable {t : SWord} (ht : 0 < t.n) (hl : t.s (fp ht) = false) {y z z' z'' : C}

lemma toCovF_id (A : Ham W t z y) (ma na sa ta) :
    HEq (toCovF ht hl (u := 𝟙 z) (W.id_mem z) (A := A) (A' := A) (fun b => 𝟙 _) ma na sa ta)
      (𝟙 A) := by
  refine hamHom_hext rfl rfl (heq_of_eq (covF_id ht hl A)) HEq.rfl _ _ fun i => ?_
  change HEq (vaTo (fun b => 𝟙 _) i) (𝟙 _)
  unfold vaTo
  split_ifs with hi
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact eqToHom_heq_id _ ((obF_zero A z).trans A.src.symm)
  · simpa using heq_eqToHom_comp (obF_ne A z hi) (𝟙 _)

lemma toCovF_comp {A : Ham W t z y} {A' : Ham W t z' y} {A'' : Ham W t z'' y}
    {u : z ⟶ z'} {u' : z' ⟶ z''} (hu : W u) (hu' : W u') (huu' : W (u ≫ u'))
    (va : ∀ b : Vtx t, A.G.obj b ⟶ A'.G.obj b)
    (va' : ∀ b : Vtx t, A'.G.obj b ⟶ A''.G.obj b) (ma na sa ta ma' na' sa' ta' ma'' na'' sa''
      ta'') :
    HEq (toCovF ht hl (u := u ≫ u') huu' (fun b => va b ≫ va' b) ma'' na'' sa'' ta'')
      (covFMap ht hl u' hu' (toCovF ht hl (u := u) hu va ma na sa ta) ≫
        toCovF ht hl (u := u') hu' va' ma' na' sa' ta') := by
  refine hamHom_hext rfl rfl (heq_of_eq (covF_comp ht hl u hu u' hu' A)) HEq.rfl _ _ fun i => ?_
  change HEq (vaTo (fun b => va b ≫ va' b) i)
    (vF (toCovF ht hl (u := u) hu va ma na sa ta) i ≫ vaTo va' i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vaTo_zero, vF_zeroE, vaTo_zero]
    exact heq_eqToHom_comp_eqToHom _ _ _ ((obF_zero _ _).trans (obF_zero _ _).symm) rfl
  · rw [vaTo_ne _ hi, vF_ne _ hi, vaTo_ne _ hi]
    change HEq _ ((eqToHom _ ≫ vaTo va i ≫ eqToHom _) ≫ _)
    rw [vaTo_ne _ hi]
    refine (heq_eqToHom_comp _ _).trans (HEq.trans ?_ (heq_conj4 _ _ _ _ _ _ rfl).symm)
    simp

end RightCovCompat

section LeftCovCompat

variable {s : SWord} (hs : 0 < s.n) (hl : s.s (lp hs) = true) {x z z' z'' : C}

lemma toCovL_id (B : Ham W s x z) (mb nb sb tb) :
    HEq (toCovL hs hl (u := 𝟙 z) (B := B) (B' := B) (fun a => 𝟙 _) mb nb sb tb) (𝟙 B) := by
  refine hamHom_hext rfl rfl (heq_of_eq (covL_id hs hl B)) HEq.rfl _ _ fun i => ?_
  change HEq (vbTo (fun a => 𝟙 _) i) (𝟙 _)
  unfold vbTo
  split_ifs with hi
  · obtain rfl : i = Fin.last s.n := hi
    exact eqToHom_heq_id _ ((obL_last B z).trans B.tgt.symm)
  · simpa using heq_eqToHom_comp (obL_ne B z hi) (𝟙 _)

lemma toCovL_comp {B : Ham W s x z} {B' : Ham W s x z'} {B'' : Ham W s x z''}
    {u : z ⟶ z'} {u' : z' ⟶ z''} (vb : ∀ a : Vtx s, B.G.obj a ⟶ B'.G.obj a)
    (vb' : ∀ a : Vtx s, B'.G.obj a ⟶ B''.G.obj a) (mb nb sb tb mb' nb' sb' tb' mb'' nb'' sb''
      tb'') :
    HEq (toCovL hs hl (u := u ≫ u') (fun a => vb a ≫ vb' a) mb'' nb'' sb'' tb'')
      (covLMap hs hl u' (toCovL hs hl (u := u) vb mb nb sb tb) ≫
        toCovL hs hl (u := u') vb' mb' nb' sb' tb') := by
  refine hamHom_hext rfl rfl (heq_of_eq (covL_comp hs hl u u' B)) HEq.rfl _ _ fun i => ?_
  change HEq (vbTo (fun a => vb a ≫ vb' a) i)
    (vL (toCovL hs hl (u := u) vb mb nb sb tb) i ≫ vbTo vb' i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vbTo_last, vL_lastE, vbTo_last]
    exact heq_eqToHom_comp_eqToHom _ _ _ ((obL_last _ _).trans (obL_last _ _).symm) rfl
  · rw [vbTo_ne _ hi, vL_ne _ hi, vbTo_ne _ hi]
    change HEq _ ((eqToHom _ ≫ vbTo vb i ≫ eqToHom _) ≫ _)
    rw [vbTo_ne _ hi]
    refine (heq_eqToHom_comp _ _).trans (HEq.trans ?_ (heq_conj4 _ _ _ _ _ _ rfl).symm)
    simp

end LeftCovCompat


/-! ### The Grothendieck isomorphisms -/

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided in
lemma tw_ext {D : Type*} [Category D] {F : Dᵒᵖ ⥤ Cat.{v, max u v}} {G : D ⥤ Cat.{v, max u v}}
    {X Y : Obj F G} {f g : X ⟶ Y} (hu : Hom.u f = Hom.u g) (ha : HEq (Hom.a f) (Hom.a g))
    (hb : HEq (Hom.b f) (Hom.b g)) : f = g := by
  obtain ⟨fu, fa, fb⟩ := f
  obtain ⟨gu, ga, gb⟩ := g
  dsimp at hu
  subst hu
  cases ha; cases hb
  rfl

omit [W.IsMultiplicative] in
lemma heq_id_eqToHom {A A' : C} (h : A = A') : HEq (𝟙 A) (eqToHom h) := by
  subst h; rfl

omit [W.IsMultiplicative] in
lemma heq_id_eqToHom' {A A' : C} (h : A' = A) : HEq (𝟙 A) (eqToHom h) := by
  subst h; rfl

omit [W.IsMultiplicative] in
lemma heq_comp_comp_eqToHom {A B D D' : C} (f : A ⟶ B) (g : B ⟶ D) (h : D = D') :
    HEq (f ≫ g ≫ eqToHom h) (f ≫ g) := by
  subst h; simp

section PP

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable (W) (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)
  (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = true)

/-- **Case `(+, +)`: `Gr_W(Q, P)`.** -/
abbrev GrPP : Type _ := Obj (Qcontra (W := W) t ht y hlt) (Pcov (W := W) s hs x hls)

/-- `SObj ⥤ Gr_W(Q, P)`. -/
def toGrPP : SObj W s t x y ⥤ GrPP W s t hs ht x y hls hlt where
  obj X := ⟨⟨X.z⟩, X.A, X.B⟩
  map {X Y} f := ⟨⟨(f : SHom X Y).u, f.hu⟩, toContraF ht hlt f.va f.ma f.na f.sa f.ta,
    toCovL hs hls f.vb f.mb f.nb f.sb f.tb⟩
  map_id X := tw_ext rfl
    ((toContraF_id ht hlt X.A (𝟙 X : SHom X X).ma (𝟙 X : SHom X X).na (𝟙 X : SHom X X).sa
      (𝟙 X : SHom X X).ta).trans (heq_id_eqToHom (F_id_obj (F := Qcontra (W := W) t ht y hlt) (⟨X.z⟩ : WCat W) X.A).symm))
    ((toCovL_id hs hls X.B (𝟙 X : SHom X X).mb (𝟙 X : SHom X X).nb (𝟙 X : SHom X X).sb
      (𝟙 X : SHom X X).tb).trans (heq_id_eqToHom' (G_id_obj (G := Pcov (W := W) s hs x hls) (⟨X.z⟩ : WCat W) X.B)))
  map_comp {X Y Z} f g := tw_ext rfl
    ((toContraF_comp ht hlt (f : SHom X Y).va (g : SHom Y Z).va f.ma f.na f.sa f.ta g.ma g.na
      g.sa g.ta (f ≫ g : SHom X Z).ma (f ≫ g : SHom X Z).na (f ≫ g : SHom X Z).sa
      (f ≫ g : SHom X Z).ta).trans (heq_comp_comp_eqToHom _ _ _).symm)
    ((toCovL_comp hs hls (f : SHom X Y).vb (g : SHom Y Z).vb f.mb f.nb f.sb f.tb g.mb g.nb
      g.sb g.tb (f ≫ g : SHom X Z).mb (f ≫ g : SHom X Z).nb (f ≫ g : SHom X Z).sb
      (f ≫ g : SHom X Z).tb).trans (heq_eqToHom_comp _ _).symm)

/-- The inverse on arrows. -/
def fromGrPPMap {Z Z' : GrPP W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (⟨Z.w.obj, Z.B, Z.A⟩ : SObj W s t x y) ⟶ ⟨Z'.w.obj, Z'.B, Z'.A⟩ :=
  { u := φ.u.hom
    hu := φ.u.property
    vb := vbOf hs hls φ.b
    mb := vbOf_mem hs hls φ.b φ.u.property
    nb := vbOf_nat hs hls φ.b
    sb := vbOf_src hs hls φ.b
    tb := vbOf_tgt hs hls φ.b
    va := vaOfC ht hlt φ.a
    ma := vaOfC_mem ht hlt φ.a φ.u.property
    na := vaOfC_nat ht hlt φ.a
    sa := vaOfC_src ht hlt φ.a
    ta := vaOfC_tgt ht hlt φ.a }

lemma toGrPP_fromGrPP {Z Z' : GrPP W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (toGrPP W s t hs ht x y hls hlt).map (fromGrPPMap W s t hs ht x y hls hlt φ) = φ :=
  tw_ext rfl (heq_of_eq (toContraF_vaOfC ht hlt φ.a φ.u.property))
    (heq_of_eq (toCovL_vbOf hs hls φ.b φ.u.property))

lemma fromGrPP_toGrPP {X Y : SObj W s t x y} (f : X ⟶ Y) :
    fromGrPPMap W s t hs ht x y hls hlt ((toGrPP W s t hs ht x y hls hlt).map f) = f :=
  SHom.ext' rfl (fun a => vbOf_toCovL hs hls (f : SHom X Y).vb f.mb f.nb f.sb f.tb a)
    (fun b => vaOfC_toContraF ht hlt (f : SHom X Y).va f.ma f.na f.sa f.ta b)

lemma toGrPP_map_injective {X Y : SObj W s t x y} {f g : X ⟶ Y}
    (h : (toGrPP W s t hs ht x y hls hlt).map f = (toGrPP W s t hs ht x y hls hlt).map g) :
    f = g := by
  rw [← fromGrPP_toGrPP W s t hs ht x y hls hlt f, h, fromGrPP_toGrPP]

/-- `Gr_W(Q, P) ⥤ SObj`. -/
def fromGrPP : GrPP W s t hs ht x y hls hlt ⥤ SObj W s t x y where
  obj Z := ⟨Z.w.obj, Z.B, Z.A⟩
  map φ := fromGrPPMap W s t hs ht x y hls hlt φ
  map_id Z := toGrPP_map_injective W s t hs ht x y hls hlt (by
    rw [toGrPP_fromGrPP, (toGrPP W s t hs ht x y hls hlt).map_id]; rfl)
  map_comp φ ψ := toGrPP_map_injective W s t hs ht x y hls hlt (by
    rw [toGrPP_fromGrPP, (toGrPP W s t hs ht x y hls hlt).map_comp, toGrPP_fromGrPP,
      toGrPP_fromGrPP]; rfl)

theorem toGrPP_comp_fromGrPP :
    toGrPP W s t hs ht x y hls hlt ⋙ fromGrPP W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (fromGrPP_toGrPP W s t hs ht x y hls hlt f)

theorem fromGrPP_comp_toGrPP :
    fromGrPP W s t hs ht x y hls hlt ⋙ toGrPP W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (toGrPP_fromGrPP W s t hs ht x y hls hlt φ)

end PP


section MM

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable (W) (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)
  (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = false)

/-- **Case `(-, -)`: `Gr_W(P, Q)`.** -/
abbrev GrMM : Type _ := Obj (Pcontra (W := W) s hs x hls) (Qcov (W := W) t ht y hlt)

/-- `SObj ⥤ Gr_W(P, Q)`. -/
def toGrMM : SObj W s t x y ⥤ GrMM W s t hs ht x y hls hlt where
  obj X := ⟨⟨X.z⟩, X.B, X.A⟩
  map {X Y} f := ⟨⟨(f : SHom X Y).u, f.hu⟩, toContraL hs hls f.hu f.vb f.mb f.nb f.sb f.tb,
    toCovF ht hlt f.hu f.va f.ma f.na f.sa f.ta⟩
  map_id X := tw_ext rfl
    ((toContraL_id hs hls X.B (𝟙 X : SHom X X).mb (𝟙 X : SHom X X).nb (𝟙 X : SHom X X).sb
      (𝟙 X : SHom X X).tb).trans
      (heq_id_eqToHom (F_id_obj (F := Pcontra (W := W) s hs x hls) (⟨X.z⟩ : WCat W) X.B).symm))
    ((toCovF_id ht hlt X.A (𝟙 X : SHom X X).ma (𝟙 X : SHom X X).na (𝟙 X : SHom X X).sa
      (𝟙 X : SHom X X).ta).trans
      (heq_id_eqToHom' (G_id_obj (G := Qcov (W := W) t ht y hlt) (⟨X.z⟩ : WCat W) X.A)))
  map_comp {X Y Z} f g := tw_ext rfl
    ((toContraL_comp hs hls f.hu g.hu (f ≫ g : SHom X Z).hu (f : SHom X Y).vb (g : SHom Y Z).vb
      f.mb f.nb f.sb f.tb g.mb g.nb g.sb g.tb (f ≫ g : SHom X Z).mb (f ≫ g : SHom X Z).nb
      (f ≫ g : SHom X Z).sb (f ≫ g : SHom X Z).tb).trans (heq_comp_comp_eqToHom _ _ _).symm)
    ((toCovF_comp ht hlt f.hu g.hu (f ≫ g : SHom X Z).hu (f : SHom X Y).va (g : SHom Y Z).va
      f.ma f.na f.sa f.ta g.ma g.na g.sa g.ta (f ≫ g : SHom X Z).ma (f ≫ g : SHom X Z).na
      (f ≫ g : SHom X Z).sa (f ≫ g : SHom X Z).ta).trans (heq_eqToHom_comp _ _).symm)

/-- The inverse on arrows. -/
def fromGrMMMap {Z Z' : GrMM W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (⟨Z.w.obj, Z.A, Z.B⟩ : SObj W s t x y) ⟶ ⟨Z'.w.obj, Z'.A, Z'.B⟩ :=
  { u := φ.u.hom
    hu := φ.u.property
    vb := vbOfC hs hls φ.u.property φ.a
    mb := vbOfC_mem hs hls φ.u.property φ.a
    nb := vbOfC_nat hs hls φ.u.property φ.a
    sb := vbOfC_src hs hls φ.u.property φ.a
    tb := vbOfC_tgt hs hls φ.u.property φ.a
    va := vaOf ht hlt φ.u.property φ.b
    ma := vaOf_mem ht hlt φ.u.property φ.b
    na := vaOf_nat ht hlt φ.u.property φ.b
    sa := vaOf_src ht hlt φ.u.property φ.b
    ta := vaOf_tgt ht hlt φ.u.property φ.b }

lemma toGrMM_fromGrMM {Z Z' : GrMM W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (toGrMM W s t hs ht x y hls hlt).map (fromGrMMMap W s t hs ht x y hls hlt φ) = φ :=
  tw_ext rfl (heq_of_eq (toContraL_vbOfC hs hls φ.u.property φ.a))
    (heq_of_eq (toCovF_vaOf ht hlt φ.u.property φ.b))

lemma fromGrMM_toGrMM {X Y : SObj W s t x y} (f : X ⟶ Y) :
    fromGrMMMap W s t hs ht x y hls hlt ((toGrMM W s t hs ht x y hls hlt).map f) = f :=
  SHom.ext' rfl (fun a => vbOfC_toContraL hs hls f.hu (f : SHom X Y).vb f.mb f.nb f.sb f.tb a)
    (fun b => vaOf_toCovF ht hlt f.hu (f : SHom X Y).va f.ma f.na f.sa f.ta b)

lemma toGrMM_map_injective {X Y : SObj W s t x y} {f g : X ⟶ Y}
    (h : (toGrMM W s t hs ht x y hls hlt).map f = (toGrMM W s t hs ht x y hls hlt).map g) :
    f = g := by
  rw [← fromGrMM_toGrMM W s t hs ht x y hls hlt f, h, fromGrMM_toGrMM]

/-- `Gr_W(P, Q) ⥤ SObj`. -/
def fromGrMM : GrMM W s t hs ht x y hls hlt ⥤ SObj W s t x y where
  obj Z := ⟨Z.w.obj, Z.A, Z.B⟩
  map φ := fromGrMMMap W s t hs ht x y hls hlt φ
  map_id Z := toGrMM_map_injective W s t hs ht x y hls hlt (by
    rw [toGrMM_fromGrMM, (toGrMM W s t hs ht x y hls hlt).map_id]; rfl)
  map_comp φ ψ := toGrMM_map_injective W s t hs ht x y hls hlt (by
    rw [toGrMM_fromGrMM, (toGrMM W s t hs ht x y hls hlt).map_comp, toGrMM_fromGrMM,
      toGrMM_fromGrMM]; rfl)

theorem toGrMM_comp_fromGrMM :
    toGrMM W s t hs ht x y hls hlt ⋙ fromGrMM W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (fromGrMM_toGrMM W s t hs ht x y hls hlt f)

theorem fromGrMM_comp_toGrMM :
    fromGrMM W s t hs ht x y hls hlt ⋙ toGrMM W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (toGrMM_fromGrMM W s t hs ht x y hls hlt φ)

end MM


/-! ### The mixed cases: the terminal category and products -/

/-- The terminal category `*`. -/
structure Pt : Type (max u v) where
  mk ::

instance : Category.{v} Pt.{u, v} where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

lemma prod_hom_heq {D E : Type*} [Category D] [Category E] {X Y X' Y' : D × E} (hX : X = X')
    (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y') (h1 : HEq f.1 g.1) (h2 : HEq f.2 g.2) : HEq f g := by
  subst hX hY; exact heq_of_eq (Prod.ext (eq_of_heq h1) (eq_of_heq h2))

section ProdHEq

variable {D E : Type*} [Category D] [Category E] {X X' Y Y' Z : D × E}

lemma heq_eqToHom_fst (h : X' = X) : HEq (eqToHom h).1 (𝟙 X.1) := by subst h; rfl
lemma heq_eqToHom_snd (h : X' = X) : HEq (eqToHom h).2 (𝟙 X.2) := by subst h; rfl
lemma heq_eqToHom_fst' (h : X = X') : HEq (eqToHom h).1 (𝟙 X.1) := by subst h; rfl
lemma heq_eqToHom_snd' (h : X = X') : HEq (eqToHom h).2 (𝟙 X.2) := by subst h; rfl
lemma heq_eqToHom_comp_fst (h : X' = X) (g : X ⟶ Y) : HEq (eqToHom h ≫ g).1 g.1 := by
  subst h; simp
lemma heq_eqToHom_comp_snd (h : X' = X) (g : X ⟶ Y) : HEq (eqToHom h ≫ g).2 g.2 := by
  subst h; simp
lemma heq_comp_comp_eqToHom_fst (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (h : Z = Y') :
    HEq (g₁ ≫ g₂ ≫ eqToHom h).1 (g₁ ≫ g₂).1 := by subst h; simp
lemma heq_comp_comp_eqToHom_snd (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (h : Z = Y') :
    HEq (g₁ ≫ g₂ ≫ eqToHom h).2 (g₁ ≫ g₂).2 := by subst h; simp

lemma heq_fst_of {A : Type*} {k : A} (h : X' = X) (g : X ⟶ Y) (hk : HEq k g.1) :
    HEq k (eqToHom h ≫ g).1 := hk.trans (heq_eqToHom_comp_fst h g).symm
lemma heq_snd_of {A : Type*} {k : A} (h : X' = X) (g : X ⟶ Y) (hk : HEq k g.2) :
    HEq k (eqToHom h ≫ g).2 := hk.trans (heq_eqToHom_comp_snd h g).symm
lemma heq_fst_of' {A : Type*} {k : A} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (h : Z = Y')
    (hk : HEq k (g₁ ≫ g₂).1) : HEq k (g₁ ≫ g₂ ≫ eqToHom h).1 :=
  hk.trans (heq_comp_comp_eqToHom_fst g₁ g₂ h).symm
lemma heq_snd_of' {A : Type*} {k : A} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (h : Z = Y')
    (hk : HEq k (g₁ ≫ g₂).2) : HEq k (g₁ ≫ g₂ ≫ eqToHom h).2 :=
  hk.trans (heq_comp_comp_eqToHom_snd g₁ g₂ h).symm

end ProdHEq

section PM

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable (W) (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)
  (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false)

/-- `P × Q : W ⥤ Cat` (both covariant). -/
def PQcov : WCat W ⥤ Cat.{v, max u v} where
  obj w := Cat.of ((Pcov (W := W) s hs x hls).obj w × (Qcov (W := W) t ht y hlt).obj w)
  map u := (((Pcov (W := W) s hs x hls).map u).toFunctor.prod
    ((Qcov (W := W) t ht y hlt).map u).toFunctor).toCatHom
  map_id w := by
    rw [(Pcov (W := W) s hs x hls).map_id, (Qcov (W := W) t ht y hlt).map_id]; rfl
  map_comp u u' := by
    rw [(Pcov (W := W) s hs x hls).map_comp, (Qcov (W := W) t ht y hlt).map_comp]; rfl

/-- **Case `(+, -)`: `Gr_W(*, P × Q)`.** -/
abbrev GrPM : Type _ :=
  Obj ((Functor.const (WCat W)ᵒᵖ).obj (Cat.of Pt.{max u v, v})) (PQcov W s t hs ht x y hls hlt)

/-- `SObj ⥤ Gr_W(*, P × Q)`. -/
def toGrPM : SObj W s t x y ⥤ GrPM W s t hs ht x y hls hlt where
  obj X := ⟨⟨X.z⟩, Pt.mk, (X.B, X.A)⟩
  map {X Y} f := ⟨⟨(f : SHom X Y).u, f.hu⟩, PUnit.unit,
    (toCovL hs hls f.vb f.mb f.nb f.sb f.tb, toCovF ht hlt f.hu f.va f.ma f.na f.sa f.ta)⟩
  map_id X := by
    refine tw_ext rfl HEq.rfl (prod_hom_heq rfl rfl _ _ ?_ ?_)
    · exact (toCovL_id hs hls X.B (𝟙 X : SHom X X).mb (𝟙 X : SHom X X).nb (𝟙 X : SHom X X).sb
        (𝟙 X : SHom X X).tb).trans (heq_eqToHom_fst (G_id_obj (G := PQcov W s t hs ht x y hls hlt)
          (⟨X.z⟩ : WCat W) (X.B, X.A))).symm
    · exact (toCovF_id ht hlt X.A (𝟙 X : SHom X X).ma (𝟙 X : SHom X X).na (𝟙 X : SHom X X).sa
        (𝟙 X : SHom X X).ta).trans (heq_eqToHom_snd (G_id_obj (G := PQcov W s t hs ht x y hls hlt)
          (⟨X.z⟩ : WCat W) (X.B, X.A))).symm
  map_comp {X Y Z} f g := by
    refine tw_ext rfl HEq.rfl (prod_hom_heq rfl rfl _ _ ?_ ?_)
    · exact heq_fst_of _ _ (toCovL_comp hs hls (f : SHom X Y).vb (g : SHom Y Z).vb f.mb f.nb
        f.sb f.tb g.mb g.nb g.sb g.tb (f ≫ g : SHom X Z).mb (f ≫ g : SHom X Z).nb
        (f ≫ g : SHom X Z).sb (f ≫ g : SHom X Z).tb)
    · exact heq_snd_of _ _ (toCovF_comp ht hlt f.hu g.hu (f ≫ g : SHom X Z).hu (f : SHom X Y).va
        (g : SHom Y Z).va f.ma f.na f.sa f.ta g.ma g.na g.sa g.ta (f ≫ g : SHom X Z).ma
        (f ≫ g : SHom X Z).na (f ≫ g : SHom X Z).sa (f ≫ g : SHom X Z).ta)

/-- The inverse on arrows. -/
def fromGrPMMap {Z Z' : GrPM W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (⟨Z.w.obj, Z.B.1, Z.B.2⟩ : SObj W s t x y) ⟶ ⟨Z'.w.obj, Z'.B.1, Z'.B.2⟩ :=
  { u := φ.u.hom
    hu := φ.u.property
    vb := vbOf hs hls φ.b.1
    mb := vbOf_mem hs hls φ.b.1 φ.u.property
    nb := vbOf_nat hs hls φ.b.1
    sb := vbOf_src hs hls φ.b.1
    tb := vbOf_tgt hs hls φ.b.1
    va := vaOf ht hlt φ.u.property φ.b.2
    ma := vaOf_mem ht hlt φ.u.property φ.b.2
    na := vaOf_nat ht hlt φ.u.property φ.b.2
    sa := vaOf_src ht hlt φ.u.property φ.b.2
    ta := vaOf_tgt ht hlt φ.u.property φ.b.2 }

lemma toGrPM_fromGrPM {Z Z' : GrPM W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (toGrPM W s t hs ht x y hls hlt).map (fromGrPMMap W s t hs ht x y hls hlt φ) = φ :=
  tw_ext rfl HEq.rfl (prod_hom_heq rfl rfl _ _
    (heq_of_eq (toCovL_vbOf hs hls φ.b.1 φ.u.property))
    (heq_of_eq (toCovF_vaOf ht hlt φ.u.property φ.b.2)))

lemma fromGrPM_toGrPM {X Y : SObj W s t x y} (f : X ⟶ Y) :
    fromGrPMMap W s t hs ht x y hls hlt ((toGrPM W s t hs ht x y hls hlt).map f) = f :=
  SHom.ext' rfl (fun a => vbOf_toCovL hs hls (f : SHom X Y).vb f.mb f.nb f.sb f.tb a)
    (fun b => vaOf_toCovF ht hlt f.hu (f : SHom X Y).va f.ma f.na f.sa f.ta b)

lemma toGrPM_map_injective {X Y : SObj W s t x y} {f g : X ⟶ Y}
    (h : (toGrPM W s t hs ht x y hls hlt).map f = (toGrPM W s t hs ht x y hls hlt).map g) :
    f = g := by
  rw [← fromGrPM_toGrPM W s t hs ht x y hls hlt f, h, fromGrPM_toGrPM]

/-- `Gr_W(*, P × Q) ⥤ SObj`. -/
def fromGrPM : GrPM W s t hs ht x y hls hlt ⥤ SObj W s t x y where
  obj Z := ⟨Z.w.obj, Z.B.1, Z.B.2⟩
  map φ := fromGrPMMap W s t hs ht x y hls hlt φ
  map_id Z := toGrPM_map_injective W s t hs ht x y hls hlt (by
    rw [toGrPM_fromGrPM, (toGrPM W s t hs ht x y hls hlt).map_id]; rfl)
  map_comp φ ψ := toGrPM_map_injective W s t hs ht x y hls hlt (by
    rw [toGrPM_fromGrPM, (toGrPM W s t hs ht x y hls hlt).map_comp, toGrPM_fromGrPM,
      toGrPM_fromGrPM]; rfl)

theorem toGrPM_comp_fromGrPM :
    toGrPM W s t hs ht x y hls hlt ⋙ fromGrPM W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (fromGrPM_toGrPM W s t hs ht x y hls hlt f)

theorem fromGrPM_comp_toGrPM :
    fromGrPM W s t hs ht x y hls hlt ⋙ toGrPM W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (toGrPM_fromGrPM W s t hs ht x y hls hlt φ)

end PM

section MP

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable (W) (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)
  (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true)

/-- `P × Q : Wᵒᵖ ⥤ Cat` (both contravariant). -/
def PQcontra : (WCat W)ᵒᵖ ⥤ Cat.{v, max u v} where
  obj w := Cat.of ((Pcontra (W := W) s hs x hls).obj w × (Qcontra (W := W) t ht y hlt).obj w)
  map u := (((Pcontra (W := W) s hs x hls).map u).toFunctor.prod
    ((Qcontra (W := W) t ht y hlt).map u).toFunctor).toCatHom
  map_id w := by
    rw [(Pcontra (W := W) s hs x hls).map_id, (Qcontra (W := W) t ht y hlt).map_id]; rfl
  map_comp u u' := by
    rw [(Pcontra (W := W) s hs x hls).map_comp, (Qcontra (W := W) t ht y hlt).map_comp]; rfl

/-- **Case `(-, +)`: `Gr_W(P × Q, *)`.** -/
abbrev GrMP : Type _ :=
  Obj (PQcontra W s t hs ht x y hls hlt) ((Functor.const (WCat W)).obj (Cat.of Pt.{max u v, v}))

/-- `SObj ⥤ Gr_W(P × Q, *)`. -/
def toGrMP : SObj W s t x y ⥤ GrMP W s t hs ht x y hls hlt where
  obj X := ⟨⟨X.z⟩, (X.B, X.A), Pt.mk⟩
  map {X Y} f := ⟨⟨(f : SHom X Y).u, f.hu⟩,
    (toContraL hs hls f.hu f.vb f.mb f.nb f.sb f.tb, toContraF ht hlt f.va f.ma f.na f.sa f.ta),
    PUnit.unit⟩
  map_id X := by
    refine tw_ext rfl (prod_hom_heq rfl rfl _ _ ?_ ?_) HEq.rfl
    · exact (toContraL_id hs hls X.B (𝟙 X : SHom X X).mb (𝟙 X : SHom X X).nb
        (𝟙 X : SHom X X).sb (𝟙 X : SHom X X).tb).trans (heq_eqToHom_fst' (F_id_obj
          (F := PQcontra W s t hs ht x y hls hlt) (⟨X.z⟩ : WCat W) (X.B, X.A)).symm).symm
    · exact (toContraF_id ht hlt X.A (𝟙 X : SHom X X).ma (𝟙 X : SHom X X).na
        (𝟙 X : SHom X X).sa (𝟙 X : SHom X X).ta).trans (heq_eqToHom_snd' (F_id_obj
          (F := PQcontra W s t hs ht x y hls hlt) (⟨X.z⟩ : WCat W) (X.B, X.A)).symm).symm
  map_comp {X Y Z} f g := by
    refine tw_ext rfl (prod_hom_heq rfl rfl _ _ ?_ ?_) HEq.rfl
    · exact heq_fst_of' _ _ _ (toContraL_comp hs hls f.hu g.hu (f ≫ g : SHom X Z).hu
        (f : SHom X Y).vb (g : SHom Y Z).vb f.mb f.nb f.sb f.tb g.mb g.nb g.sb g.tb
        (f ≫ g : SHom X Z).mb (f ≫ g : SHom X Z).nb (f ≫ g : SHom X Z).sb (f ≫ g : SHom X Z).tb)
    · exact heq_snd_of' _ _ _ (toContraF_comp ht hlt (f : SHom X Y).va (g : SHom Y Z).va f.ma f.na
        f.sa f.ta g.ma g.na g.sa g.ta (f ≫ g : SHom X Z).ma (f ≫ g : SHom X Z).na
        (f ≫ g : SHom X Z).sa (f ≫ g : SHom X Z).ta)

/-- The inverse on arrows. -/
def fromGrMPMap {Z Z' : GrMP W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (⟨Z.w.obj, Z.A.1, Z.A.2⟩ : SObj W s t x y) ⟶ ⟨Z'.w.obj, Z'.A.1, Z'.A.2⟩ :=
  { u := φ.u.hom
    hu := φ.u.property
    vb := vbOfC hs hls φ.u.property φ.a.1
    mb := vbOfC_mem hs hls φ.u.property φ.a.1
    nb := vbOfC_nat hs hls φ.u.property φ.a.1
    sb := vbOfC_src hs hls φ.u.property φ.a.1
    tb := vbOfC_tgt hs hls φ.u.property φ.a.1
    va := vaOfC ht hlt φ.a.2
    ma := vaOfC_mem ht hlt φ.a.2 φ.u.property
    na := vaOfC_nat ht hlt φ.a.2
    sa := vaOfC_src ht hlt φ.a.2
    ta := vaOfC_tgt ht hlt φ.a.2 }

lemma toGrMP_fromGrMP {Z Z' : GrMP W s t hs ht x y hls hlt} (φ : Z ⟶ Z') :
    (toGrMP W s t hs ht x y hls hlt).map (fromGrMPMap W s t hs ht x y hls hlt φ) = φ :=
  tw_ext rfl (prod_hom_heq rfl rfl _ _
    (heq_of_eq (toContraL_vbOfC hs hls φ.u.property φ.a.1))
    (heq_of_eq (toContraF_vaOfC ht hlt φ.a.2 φ.u.property))) HEq.rfl

lemma fromGrMP_toGrMP {X Y : SObj W s t x y} (f : X ⟶ Y) :
    fromGrMPMap W s t hs ht x y hls hlt ((toGrMP W s t hs ht x y hls hlt).map f) = f :=
  SHom.ext' rfl (fun a => vbOfC_toContraL hs hls f.hu (f : SHom X Y).vb f.mb f.nb f.sb f.tb a)
    (fun b => vaOfC_toContraF ht hlt (f : SHom X Y).va f.ma f.na f.sa f.ta b)

lemma toGrMP_map_injective {X Y : SObj W s t x y} {f g : X ⟶ Y}
    (h : (toGrMP W s t hs ht x y hls hlt).map f = (toGrMP W s t hs ht x y hls hlt).map g) :
    f = g := by
  rw [← fromGrMP_toGrMP W s t hs ht x y hls hlt f, h, fromGrMP_toGrMP]

/-- `Gr_W(P × Q, *) ⥤ SObj`. -/
def fromGrMP : GrMP W s t hs ht x y hls hlt ⥤ SObj W s t x y where
  obj Z := ⟨Z.w.obj, Z.A.1, Z.A.2⟩
  map φ := fromGrMPMap W s t hs ht x y hls hlt φ
  map_id Z := toGrMP_map_injective W s t hs ht x y hls hlt (by
    rw [toGrMP_fromGrMP, (toGrMP W s t hs ht x y hls hlt).map_id]; rfl)
  map_comp φ ψ := toGrMP_map_injective W s t hs ht x y hls hlt (by
    rw [toGrMP_fromGrMP, (toGrMP W s t hs ht x y hls hlt).map_comp, toGrMP_fromGrMP,
      toGrMP_fromGrMP]; rfl)

theorem toGrMP_comp_fromGrMP :
    toGrMP W s t hs ht x y hls hlt ⋙ fromGrMP W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (fromGrMP_toGrMP W s t hs ht x y hls hlt f)

theorem fromGrMP_comp_toGrMP :
    fromGrMP W s t hs ht x y hls hlt ⋙ toGrMP W s t hs ht x y hls hlt = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (toGrMP_fromGrMP W s t hs ht x y hls hlt φ)

end MP


/-! ### `Z_{st}(x, y)` as two-sided Grothendieck constructions -/

section Main

variable (W) (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)

lemma iso_comp {A B D : Type*} [Category A] [Category B] [Category D] (F : A ⥤ B) (G : B ⥤ A)
    (F' : B ⥤ D) (G' : D ⥤ B) (h₁ : F ⋙ G = 𝟭 A) (h₂ : G ⋙ F = 𝟭 B) (h₁' : F' ⋙ G' = 𝟭 B)
    (h₂' : G' ⋙ F' = 𝟭 D) : (F ⋙ F') ⋙ (G' ⋙ G) = 𝟭 A ∧ (G' ⋙ G) ⋙ (F ⋙ F') = 𝟭 D := by
  constructor
  · calc (F ⋙ F') ⋙ (G' ⋙ G) = F ⋙ (F' ⋙ G') ⋙ G := rfl
      _ = 𝟭 A := by rw [h₁']; exact h₁
  · calc (G' ⋙ G) ⋙ (F ⋙ F') = G' ⋙ (G ⋙ F) ⋙ F' := rfl
      _ = 𝟭 D := by rw [h₂]; exact h₂'

/-- **Case `(+, +)`**: `Z_{st}(x, y) ≅ Gr_W(Q, P)`, an
isomorphism of categories. -/
theorem hammock_word_splitting_PP (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = true) :
    (splitF W s t x y ⋙ toGrPP W s t hs ht x y hls hlt) ⋙
        (fromGrPP W s t hs ht x y hls hlt ⋙ glueF W s t x y) = 𝟭 _ ∧
      (fromGrPP W s t hs ht x y hls hlt ⋙ glueF W s t x y) ⋙
        (splitF W s t x y ⋙ toGrPP W s t hs ht x y hls hlt) = 𝟭 _ :=
  iso_comp _ _ _ _ (splitF_comp_glueF) (glueF_comp_splitF)
    (toGrPP_comp_fromGrPP W s t hs ht x y hls hlt) (fromGrPP_comp_toGrPP W s t hs ht x y hls hlt)

/-- **Case `(-, -)`**: `Z_{st}(x, y) ≅ Gr_W(P, Q)`. -/
theorem hammock_word_splitting_MM (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = false) :
    (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hlt) ⋙
        (fromGrMM W s t hs ht x y hls hlt ⋙ glueF W s t x y) = 𝟭 _ ∧
      (fromGrMM W s t hs ht x y hls hlt ⋙ glueF W s t x y) ⋙
        (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hlt) = 𝟭 _ :=
  iso_comp _ _ _ _ (splitF_comp_glueF) (glueF_comp_splitF)
    (toGrMM_comp_fromGrMM W s t hs ht x y hls hlt) (fromGrMM_comp_toGrMM W s t hs ht x y hls hlt)

/-- **Case `(+, -)`**: `Z_{st}(x, y) ≅ Gr_W(*, P × Q)`. -/
theorem hammock_word_splitting_PM (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false) :
    (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hlt) ⋙
        (fromGrPM W s t hs ht x y hls hlt ⋙ glueF W s t x y) = 𝟭 _ ∧
      (fromGrPM W s t hs ht x y hls hlt ⋙ glueF W s t x y) ⋙
        (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hlt) = 𝟭 _ :=
  iso_comp _ _ _ _ (splitF_comp_glueF) (glueF_comp_splitF)
    (toGrPM_comp_fromGrPM W s t hs ht x y hls hlt) (fromGrPM_comp_toGrPM W s t hs ht x y hls hlt)

/-- **Case `(-, +)`**: `Z_{st}(x, y) ≅ Gr_W(P × Q, *)`. -/
theorem hammock_word_splitting_MP (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true) :
    (splitF W s t x y ⋙ toGrMP W s t hs ht x y hls hlt) ⋙
        (fromGrMP W s t hs ht x y hls hlt ⋙ glueF W s t x y) = 𝟭 _ ∧
      (fromGrMP W s t hs ht x y hls hlt ⋙ glueF W s t x y) ⋙
        (splitF W s t x y ⋙ toGrMP W s t hs ht x y hls hlt) = 𝟭 _ :=
  iso_comp _ _ _ _ (splitF_comp_glueF) (glueF_comp_splitF)
    (toGrMP_comp_fromGrMP W s t hs ht x y hls hlt) (fromGrMP_comp_toGrMP W s t hs ht x y hls hlt)

end Main

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr
