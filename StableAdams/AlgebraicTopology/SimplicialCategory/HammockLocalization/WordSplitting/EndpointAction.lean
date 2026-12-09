module

public import Mathlib.CategoryTheory.Widesubcategory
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
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.SplitCategory

@[expose] public section

/-!
# Endpoint actions on hammock categories

For a nonempty signed word `s`,
`P(z) = Z_s(C, W; x, z)` is a strict functor of the endpoint `z ∈ W` — covariant when the last
sign of `s` is `+` (postcompose the final forward column with `u : z → z'`) and contravariant
when it is `-` (precompose the final backward column); dually `Q(z) = Z_t(C, W; z, y)` is
contravariant when the first sign of `t` is `+` and covariant when it is `-`. No inversion of a
marked arrow is used.
-/

open CategoryTheory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### Generic heterogeneous-equality tools -/

omit [W.IsMultiplicative] in
lemma heq_conj_self {P Q P' Q' : C} (f : P ⟶ Q) (a : P' = P) (b : Q = Q') :
    HEq (eqToHom a ≫ f ≫ eqToHom b) f := by
  subst a b; simp

omit [W.IsMultiplicative] in
lemma move_eqToHom {P Q Q' P' R : C} {A : P ⟶ Q} {Y : P ⟶ P'} {A' : P' ⟶ Q'} (hV : Q = Q')
    (h1 : A ≫ eqToHom hV = Y ≫ A') (h : Q = R) (h' : Q' = R) :
    A ≫ eqToHom h = Y ≫ A' ≫ eqToHom h' := by
  subst hV h; simp only [eqToHom_refl, Category.comp_id] at h1 ⊢; exact h1

omit [W.IsMultiplicative] in
lemma eqToHom3 {a b c d : C} (h1 : a = b) (h2 : b = c) (h3 : c = d) (h : a = d) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 = eqToHom h := by
  subst h1 h2 h3; simp

omit [W.IsMultiplicative] in
lemma eqToHom_heq_id {a b c : C} (h : a = b) (ha : a = c) : HEq (eqToHom h) (𝟙 c) := by
  subst h ha; rfl

omit [W.IsMultiplicative] in
lemma heq_conj_comp_id {P Q P' Q' R : C} (X : P ⟶ R) (c : R = Q) (a : P' = P) (b : Q = Q') :
    HEq (eqToHom a ≫ (X ≫ eqToHom c ≫ 𝟙 Q) ≫ eqToHom b) X := by
  subst a b c; simp

omit [W.IsMultiplicative] in
lemma heq_conj_conj_comp {P P₁ Q Q' S S₁ T : C} (Y : P ⟶ S) (u' : S ⟶ T) (a : Q = P₁)
    (a₁ : P₁ = P) (b₁ : S = S₁) (c₁ : S₁ = S) (b : T = Q') :
    HEq (eqToHom a ≫ ((eqToHom a₁ ≫ Y ≫ eqToHom b₁) ≫ eqToHom c₁ ≫ u') ≫ eqToHom b) (Y ≫ u') := by
  subst a a₁ b₁ b; simp

omit [W.IsMultiplicative] in
lemma heq_conj_conj {P P₁ Q Q₁ P₂ Q₂ : C} (Y : P ⟶ Q) (a : P₁ = P) (b : Q = Q₁) (a' : P₂ = P₁)
    (b' : Q₁ = Q₂) : HEq (eqToHom a' ≫ (eqToHom a ≫ Y ≫ eqToHom b) ≫ eqToHom b') Y := by
  subst a b a' b'; simp

omit [W.IsMultiplicative] in
lemma heq_conj_id_comp {P Q P' Q' R : C} (X : R ⟶ Q) (c : P = R) (a : P' = P) (b : Q = Q') :
    HEq (eqToHom a ≫ (𝟙 P ≫ eqToHom c ≫ X) ≫ eqToHom b) X := by
  subst a b c; simp

omit [W.IsMultiplicative] in
lemma heq_comp_conj_conj {P P₀ R R₁ R₂ Q Q₁ Q' : C} (u : P ⟶ R) (Y : R₂ ⟶ Q) (a : P₀ = P)
    (b : R = R₁) (a₁ : R₁ = R₂) (c₁ : Q = Q₁) (c : Q₁ = Q') (b' : R = R₂) :
    HEq (eqToHom a ≫ (u ≫ eqToHom b ≫ (eqToHom a₁ ≫ Y ≫ eqToHom c₁)) ≫ eqToHom c)
      (u ≫ eqToHom b' ≫ Y) := by
  subst a b a₁ c₁ c; simp

/-- Prefunctors on `Vtx w` agree when their objects agree and their columns are `HEq`. -/
lemma pre_hext {w : SWord} {G G' : Vtx w ⥤q C} (hob : ∀ i, G.obj i = G'.obj i)
    (hmap : ∀ {i j : Vtx w} (e : i ⟶ j), HEq (G.map e) (G'.map e)) : G = G' := by
  obtain ⟨Gobj, Gmap⟩ := G
  obtain ⟨G'obj, G'map⟩ := G'
  obtain rfl : Gobj = G'obj := funext hob
  congr
  funext i j e
  exact eq_of_heq (hmap e)

/-- Arrows of hammock categories agree heterogeneously when their vertical maps do. -/
lemma hamHom_hext {w : SWord} {x y x' y' : C} {A B : Ham W w x y} {A' B' : Ham W w x' y'}
    (hx : x = x') (hy : y = y') (hA : HEq A A') (hB : HEq B B') (f : A ⟶ B) (g : A' ⟶ B')
    (h : ∀ i, HEq ((f : HamHom A B).v i) ((g : HamHom A' B').v i)) : HEq f g := by
  subst hx hy
  cases hA; cases hB
  exact heq_of_eq (hom_ext fun i => eq_of_heq (h i))

/-! ### The last position -/

section Last

variable {s : SWord} (hs : 0 < s.n)

/-- The last position of a nonempty word. -/
def lp : Fin s.n := ⟨s.n - 1, by omega⟩

lemma lp_succ : (lp hs).succ = Fin.last s.n := Fin.ext (by simp [lp]; omega)

lemma eq_lp_of_succ {p : Fin s.n} (h : p.succ = Fin.last s.n) : p = lp hs := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp [lp] at this ⊢
  omega

include hs in
lemma zero_ne_last : (0 : Fin (s.n + 1)) ≠ Fin.last s.n := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

variable {x z : C}

/-- The objects of a hammock with its last object replaced by `z'`. -/
def obL (B : Ham W s x z) (z' : C) (i : Fin (s.n + 1)) : C :=
  if i = Fin.last s.n then z' else B.G.obj i

omit [W.IsMultiplicative] in
lemma obL_last (B : Ham W s x z) (z' : C) : obL B z' (Fin.last s.n) = z' := by simp [obL]

omit [W.IsMultiplicative] in
lemma obL_ne (B : Ham W s x z) (z' : C) {i : Fin (s.n + 1)} (h : i ≠ Fin.last s.n) :
    obL B z' i = B.G.obj i := by simp [obL, h]

omit [W.IsMultiplicative] in

lemma tgt_lp (B : Ham W s x z) : B.G.obj (lp hs).succ = z := by
  rw [lp_succ hs]; exact B.tgt

/-! #### Covariant action: the last sign is `+` -/

section Cov

variable (hl : s.s (lp hs) = true) {z' : C} (u : z ⟶ z')

/-- The forward columns of `P(u) B`. -/
def cfL (B : Ham W s x z) (p : Fin s.n) (h : s.s p = true) :
    obL B z' p.castSucc ⟶ obL B z' p.succ :=
  if hp : p = lp hs then
    eqToHom (obL_ne B z' (Fin.castSucc_ne_last p)) ≫ B.G.map (fwdGen s p h) ≫
      eqToHom (by subst hp; exact tgt_lp hs B) ≫ u ≫
      eqToHom (by subst hp; rw [lp_succ hs, obL_last])
  else
    eqToHom (obL_ne B z' (Fin.castSucc_ne_last p)) ≫ B.G.map (fwdGen s p h) ≫
      eqToHom (obL_ne B z' (fun h' => hp (eq_lp_of_succ hs h'))).symm

include hl in
lemma succ_ne_last_of_bwd {p : Fin s.n} (h : s.s p = false) : p.succ ≠ Fin.last s.n := by
  intro h'
  rw [eq_lp_of_succ hs h', hl] at h
  exact Bool.noConfusion h

/-- The backward columns of `P(u) B` (unchanged). -/
def cbL (B : Ham W s x z) (p : Fin s.n) (h : s.s p = false) :
    obL B z' p.succ ⟶ obL B z' p.castSucc :=
  eqToHom (obL_ne B z' (succ_ne_last_of_bwd hs hl h)) ≫ B.G.map (bwdGen s p h) ≫
    eqToHom (obL_ne B z' (Fin.castSucc_ne_last p)).symm

/-- **`P(u) B`**: the final forward column postcomposed with `u`. -/
def covL (B : Ham W s x z) : Ham W s x z' where
  G := mkPre (obL B z') (cfL hs u B) (cbL hs hl B)
  src := (obL_ne B z' (zero_ne_last hs)).trans B.src
  tgt := obL_last B z'
  bwd {i j} e he := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · exact absurd he (by change s.s p ≠ false; rw [h]; exact Bool.noConfusion)
    · change W ((mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (bwdGen s p h))
      rw [mkPre_map_bwd]
      exact mem_conj (B.bwd (bwdGen s p h) h) _ _

/-- The vertical maps of `P(u) f`. -/
def vL {B B' : Ham W s x z} (f : B ⟶ B') (i : Vtx s) :
    obL B z' i ⟶ obL B' z' i :=
  if hi : (show Fin (s.n + 1) from i) = Fin.last s.n then
    eqToHom (by rw [show i = Fin.last s.n from hi, obL_last, obL_last])
  else eqToHom (obL_ne B z' hi) ≫ (f : HamHom B B').v i ≫ eqToHom (obL_ne B' z' hi).symm

lemma vL_heq {B B' : Ham W s x z} (f : B ⟶ B') {i : Vtx s}
    (hi : (show Fin (s.n + 1) from i) ≠ Fin.last s.n) :
    HEq (vL (z' := z') f i) ((f : HamHom B B').v i) := by
  unfold vL; rw [dite_eq_right hi]; exact heq_conj_self _ _ _

lemma vL_last {B B' : Ham W s x z} (f : B ⟶ B') :
    HEq (vL (z' := z') f (Fin.last s.n)) (𝟙 z') := by
  unfold vL; rw [dite_eq_left rfl]
  exact eqToHom_heq_id _ (obL_last B z')

lemma cfL_lp (B : Ham W s x z) (h : s.s (lp hs) = true) :
    cfL hs u B (lp hs) h = eqToHom (obL_ne B z' (Fin.castSucc_ne_last _)) ≫
      (B.G.map (fwdGen s (lp hs) h) ≫ eqToHom (tgt_lp hs B) ≫ u) ≫
        eqToHom (by rw [lp_succ hs, obL_last]) := by
  unfold cfL; rw [dite_eq_left rfl]; simp only [Category.assoc]

lemma cfL_ne (B : Ham W s x z) {p : Fin s.n} (h : s.s p = true) (hp : p ≠ lp hs) :
    cfL hs u B p h = eqToHom (obL_ne B z' (Fin.castSucc_ne_last p)) ≫ B.G.map (fwdGen s p h) ≫
      eqToHom (obL_ne B z' (fun h' => hp (eq_lp_of_succ hs h'))).symm := by
  unfold cfL; rw [dite_eq_right hp]

lemma vL_ne {B B' : Ham W s x z} (f : B ⟶ B') {i : Fin (s.n + 1)} (hi : i ≠ Fin.last s.n) :
    vL (z' := z') f i = eqToHom (obL_ne B z' hi) ≫ (f : HamHom B B').v i ≫
      eqToHom (obL_ne B' z' hi).symm := by
  unfold vL; rw [dite_eq_right hi]

lemma vL_lastE {B B' : Ham W s x z} (f : B ⟶ B') :
    vL (z' := z') f (Fin.last s.n) = eqToHom (by rw [obL_last, obL_last]) := by
  unfold vL; rw [dite_eq_left rfl]

lemma vL_lp_succ {B B' : Ham W s x z} (f : B ⟶ B') :
    vL (z' := z') f (lp hs).succ = eqToHom (by rw [lp_succ hs, obL_last, obL_last]) := by
  unfold vL; rw [dite_eq_left (lp_succ hs)]

/-- The last column of a hammock ending positively, with target normalized to `z`. -/
lemma lastCol_nat {B B' : Ham W s x z} (f : B ⟶ B') (h : s.s (lp hs) = true) :
    B.G.map (fwdGen s (lp hs) h) ≫ eqToHom (tgt_lp hs B) =
      (f : HamHom B B').v (lp hs).castSucc ≫ B'.G.map (fwdGen s (lp hs) h) ≫
        eqToHom (tgt_lp hs B') := by
  have h2 : (f : HamHom B B').v (lp hs).succ =
      eqToHom ((tgt_lp hs B).trans (tgt_lp hs B').symm) := by
    have e := v_congr f (i := (lp hs).succ) (i' := toV (Fin.last s.n)) (lp_succ hs)
    rw [f.tgt] at e
    rw [e]; exact eqToHom3 _ _ _ _
  have h1 := (f : HamHom B B').nat (fwdGen s (lp hs) h)
  rw [h2] at h1
  exact move_eqToHom _ h1 _ _

omit [W.IsMultiplicative] in
lemma conj_sq2 {P P' Q : C} {X : P ⟶ Q} {Y : P ⟶ P'} {Z : P' ⟶ Q} (h : X = Y ≫ Z)
    {P₀ P₀' Q₀ Q₀' : C} (a : P₀ = P) (b : Q = Q₀) (c : Q₀ = Q₀') (a' : P₀ = P) (d : P' = P₀')
    (a'' : P₀' = P') (b' : Q = Q₀') :
    (eqToHom a ≫ X ≫ eqToHom b) ≫ eqToHom c =
      (eqToHom a' ≫ Y ≫ eqToHom d) ≫ (eqToHom a'' ≫ Z ≫ eqToHom b') := by
  subst a b c d; simp [h]

omit [W.IsMultiplicative] in
lemma conj_sq3 {P Q Q' : C} {X : P ⟶ Q} {Y : Q ⟶ Q'} {X' : P ⟶ Q'} (h : X ≫ Y = X')
    {P₀ P₁ Q₀ Q₀' : C} (a : P₀ = P) (b : Q = Q₀) (b' : Q₀ = Q) (c : Q' = Q₀') (d : P₀ = P₁)
    (a' : P₁ = P) (c' : Q' = Q₀') :
    (eqToHom a ≫ X ≫ eqToHom b) ≫ (eqToHom b' ≫ Y ≫ eqToHom c) =
      eqToHom d ≫ (eqToHom a' ≫ X' ≫ eqToHom c') := by
  subst a b c d; simp [← h]

lemma eqToHom_mem {a b : C} (h : a = b) : W (eqToHom h) := by
  subst h; exact W.id_mem _

/-- **`P(u)` on arrows**: the same vertical maps, the identity at the new endpoint. -/
def covLMap {B B' : Ham W s x z} (f : B ⟶ B') : covL hs hl u B ⟶ covL hs hl u B' where
  v i := vL f i
  mem i := by
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE]; exact eqToHom_mem _
    · rw [vL_ne f hi]; exact mem_conj ((f : HamHom B B').mem i) _ _
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (fwdGen s p h) ≫ vL f p.succ =
        vL f p.castSucc ≫ (mkPre (obL B' z') (cfL hs u B') (cbL hs hl B')).map (fwdGen s p h)
      rw [mkPre_map_fwd, mkPre_map_fwd, vL_ne f (Fin.castSucc_ne_last p)]
      by_cases hp : p = lp hs
      · subst hp
        rw [cfL_lp, cfL_lp, vL_lp_succ]
        exact conj_sq2 (by rw [← Category.assoc, lastCol_nat hs f h]; simp only [Category.assoc]) _ _ _ _ _ _ _
      · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
        rw [cfL_ne hs u B h hp, cfL_ne hs u B' h hp, vL_ne f hp']
        exact conj_sq ((f : HamHom B B').nat (fwdGen s p h)) _ _ _ _ _ _ _ _
    · change (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map (bwdGen s p h) ≫ vL f p.castSucc =
        vL f p.succ ≫ (mkPre (obL B' z') (cfL hs u B') (cbL hs hl B')).map (bwdGen s p h)
      rw [mkPre_map_bwd, mkPre_map_bwd, vL_ne f (Fin.castSucc_ne_last p),
        vL_ne f (succ_ne_last_of_bwd hs hl h)]
      exact conj_sq ((f : HamHom B B').nat (bwdGen s p h)) _ _ _ _ _ _ _ _
  src := by
    change vL f (0 : Fin (s.n + 1)) = _
    rw [vL_ne f (zero_ne_last hs)]
    have := (f : HamHom B B').src
    change (f : HamHom B B').v (0 : Fin (s.n + 1)) = _ at this
    rw [this]; exact eqToHom3 _ _ _ _
  tgt := by
    change vL f (Fin.last s.n) = _
    rw [vL_lastE]; rfl

/-- **`P(u) : Z_s(x, z) ⥤ Z_s(x, z')`** for a word ending positively. -/
def covLFun : Ham W s x z ⥤ Ham W s x z' where
  obj := covL hs hl u
  map := covLMap hs hl u
  map_id B := by
    apply hom_ext; intro i
    change vL (𝟙 B) i = 𝟙 _
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE]; rfl
    · rw [vL_ne _ hi]; simp
  map_comp f g := by
    apply hom_ext; intro i
    change vL (f ≫ g) i = vL f i ≫ vL g i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE, vL_lastE, vL_lastE, eqToHom_trans]
    · rw [vL_ne _ hi, vL_ne _ hi, vL_ne _ hi]; simp

lemma covL_id (B : Ham W s x z) : covL hs hl (𝟙 z) B = B := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obL B z i = B.G.obj i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, obL_last]; exact B.tgt.symm
    · exact obL_ne B z hi
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obL B z) (cfL hs (𝟙 z) B) (cbL hs hl B)).map (fwdGen s p h))
        (B.G.map (fwdGen s p h))
      rw [mkPre_map_fwd]
      by_cases hp : p = lp hs
      · subst hp; rw [cfL_lp]; exact heq_conj_comp_id _ _ _ _
      · rw [cfL_ne hs _ B h hp]; exact heq_conj_self _ _ _
    · change HEq ((mkPre (obL B z) (cfL hs (𝟙 z) B) (cbL hs hl B)).map (bwdGen s p h))
        (B.G.map (bwdGen s p h))
      rw [mkPre_map_bwd]; exact heq_conj_self _ _ _

lemma covL_comp {z'' : C} (u' : z' ⟶ z'') (B : Ham W s x z) :
    covL hs hl (u ≫ u') B = covL hs hl u' (covL hs hl u B) := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obL B z'' i = obL (covL hs hl u B) z'' i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, obL_last, obL_last]
    · rw [obL_ne _ _ hi, obL_ne _ _ hi]
      exact (obL_ne B z' hi).symm
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obL B z'') (cfL hs (u ≫ u') B) (cbL hs hl B)).map (fwdGen s p h))
        ((mkPre (obL (covL hs hl u B) z'') (cfL hs u' (covL hs hl u B))
          (cbL hs hl (covL hs hl u B))).map (fwdGen s p h))
      rw [mkPre_map_fwd, mkPre_map_fwd]
      by_cases hp : p = lp hs
      · subst hp
        rw [cfL_lp, cfL_lp]
        change HEq _ (eqToHom _ ≫ ((mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map
          (fwdGen s (lp hs) h) ≫ eqToHom _ ≫ u') ≫ eqToHom _)
        rw [mkPre_map_fwd, cfL_lp]
        refine (heq_conj_self _ _ _).trans (HEq.trans ?_ (heq_conj_conj_comp _ _ _ _ _ _ _).symm)
        simp only [Category.assoc]; rfl
      · rw [cfL_ne hs _ B h hp, cfL_ne hs _ _ h hp]
        change HEq _ (eqToHom _ ≫ (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map
          (fwdGen s p h) ≫ eqToHom _)
        rw [mkPre_map_fwd, cfL_ne hs _ B h hp]
        exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm
    · change HEq ((mkPre (obL B z'') (cfL hs (u ≫ u') B) (cbL hs hl B)).map (bwdGen s p h))
        ((mkPre (obL (covL hs hl u B) z'') (cfL hs u' (covL hs hl u B))
          (cbL hs hl (covL hs hl u B))).map (bwdGen s p h))
      rw [mkPre_map_bwd, mkPre_map_bwd]
      unfold cbL
      change HEq _ (eqToHom _ ≫ (mkPre (obL B z') (cfL hs u B) (cbL hs hl B)).map
          (bwdGen s p h) ≫ eqToHom _)
      rw [mkPre_map_bwd]
      unfold cbL
      exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm

lemma vL_heq_v {B B' : Ham W s x z} (f : B ⟶ B') (i : Vtx s) (hz : z = z') :
    HEq (vL (z' := z') f i) ((f : HamHom B B').v i) := by
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    subst hz
    refine (vL_last f).trans ?_
    rw [show (f : HamHom B B').v (Fin.last s.n) = _ from (f : HamHom B B').tgt]
    exact (eqToHom_heq_id _ B.tgt).symm
  · exact vL_heq f hi

lemma vL_heq_vL {z'' : C} {B B' : Ham W s x z} (f : B ⟶ B') (i : Vtx s) :
    HEq (vL (z' := z'') f i) (vL (z' := z'') (covLMap hs hl u f) i) := by
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    exact (vL_last f).trans (vL_last _).symm
  · exact (vL_heq f hi).trans ((vL_heq _ hi).trans (vL_heq f hi)).symm

theorem covLFun_id : covLFun hs hl (𝟙 z) = 𝟭 (Ham W s x z) :=
  CategoryTheory.Functor.hext (fun B => covL_id hs hl B) fun B B' f =>
    hamHom_hext rfl rfl (heq_of_eq (covL_id hs hl B)) (heq_of_eq (covL_id hs hl B')) _ _
      fun i => vL_heq_v f i rfl

theorem covLFun_comp {z'' : C} (u' : z' ⟶ z'') :
    covLFun hs hl (u ≫ u') = covLFun hs hl u ⋙ covLFun (W := W) (x := x) (z := z') hs hl u' :=
  CategoryTheory.Functor.hext (fun B => covL_comp hs hl u u' B) fun B B' f =>
    hamHom_hext rfl rfl (heq_of_eq (covL_comp hs hl u u' B)) (heq_of_eq (covL_comp hs hl u u' B'))
      _ _ fun i => vL_heq_vL hs hl u f i

end Cov


/-! #### Contravariant action: the last sign is `-` -/

section Contra

variable (hl : s.s (lp hs) = false) {z' : C} (u : z ⟶ z') (hu : W u)

include hl in
lemma succ_ne_last_of_fwd {p : Fin s.n} (h : s.s p = true) : p.succ ≠ Fin.last s.n := by
  intro h'
  rw [eq_lp_of_succ hs h', hl] at h
  exact Bool.noConfusion h

/-- The forward columns of `P(u) B` (unchanged). -/
def cfM (B : Ham W s x z') (p : Fin s.n) (h : s.s p = true) :
    obL B z p.castSucc ⟶ obL B z p.succ :=
  eqToHom (obL_ne B z (Fin.castSucc_ne_last p)) ≫ B.G.map (fwdGen s p h) ≫
    eqToHom (obL_ne B z (succ_ne_last_of_fwd hs hl h)).symm

/-- The backward columns of `P(u) B`: the final one precomposed with `u`. -/
def cbM (B : Ham W s x z') (p : Fin s.n) (h : s.s p = false) :
    obL B z p.succ ⟶ obL B z p.castSucc :=
  if hp : p = lp hs then
    eqToHom (by subst hp; rw [lp_succ hs, obL_last]) ≫ u ≫
      eqToHom (by subst hp; exact (tgt_lp hs B).symm) ≫ B.G.map (bwdGen s p h) ≫
      eqToHom (obL_ne B z (Fin.castSucc_ne_last p)).symm
  else
    eqToHom (obL_ne B z (fun h' => hp (eq_lp_of_succ hs h'))) ≫ B.G.map (bwdGen s p h) ≫
      eqToHom (obL_ne B z (Fin.castSucc_ne_last p)).symm

lemma cbM_lp (B : Ham W s x z') (h : s.s (lp hs) = false) :
    cbM hs u B (lp hs) h = eqToHom (by rw [lp_succ hs, obL_last]) ≫
      (u ≫ eqToHom (tgt_lp hs B).symm ≫ B.G.map (bwdGen s (lp hs) h)) ≫
        eqToHom (obL_ne B z (Fin.castSucc_ne_last _)).symm := by
  unfold cbM; rw [dite_eq_left rfl]; simp only [Category.assoc]

lemma cbM_ne (B : Ham W s x z') {p : Fin s.n} (h : s.s p = false) (hp : p ≠ lp hs) :
    cbM hs u B p h = eqToHom (obL_ne B z (fun h' => hp (eq_lp_of_succ hs h'))) ≫
      B.G.map (bwdGen s p h) ≫ eqToHom (obL_ne B z (Fin.castSucc_ne_last p)).symm := by
  unfold cbM; rw [dite_eq_right hp]

/-- **`P(u) B`** for a word ending negatively: the final backward column precomposed with
`u : z → z'`, a hammock ending at `z`. -/
def contraL (B : Ham W s x z') : Ham W s x z where
  G := mkPre (obL B z) (cfM hs hl B) (cbM hs u B)
  src := (obL_ne B z (zero_ne_last hs)).trans B.src
  tgt := obL_last B z
  bwd {i j} e he := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · exact absurd he (by change s.s p ≠ false; rw [h]; exact Bool.noConfusion)
    · change W ((mkPre (obL B z) (cfM hs hl B) (cbM hs u B)).map (bwdGen s p h))
      rw [mkPre_map_bwd]
      by_cases hp : p = lp hs
      · subst hp; rw [cbM_lp]
        exact mem_conj (W.comp_mem _ _ hu (W.comp_mem _ _ (eqToHom_mem _)
          (B.bwd (bwdGen s (lp hs) h) h))) _ _
      · rw [cbM_ne hs u B h hp]; exact mem_conj (B.bwd (bwdGen s p h) h) _ _

/-- The last column of a hammock ending negatively, source normalized. -/
lemma lastColB_nat {B B' : Ham W s x z'} (f : B ⟶ B') (h : s.s (lp hs) = false) :
    u ≫ eqToHom (tgt_lp hs B).symm ≫ B.G.map (bwdGen s (lp hs) h) ≫
        (f : HamHom B B').v (lp hs).castSucc =
      u ≫ eqToHom (tgt_lp hs B').symm ≫ B'.G.map (bwdGen s (lp hs) h) := by
  have h2 : (f : HamHom B B').v (lp hs).succ =
      eqToHom ((tgt_lp hs B).trans (tgt_lp hs B').symm) := by
    have e := v_congr f (i := (lp hs).succ) (i' := toV (Fin.last s.n)) (lp_succ hs)
    rw [f.tgt] at e
    rw [e]; exact eqToHom3 _ _ _ _
  have h1 := (f : HamHom B B').nat (bwdGen s (lp hs) h)
  rw [h2] at h1
  rw [h1]
  simp

/-- **`P(u)` on arrows** (contravariant case). -/
def contraLMap {B B' : Ham W s x z'} (f : B ⟶ B') : contraL hs hl u hu B ⟶ contraL hs hl u hu B' where
  v i := vL f i
  mem i := by
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE]; exact eqToHom_mem _
    · rw [vL_ne f hi]; exact mem_conj ((f : HamHom B B').mem i) _ _
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obL B z) (cfM hs hl B) (cbM hs u B)).map (fwdGen s p h) ≫ vL f p.succ =
        vL f p.castSucc ≫ (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (fwdGen s p h)
      rw [mkPre_map_fwd, mkPre_map_fwd, vL_ne f (Fin.castSucc_ne_last p),
        vL_ne f (succ_ne_last_of_fwd hs hl h)]
      exact conj_sq ((f : HamHom B B').nat (fwdGen s p h)) _ _ _ _ _ _ _ _
    · change (mkPre (obL B z) (cfM hs hl B) (cbM hs u B)).map (bwdGen s p h) ≫ vL f p.castSucc =
        vL f p.succ ≫ (mkPre (obL B' z) (cfM hs hl B') (cbM hs u B')).map (bwdGen s p h)
      rw [mkPre_map_bwd, mkPre_map_bwd, vL_ne f (Fin.castSucc_ne_last p)]
      by_cases hp : p = lp hs
      · subst hp
        rw [cbM_lp, cbM_lp, vL_lp_succ]
        exact conj_sq3 (X := u ≫ eqToHom (tgt_lp hs B).symm ≫ B.G.map (bwdGen s (lp hs) h))
          (Y := (f : HamHom B B').v (lp hs).castSucc)
          (by simpa only [Category.assoc] using lastColB_nat hs u f h) _ _ _ _ _ _ _
      · have hp' : p.succ ≠ Fin.last s.n := fun h' => hp (eq_lp_of_succ hs h')
        rw [cbM_ne hs u B h hp, cbM_ne hs u B' h hp, vL_ne f hp']
        exact conj_sq ((f : HamHom B B').nat (bwdGen s p h)) _ _ _ _ _ _ _ _
  src := by
    change vL f (0 : Fin (s.n + 1)) = _
    rw [vL_ne f (zero_ne_last hs)]
    have := (f : HamHom B B').src
    change (f : HamHom B B').v (0 : Fin (s.n + 1)) = _ at this
    rw [this]; exact eqToHom3 _ _ _ _
  tgt := by
    change vL f (Fin.last s.n) = _
    rw [vL_lastE]; rfl

/-- **`P(u) : Z_s(x, z') ⥤ Z_s(x, z)`** for a word ending negatively. -/
def contraLFun : Ham W s x z' ⥤ Ham W s x z where
  obj := contraL hs hl u hu
  map := contraLMap hs hl u hu
  map_id B := by
    apply hom_ext; intro i
    change vL (𝟙 B) i = 𝟙 _
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE]; rfl
    · rw [vL_ne _ hi]; simp
  map_comp f g := by
    apply hom_ext; intro i
    change vL (f ≫ g) i = vL f i ≫ vL g i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, vL_lastE, vL_lastE, vL_lastE, eqToHom_trans]
    · rw [vL_ne _ hi, vL_ne _ hi, vL_ne _ hi]; simp

omit hu in
lemma contraL_id (B : Ham W s x z) : contraL hs hl (𝟙 z) (W.id_mem z) B = B := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obL B z i = B.G.obj i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, obL_last]; exact B.tgt.symm
    · exact obL_ne B z hi
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obL B z) (cfM hs hl B) (cbM hs (𝟙 z) B)).map (fwdGen s p h))
        (B.G.map (fwdGen s p h))
      rw [mkPre_map_fwd]; exact heq_conj_self _ _ _
    · change HEq ((mkPre (obL B z) (cfM hs hl B) (cbM hs (𝟙 z) B)).map (bwdGen s p h))
        (B.G.map (bwdGen s p h))
      rw [mkPre_map_bwd]
      by_cases hp : p = lp hs
      · subst hp; rw [cbM_lp]; exact heq_conj_id_comp _ _ _ _
      · rw [cbM_ne hs _ B h hp]; exact heq_conj_self _ _ _

lemma contraL_comp {z'' : C} (u' : z' ⟶ z'') (hu' : W u') (B : Ham W s x z'') :
    contraL hs hl (u ≫ u') (W.comp_mem _ _ hu hu') B =
      contraL hs hl u hu (contraL hs hl u' hu' B) := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obL B z i = obL (contraL hs hl u' hu' B) z i
    by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
    · rw [show i = Fin.last s.n from hi, obL_last, obL_last]
    · rw [obL_ne _ _ hi, obL_ne _ _ hi]
      exact (obL_ne B z' hi).symm
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obL B z) (cfM hs hl B) (cbM hs (u ≫ u') B)).map (fwdGen s p h))
        ((mkPre (obL (contraL hs hl u' hu' B) z) (cfM hs hl (contraL hs hl u' hu' B))
          (cbM hs u (contraL hs hl u' hu' B))).map (fwdGen s p h))
      rw [mkPre_map_fwd, mkPre_map_fwd]
      unfold cfM
      change HEq _ (eqToHom _ ≫ (mkPre (obL B z') (cfM hs hl B) (cbM hs u' B)).map
          (fwdGen s p h) ≫ eqToHom _)
      rw [mkPre_map_fwd]
      unfold cfM
      exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm
    · change HEq ((mkPre (obL B z) (cfM hs hl B) (cbM hs (u ≫ u') B)).map (bwdGen s p h))
        ((mkPre (obL (contraL hs hl u' hu' B) z) (cfM hs hl (contraL hs hl u' hu' B))
          (cbM hs u (contraL hs hl u' hu' B))).map (bwdGen s p h))
      rw [mkPre_map_bwd, mkPre_map_bwd]
      by_cases hp : p = lp hs
      · subst hp
        rw [cbM_lp, cbM_lp]
        change HEq _ (eqToHom _ ≫ (u ≫ eqToHom _ ≫ (mkPre (obL B z') (cfM hs hl B)
          (cbM hs u' B)).map (bwdGen s (lp hs) h)) ≫ eqToHom _)
        rw [mkPre_map_bwd, cbM_lp]
        refine (heq_conj_self _ _ _).trans (HEq.trans ?_
          (heq_comp_conj_conj _ _ _ _ _ _ _ rfl).symm)
        simp only [Category.assoc, eqToHom_refl, Category.id_comp]; rfl
      · rw [cbM_ne hs _ B h hp, cbM_ne hs _ _ h hp]
        change HEq _ (eqToHom _ ≫ (mkPre (obL B z') (cfM hs hl B) (cbM hs u' B)).map
          (bwdGen s p h) ≫ eqToHom _)
        rw [mkPre_map_bwd, cbM_ne hs _ B h hp]
        exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm

lemma vL_heq_vLc {z'' : C} {B B' : Ham W s x z'} (f : B ⟶ B') (i : Vtx s) :
    HEq (vL (z' := z'') f i) (vL (z' := z'') (contraLMap hs hl u hu f) i) := by
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    exact (vL_last f).trans (vL_last _).symm
  · exact (vL_heq f hi).trans ((vL_heq _ hi).trans (vL_heq f hi)).symm

omit hu in
theorem contraLFun_id : contraLFun hs hl (𝟙 z) (W.id_mem z) = 𝟭 (Ham W s x z) :=
  CategoryTheory.Functor.hext (fun B => contraL_id hs hl B) fun B B' f =>
    hamHom_hext rfl rfl (heq_of_eq (contraL_id hs hl B)) (heq_of_eq (contraL_id hs hl B')) _ _
      fun i => vL_heq_v f i rfl

theorem contraLFun_comp {z'' : C} (u' : z' ⟶ z'') (hu' : W u') :
    contraLFun hs hl (u ≫ u') (W.comp_mem _ _ hu hu') =
      contraLFun (W := W) (x := x) hs hl u' hu' ⋙ contraLFun hs hl u hu :=
  CategoryTheory.Functor.hext (fun B => contraL_comp hs hl u hu u' hu' B) fun B B' f =>
    hamHom_hext rfl rfl (heq_of_eq (contraL_comp hs hl u hu u' hu' B))
      (heq_of_eq (contraL_comp hs hl u hu u' hu' B')) _ _ fun i => vL_heq_vLc hs hl u' hu' f i

end Contra

end Last


/-! ### The first position -/

section First

variable {t : SWord} (ht : 0 < t.n)

/-- The first position of a nonempty word. -/
def fp : Fin t.n := ⟨0, ht⟩

lemma fp_castSucc : (fp ht).castSucc = 0 := Fin.ext (by simp [fp])

lemma eq_fp_of_castSucc {p : Fin t.n} (h : p.castSucc = 0) : p = fp ht := by
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [fp] using this

variable {y z : C}

/-- The objects of a hammock with its first object replaced by `z'`. -/
def obF (A : Ham W t z y) (z' : C) (i : Fin (t.n + 1)) : C :=
  if i = 0 then z' else A.G.obj i

omit [W.IsMultiplicative] in
lemma obF_zero (A : Ham W t z y) (z' : C) : obF A z' 0 = z' := by simp [obF]

omit [W.IsMultiplicative] in
lemma obF_ne (A : Ham W t z y) (z' : C) {i : Fin (t.n + 1)} (h : i ≠ 0) :
    obF A z' i = A.G.obj i := by simp [obF, h]

omit [W.IsMultiplicative] in
lemma src_fp (A : Ham W t z y) : A.G.obj (fp ht).castSucc = z := by
  rw [fp_castSucc ht]; exact A.src

include ht in
lemma last_ne_zero : Fin.last t.n ≠ (0 : Fin (t.n + 1)) := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- The vertical maps of the first-endpoint actions. -/
def vF {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') (i : Vtx t) : obF A z' i ⟶ obF A' z' i :=
  if hi : (show Fin (t.n + 1) from i) = 0 then
    eqToHom (by rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero, obF_zero])
  else eqToHom (obF_ne A z' hi) ≫ (f : HamHom A A').v i ≫ eqToHom (obF_ne A' z' hi).symm

lemma vF_ne {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') {i : Fin (t.n + 1)} (hi : i ≠ 0) :
    vF (z' := z') f i = eqToHom (obF_ne A z' hi) ≫ (f : HamHom A A').v i ≫
      eqToHom (obF_ne A' z' hi).symm := by
  unfold vF; rw [dite_eq_right hi]

lemma vF_zeroE {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') :
    vF (z' := z') f (0 : Fin (t.n + 1)) = eqToHom (by rw [obF_zero, obF_zero]) := by
  unfold vF; rw [dite_eq_left rfl]

lemma vF_fp {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') :
    vF (z' := z') f (fp ht).castSucc = eqToHom (by rw [fp_castSucc ht, obF_zero, obF_zero]) := by
  unfold vF; rw [dite_eq_left (fp_castSucc ht)]

lemma vF_heq {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') {i : Vtx t}
    (hi : (show Fin (t.n + 1) from i) ≠ 0) : HEq (vF (z' := z') f i) ((f : HamHom A A').v i) := by
  unfold vF; rw [dite_eq_right hi]; exact heq_conj_self _ _ _

lemma vF_zero {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') :
    HEq (vF (z' := z') f (0 : Fin (t.n + 1))) (𝟙 z') := by
  unfold vF; rw [dite_eq_left rfl]
  exact eqToHom_heq_id _ (obF_zero A z')

lemma vF_heq_v {z' : C} {A A' : Ham W t z y} (f : A ⟶ A') (i : Vtx t) (hz : z = z') :
    HEq (vF (z' := z') f i) ((f : HamHom A A').v i) := by
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    subst hz
    refine (vF_zero f).trans ?_
    rw [show (f : HamHom A A').v (0 : Fin (t.n + 1)) = _ from (f : HamHom A A').src]
    exact (eqToHom_heq_id _ A.src).symm
  · exact vF_heq f hi

/-! #### Covariant action: the first sign is `-` -/

section Cov

variable (hl : t.s (fp ht) = false) {z' : C} (u : z ⟶ z') (hu : W u)

include hl in
lemma castSucc_ne_zero_of_fwd {p : Fin t.n} (h : t.s p = true) : p.castSucc ≠ 0 := by
  intro h'
  rw [eq_fp_of_castSucc ht h', hl] at h
  exact Bool.noConfusion h

/-- The forward columns of `Q(u) A` (unchanged). -/
def cfQ (A : Ham W t z y) (p : Fin t.n) (h : t.s p = true) :
    obF A z' p.castSucc ⟶ obF A z' p.succ :=
  eqToHom (obF_ne A z' (castSucc_ne_zero_of_fwd ht hl h)) ≫ A.G.map (fwdGen t p h) ≫
    eqToHom (obF_ne A z' (Fin.succ_ne_zero p)).symm

/-- The backward columns of `Q(u) A`: the first one postcomposed with `u`. -/
def cbQ (A : Ham W t z y) (p : Fin t.n) (h : t.s p = false) :
    obF A z' p.succ ⟶ obF A z' p.castSucc :=
  if hp : p = fp ht then
    eqToHom (obF_ne A z' (Fin.succ_ne_zero p)) ≫ A.G.map (bwdGen t p h) ≫
      eqToHom (by subst hp; exact src_fp ht A) ≫ u ≫
      eqToHom (by subst hp; rw [fp_castSucc ht, obF_zero])
  else
    eqToHom (obF_ne A z' (Fin.succ_ne_zero p)) ≫ A.G.map (bwdGen t p h) ≫
      eqToHom (obF_ne A z' (fun h' => hp (eq_fp_of_castSucc ht h'))).symm

lemma cbQ_fp (A : Ham W t z y) (h : t.s (fp ht) = false) :
    cbQ ht u A (fp ht) h = eqToHom (obF_ne A z' (Fin.succ_ne_zero _)) ≫
      (A.G.map (bwdGen t (fp ht) h) ≫ eqToHom (src_fp ht A) ≫ u) ≫
        eqToHom (by rw [fp_castSucc ht, obF_zero]) := by
  unfold cbQ; rw [dite_eq_left rfl]; simp only [Category.assoc]

lemma cbQ_ne (A : Ham W t z y) {p : Fin t.n} (h : t.s p = false) (hp : p ≠ fp ht) :
    cbQ ht u A p h = eqToHom (obF_ne A z' (Fin.succ_ne_zero p)) ≫ A.G.map (bwdGen t p h) ≫
      eqToHom (obF_ne A z' (fun h' => hp (eq_fp_of_castSucc ht h'))).symm := by
  unfold cbQ; rw [dite_eq_right hp]

/-- **`Q(u) A`** for a word starting negatively: the first backward column postcomposed with
`u : z → z'`. -/
def covF (A : Ham W t z y) : Ham W t z' y where
  G := mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)
  src := obF_zero A z'
  tgt := (obF_ne A z' (last_ne_zero ht)).trans A.tgt
  bwd {i j} e he := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · exact absurd he (by change t.s p ≠ false; rw [h]; exact Bool.noConfusion)
    · change W ((mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (bwdGen t p h))
      rw [mkPre_map_bwd]
      by_cases hp : p = fp ht
      · subst hp; rw [cbQ_fp]
        exact mem_conj (W.comp_mem _ _ (A.bwd (bwdGen t (fp ht) h) h)
          (W.comp_mem _ _ (eqToHom_mem _) hu)) _ _
      · rw [cbQ_ne ht u A h hp]; exact mem_conj (A.bwd (bwdGen t p h) h) _ _

lemma firstColB_nat {A A' : Ham W t z y} (f : A ⟶ A') (h : t.s (fp ht) = false) :
    A.G.map (bwdGen t (fp ht) h) ≫ eqToHom (src_fp ht A) =
      (f : HamHom A A').v (fp ht).succ ≫ A'.G.map (bwdGen t (fp ht) h) ≫
        eqToHom (src_fp ht A') := by
  have h2 : (f : HamHom A A').v (fp ht).castSucc =
      eqToHom ((src_fp ht A).trans (src_fp ht A').symm) := by
    have e := v_congr f (i := (fp ht).castSucc) (i' := toV (0 : Fin (t.n + 1))) (fp_castSucc ht)
    rw [f.src] at e
    rw [e]; exact eqToHom3 _ _ _ _
  have h1 := (f : HamHom A A').nat (bwdGen t (fp ht) h)
  rw [h2] at h1
  exact move_eqToHom _ h1 _ _

/-- **`Q(u)` on arrows** (covariant case). -/
def covFMap {A A' : Ham W t z y} (f : A ⟶ A') : covF ht hl u hu A ⟶ covF ht hl u hu A' where
  v i := vF f i
  mem i := by
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE]; exact eqToHom_mem _
    · rw [vF_ne f hi]; exact mem_conj ((f : HamHom A A').mem i) _ _
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (fwdGen t p h) ≫ vF f p.succ =
        vF f p.castSucc ≫ (mkPre (obF A' z') (cfQ ht hl A') (cbQ ht u A')).map (fwdGen t p h)
      rw [mkPre_map_fwd, mkPre_map_fwd, vF_ne f (Fin.succ_ne_zero p),
        vF_ne f (castSucc_ne_zero_of_fwd ht hl h)]
      exact conj_sq ((f : HamHom A A').nat (fwdGen t p h)) _ _ _ _ _ _ _ _
    · change (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map (bwdGen t p h) ≫ vF f p.castSucc =
        vF f p.succ ≫ (mkPre (obF A' z') (cfQ ht hl A') (cbQ ht u A')).map (bwdGen t p h)
      rw [mkPre_map_bwd, mkPre_map_bwd, vF_ne f (Fin.succ_ne_zero p)]
      by_cases hp : p = fp ht
      · subst hp
        rw [cbQ_fp, cbQ_fp, vF_fp]
        exact conj_sq2 (by rw [← Category.assoc, firstColB_nat ht f h]; simp only [Category.assoc])
          _ _ _ _ _ _ _
      · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
        rw [cbQ_ne ht u A h hp, cbQ_ne ht u A' h hp, vF_ne f hp']
        exact conj_sq ((f : HamHom A A').nat (bwdGen t p h)) _ _ _ _ _ _ _ _
  src := by
    change vF f (0 : Fin (t.n + 1)) = _
    rw [vF_zeroE]; rfl
  tgt := by
    change vF f (Fin.last t.n) = _
    rw [vF_ne f (last_ne_zero ht)]
    have := (f : HamHom A A').tgt
    change (f : HamHom A A').v (Fin.last t.n) = _ at this
    rw [this]; exact eqToHom3 _ _ _ _

/-- **`Q(u) : Z_t(z, y) ⥤ Z_t(z', y)`** for a word starting negatively. -/
def covFFun : Ham W t z y ⥤ Ham W t z' y where
  obj := covF ht hl u hu
  map := covFMap ht hl u hu
  map_id A := by
    apply hom_ext; intro i
    change vF (𝟙 A) i = 𝟙 _
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE]; rfl
    · rw [vF_ne _ hi]; simp
  map_comp f g := by
    apply hom_ext; intro i
    change vF (f ≫ g) i = vF f i ≫ vF g i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE, vF_zeroE, vF_zeroE, eqToHom_trans]
    · rw [vF_ne _ hi, vF_ne _ hi, vF_ne _ hi]; simp

omit hu in
lemma covF_id (A : Ham W t z y) : covF ht hl (𝟙 z) (W.id_mem z) A = A := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obF A z i = A.G.obj i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero]; exact A.src.symm
    · exact obF_ne A z hi
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obF A z) (cfQ ht hl A) (cbQ ht (𝟙 z) A)).map (fwdGen t p h))
        (A.G.map (fwdGen t p h))
      rw [mkPre_map_fwd]; exact heq_conj_self _ _ _
    · change HEq ((mkPre (obF A z) (cfQ ht hl A) (cbQ ht (𝟙 z) A)).map (bwdGen t p h))
        (A.G.map (bwdGen t p h))
      rw [mkPre_map_bwd]
      by_cases hp : p = fp ht
      · subst hp; rw [cbQ_fp]; exact heq_conj_comp_id _ _ _ _
      · rw [cbQ_ne ht _ A h hp]; exact heq_conj_self _ _ _

lemma covF_comp {z'' : C} (u' : z' ⟶ z'') (hu' : W u') (A : Ham W t z y) :
    covF ht hl (u ≫ u') (W.comp_mem _ _ hu hu') A = covF ht hl u' hu' (covF ht hl u hu A) := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obF A z'' i = obF (covF ht hl u hu A) z'' i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero, obF_zero]
    · rw [obF_ne _ _ hi, obF_ne _ _ hi]
      exact (obF_ne A z' hi).symm
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obF A z'') (cfQ ht hl A) (cbQ ht (u ≫ u') A)).map (fwdGen t p h))
        ((mkPre (obF (covF ht hl u hu A) z'') (cfQ ht hl (covF ht hl u hu A))
          (cbQ ht u' (covF ht hl u hu A))).map (fwdGen t p h))
      rw [mkPre_map_fwd, mkPre_map_fwd]
      unfold cfQ
      change HEq _ (eqToHom _ ≫ (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map
          (fwdGen t p h) ≫ eqToHom _)
      rw [mkPre_map_fwd]
      unfold cfQ
      exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm
    · change HEq ((mkPre (obF A z'') (cfQ ht hl A) (cbQ ht (u ≫ u') A)).map (bwdGen t p h))
        ((mkPre (obF (covF ht hl u hu A) z'') (cfQ ht hl (covF ht hl u hu A))
          (cbQ ht u' (covF ht hl u hu A))).map (bwdGen t p h))
      rw [mkPre_map_bwd, mkPre_map_bwd]
      by_cases hp : p = fp ht
      · subst hp
        rw [cbQ_fp, cbQ_fp]
        change HEq _ (eqToHom _ ≫ ((mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map
          (bwdGen t (fp ht) h) ≫ eqToHom _ ≫ u') ≫ eqToHom _)
        rw [mkPre_map_bwd, cbQ_fp]
        refine (heq_conj_self _ _ _).trans (HEq.trans ?_ (heq_conj_conj_comp _ _ _ _ _ _ _).symm)
        simp only [Category.assoc]; rfl
      · rw [cbQ_ne ht _ A h hp, cbQ_ne ht _ _ h hp]
        change HEq _ (eqToHom _ ≫ (mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A)).map
          (bwdGen t p h) ≫ eqToHom _)
        rw [mkPre_map_bwd, cbQ_ne ht _ A h hp]
        exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm

lemma vF_heq_vF {z'' : C} {A A' : Ham W t z y} (f : A ⟶ A') (i : Vtx t) :
    HEq (vF (z' := z'') f i) (vF (z' := z'') (covFMap ht hl u hu f) i) := by
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact (vF_zero f).trans (vF_zero _).symm
  · exact (vF_heq f hi).trans ((vF_heq _ hi).trans (vF_heq f hi)).symm

omit hu in
theorem covFFun_id : covFFun ht hl (𝟙 z) (W.id_mem z) = 𝟭 (Ham W t z y) :=
  CategoryTheory.Functor.hext (fun A => covF_id ht hl A) fun A A' f =>
    hamHom_hext rfl rfl (heq_of_eq (covF_id ht hl A)) (heq_of_eq (covF_id ht hl A')) _ _
      fun i => vF_heq_v f i rfl

theorem covFFun_comp {z'' : C} (u' : z' ⟶ z'') (hu' : W u') :
    covFFun ht hl (u ≫ u') (W.comp_mem _ _ hu hu') =
      covFFun ht hl u hu ⋙ covFFun (W := W) (y := y) ht hl u' hu' :=
  CategoryTheory.Functor.hext (fun A => covF_comp ht hl u hu u' hu' A) fun A A' f =>
    hamHom_hext rfl rfl (heq_of_eq (covF_comp ht hl u hu u' hu' A))
      (heq_of_eq (covF_comp ht hl u hu u' hu' A')) _ _ fun i => vF_heq_vF ht hl u hu f i

end Cov

/-! #### Contravariant action: the first sign is `+` -/

section Contra

variable (hl : t.s (fp ht) = true) {z' : C} (u : z ⟶ z')

include hl in
lemma castSucc_ne_zero_of_bwd {p : Fin t.n} (h : t.s p = false) : p.castSucc ≠ 0 := by
  intro h'
  rw [eq_fp_of_castSucc ht h', hl] at h
  exact Bool.noConfusion h

/-- The forward columns of `Q(u) A`: the first one precomposed with `u`. -/
def cfR (A : Ham W t z' y) (p : Fin t.n) (h : t.s p = true) :
    obF A z p.castSucc ⟶ obF A z p.succ :=
  if hp : p = fp ht then
    eqToHom (by subst hp; rw [fp_castSucc ht, obF_zero]) ≫ u ≫
      eqToHom (by subst hp; exact (src_fp ht A).symm) ≫ A.G.map (fwdGen t p h) ≫
      eqToHom (obF_ne A z (Fin.succ_ne_zero p)).symm
  else
    eqToHom (obF_ne A z (fun h' => hp (eq_fp_of_castSucc ht h'))) ≫ A.G.map (fwdGen t p h) ≫
      eqToHom (obF_ne A z (Fin.succ_ne_zero p)).symm

/-- The backward columns of `Q(u) A` (unchanged). -/
def cbR (A : Ham W t z' y) (p : Fin t.n) (h : t.s p = false) :
    obF A z p.succ ⟶ obF A z p.castSucc :=
  eqToHom (obF_ne A z (Fin.succ_ne_zero p)) ≫ A.G.map (bwdGen t p h) ≫
    eqToHom (obF_ne A z (castSucc_ne_zero_of_bwd ht hl h)).symm

lemma cfR_fp (A : Ham W t z' y) (h : t.s (fp ht) = true) :
    cfR ht u A (fp ht) h = eqToHom (by rw [fp_castSucc ht, obF_zero]) ≫
      (u ≫ eqToHom (src_fp ht A).symm ≫ A.G.map (fwdGen t (fp ht) h)) ≫
        eqToHom (obF_ne A z (Fin.succ_ne_zero _)).symm := by
  unfold cfR; rw [dite_eq_left rfl]; simp only [Category.assoc]

lemma cfR_ne (A : Ham W t z' y) {p : Fin t.n} (h : t.s p = true) (hp : p ≠ fp ht) :
    cfR ht u A p h = eqToHom (obF_ne A z (fun h' => hp (eq_fp_of_castSucc ht h'))) ≫
      A.G.map (fwdGen t p h) ≫ eqToHom (obF_ne A z (Fin.succ_ne_zero p)).symm := by
  unfold cfR; rw [dite_eq_right hp]

/-- **`Q(u) A`** for a word starting positively: the first forward column precomposed with
`u : z → z'`, a hammock starting at `z`. -/
def contraF (A : Ham W t z' y) : Ham W t z y where
  G := mkPre (obF A z) (cfR ht u A) (cbR ht hl A)
  src := obF_zero A z
  tgt := (obF_ne A z (last_ne_zero ht)).trans A.tgt
  bwd {i j} e he := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · exact absurd he (by change t.s p ≠ false; rw [h]; exact Bool.noConfusion)
    · change W ((mkPre (obF A z) (cfR ht u A) (cbR ht hl A)).map (bwdGen t p h))
      rw [mkPre_map_bwd]
      exact mem_conj (A.bwd (bwdGen t p h) h) _ _

lemma firstColF_nat {A A' : Ham W t z' y} (f : A ⟶ A') (h : t.s (fp ht) = true) :
    u ≫ eqToHom (src_fp ht A).symm ≫ A.G.map (fwdGen t (fp ht) h) ≫
        (f : HamHom A A').v (fp ht).succ =
      u ≫ eqToHom (src_fp ht A').symm ≫ A'.G.map (fwdGen t (fp ht) h) := by
  have h2 : (f : HamHom A A').v (fp ht).castSucc =
      eqToHom ((src_fp ht A).trans (src_fp ht A').symm) := by
    have e := v_congr f (i := (fp ht).castSucc) (i' := toV (0 : Fin (t.n + 1))) (fp_castSucc ht)
    rw [f.src] at e
    rw [e]; exact eqToHom3 _ _ _ _
  have h1 := (f : HamHom A A').nat (fwdGen t (fp ht) h)
  rw [h2] at h1
  rw [h1]
  simp

/-- **`Q(u)` on arrows** (contravariant case). -/
def contraFMap {A A' : Ham W t z' y} (f : A ⟶ A') : contraF ht hl u A ⟶ contraF ht hl u A' where
  v i := vF f i
  mem i := by
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE]; exact eqToHom_mem _
    · rw [vF_ne f hi]; exact mem_conj ((f : HamHom A A').mem i) _ _
  nat {i j} e := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change (mkPre (obF A z) (cfR ht u A) (cbR ht hl A)).map (fwdGen t p h) ≫ vF f p.succ =
        vF f p.castSucc ≫ (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (fwdGen t p h)
      rw [mkPre_map_fwd, mkPre_map_fwd, vF_ne f (Fin.succ_ne_zero p)]
      by_cases hp : p = fp ht
      · subst hp
        rw [cfR_fp, cfR_fp, vF_fp]
        exact conj_sq3 (X := u ≫ eqToHom (src_fp ht A).symm ≫ A.G.map (fwdGen t (fp ht) h))
          (Y := (f : HamHom A A').v (fp ht).succ)
          (by simpa only [Category.assoc] using firstColF_nat ht u f h) _ _ _ _ _ _ _
      · have hp' : p.castSucc ≠ 0 := fun h' => hp (eq_fp_of_castSucc ht h')
        rw [cfR_ne ht u A h hp, cfR_ne ht u A' h hp, vF_ne f hp']
        exact conj_sq ((f : HamHom A A').nat (fwdGen t p h)) _ _ _ _ _ _ _ _
    · change (mkPre (obF A z) (cfR ht u A) (cbR ht hl A)).map (bwdGen t p h) ≫ vF f p.castSucc =
        vF f p.succ ≫ (mkPre (obF A' z) (cfR ht u A') (cbR ht hl A')).map (bwdGen t p h)
      rw [mkPre_map_bwd, mkPre_map_bwd, vF_ne f (Fin.succ_ne_zero p),
        vF_ne f (castSucc_ne_zero_of_bwd ht hl h)]
      exact conj_sq ((f : HamHom A A').nat (bwdGen t p h)) _ _ _ _ _ _ _ _
  src := by
    change vF f (0 : Fin (t.n + 1)) = _
    rw [vF_zeroE]; rfl
  tgt := by
    change vF f (Fin.last t.n) = _
    rw [vF_ne f (last_ne_zero ht)]
    have := (f : HamHom A A').tgt
    change (f : HamHom A A').v (Fin.last t.n) = _ at this
    rw [this]; exact eqToHom3 _ _ _ _

/-- **`Q(u) : Z_t(z', y) ⥤ Z_t(z, y)`** for a word starting positively. -/
def contraFFun : Ham W t z' y ⥤ Ham W t z y where
  obj := contraF ht hl u
  map := contraFMap ht hl u
  map_id A := by
    apply hom_ext; intro i
    change vF (𝟙 A) i = 𝟙 _
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE]; rfl
    · rw [vF_ne _ hi]; simp
  map_comp f g := by
    apply hom_ext; intro i
    change vF (f ≫ g) i = vF f i ≫ vF g i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, vF_zeroE, vF_zeroE, vF_zeroE, eqToHom_trans]
    · rw [vF_ne _ hi, vF_ne _ hi, vF_ne _ hi]; simp

lemma contraF_id (A : Ham W t z y) : contraF ht hl (𝟙 z) A = A := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obF A z i = A.G.obj i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero]; exact A.src.symm
    · exact obF_ne A z hi
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obF A z) (cfR ht (𝟙 z) A) (cbR ht hl A)).map (fwdGen t p h))
        (A.G.map (fwdGen t p h))
      rw [mkPre_map_fwd]
      by_cases hp : p = fp ht
      · subst hp; rw [cfR_fp]; exact heq_conj_id_comp _ _ _ _
      · rw [cfR_ne ht _ A h hp]; exact heq_conj_self _ _ _
    · change HEq ((mkPre (obF A z) (cfR ht (𝟙 z) A) (cbR ht hl A)).map (bwdGen t p h))
        (A.G.map (bwdGen t p h))
      rw [mkPre_map_bwd]; exact heq_conj_self _ _ _

lemma contraF_comp {z'' : C} (u' : z' ⟶ z'') (A : Ham W t z'' y) :
    contraF ht hl (u ≫ u') A = contraF ht hl u (contraF ht hl u' A) := by
  apply Ham.ext
  apply pre_hext
  · intro i
    change obF A z i = obF (contraF ht hl u' A) z i
    by_cases hi : (show Fin (t.n + 1) from i) = 0
    · rw [show i = (0 : Fin (t.n + 1)) from hi, obF_zero, obF_zero]
    · rw [obF_ne _ _ hi, obF_ne _ _ hi]
      exact (obF_ne A z' hi).symm
  · intro i j e
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · change HEq ((mkPre (obF A z) (cfR ht (u ≫ u') A) (cbR ht hl A)).map (fwdGen t p h))
        ((mkPre (obF (contraF ht hl u' A) z) (cfR ht u (contraF ht hl u' A))
          (cbR ht hl (contraF ht hl u' A))).map (fwdGen t p h))
      rw [mkPre_map_fwd, mkPre_map_fwd]
      by_cases hp : p = fp ht
      · subst hp
        rw [cfR_fp, cfR_fp]
        change HEq _ (eqToHom _ ≫ (u ≫ eqToHom _ ≫ (mkPre (obF A z') (cfR ht u' A)
          (cbR ht hl A)).map (fwdGen t (fp ht) h)) ≫ eqToHom _)
        rw [mkPre_map_fwd, cfR_fp]
        refine (heq_conj_self _ _ _).trans (HEq.trans ?_
          (heq_comp_conj_conj _ _ _ _ _ _ _ rfl).symm)
        simp only [Category.assoc, eqToHom_refl, Category.id_comp]; rfl
      · rw [cfR_ne ht _ A h hp, cfR_ne ht _ _ h hp]
        change HEq _ (eqToHom _ ≫ (mkPre (obF A z') (cfR ht u' A) (cbR ht hl A)).map
          (fwdGen t p h) ≫ eqToHom _)
        rw [mkPre_map_fwd, cfR_ne ht _ A h hp]
        exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm
    · change HEq ((mkPre (obF A z) (cfR ht (u ≫ u') A) (cbR ht hl A)).map (bwdGen t p h))
        ((mkPre (obF (contraF ht hl u' A) z) (cfR ht u (contraF ht hl u' A))
          (cbR ht hl (contraF ht hl u' A))).map (bwdGen t p h))
      rw [mkPre_map_bwd, mkPre_map_bwd]
      unfold cbR
      change HEq _ (eqToHom _ ≫ (mkPre (obF A z') (cfR ht u' A) (cbR ht hl A)).map
          (bwdGen t p h) ≫ eqToHom _)
      rw [mkPre_map_bwd]
      unfold cbR
      exact (heq_conj_self _ _ _).trans (heq_conj_conj _ _ _ _ _).symm

lemma vF_heq_vFc {z'' : C} {A A' : Ham W t z' y} (f : A ⟶ A') (i : Vtx t) :
    HEq (vF (z' := z'') f i) (vF (z' := z'') (contraFMap ht hl u f) i) := by
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    exact (vF_zero f).trans (vF_zero _).symm
  · exact (vF_heq f hi).trans ((vF_heq _ hi).trans (vF_heq f hi)).symm

theorem contraFFun_id : contraFFun ht hl (𝟙 z) = 𝟭 (Ham W t z y) :=
  CategoryTheory.Functor.hext (fun A => contraF_id ht hl A) fun A A' f =>
    hamHom_hext rfl rfl (heq_of_eq (contraF_id ht hl A)) (heq_of_eq (contraF_id ht hl A')) _ _
      fun i => vF_heq_v f i rfl

theorem contraFFun_comp {z'' : C} (u' : z' ⟶ z'') :
    contraFFun ht hl (u ≫ u') = contraFFun (W := W) (y := y) ht hl u' ⋙ contraFFun ht hl u :=
  CategoryTheory.Functor.hext (fun A => contraF_comp ht hl u u' A) fun A A' f =>
    hamHom_hext rfl rfl (heq_of_eq (contraF_comp ht hl u u' A))
      (heq_of_eq (contraF_comp ht hl u u' A')) _ _ fun i => vF_heq_vFc ht hl u' f i

end Contra

end First

/-! ### The endpoint functors on `W` -/

variable (W) in
/-- The marked arrows as a category. -/
abbrev WCat : Type u := WideSubcategory W

section Functors

variable (s : SWord) (hs : 0 < s.n) (x : C)

/-- **`P = Z_s(x, -) : W ⥤ Cat`** for a word ending with `+`. -/
def Pcov (hl : s.s (lp hs) = true) : WCat W ⥤ Cat.{v, max u v} where
  obj z := Cat.of (Ham W s x z.obj)
  map u := (covLFun hs hl u.hom).toCatHom
  map_id z := by
    change (covLFun hs hl (𝟙 z.obj)).toCatHom = _
    rw [covLFun_id]; rfl
  map_comp u u' := by
    change (covLFun hs hl (u.hom ≫ u'.hom)).toCatHom = _
    rw [covLFun_comp]; rfl

/-- **`P = Z_s(x, -) : Wᵒᵖ ⥤ Cat`** for a word ending with `-`. -/
def Pcontra (hl : s.s (lp hs) = false) : (WCat W)ᵒᵖ ⥤ Cat.{v, max u v} where
  obj z := Cat.of (Ham W s x z.unop.obj)
  map u := (contraLFun hs hl u.unop.hom u.unop.property).toCatHom
  map_id z := by
    change (contraLFun hs hl (𝟙 z.unop.obj) (W.id_mem _)).toCatHom = _
    rw [contraLFun_id]; rfl
  map_comp u u' := by
    change (contraLFun hs hl (u'.unop.hom ≫ u.unop.hom) (W.comp_mem _ _ u'.unop.property
      u.unop.property)).toCatHom = _
    rw [contraLFun_comp]; rfl

variable (t : SWord) (ht : 0 < t.n) (y : C)

/-- **`Q = Z_t(-, y) : W ⥤ Cat`** for a word starting with `-`. -/
def Qcov (hl : t.s (fp ht) = false) : WCat W ⥤ Cat.{v, max u v} where
  obj z := Cat.of (Ham W t z.obj y)
  map u := (covFFun ht hl u.hom u.property).toCatHom
  map_id z := by
    change (covFFun ht hl (𝟙 z.obj) (W.id_mem _)).toCatHom = _
    rw [covFFun_id]; rfl
  map_comp u u' := by
    change (covFFun ht hl (u.hom ≫ u'.hom) (W.comp_mem _ _ u.property u'.property)).toCatHom = _
    rw [covFFun_comp]; rfl

/-- **`Q = Z_t(-, y) : Wᵒᵖ ⥤ Cat`** for a word starting with `+`. -/
def Qcontra (hl : t.s (fp ht) = true) : (WCat W)ᵒᵖ ⥤ Cat.{v, max u v} where
  obj z := Cat.of (Ham W t z.unop.obj y)
  map u := (contraFFun ht hl u.unop.hom).toCatHom
  map_id z := by
    change (contraFFun ht hl (𝟙 z.unop.obj)).toCatHom = _
    rw [contraFFun_id]; rfl
  map_comp u u' := by
    change (contraFFun ht hl (u'.unop.hom ≫ u.unop.hom)).toCatHom = _
    rw [contraFFun_comp]; rfl

end Functors

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
