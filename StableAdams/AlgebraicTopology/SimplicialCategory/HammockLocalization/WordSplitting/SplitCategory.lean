module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.Gluing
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
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The split category and the isomorphism `Z_{st}(x, y) ≅ Spl`

An object of `Z_{st}(x,y)` splits uniquely at
the middle object `z` into its two words; an arrow splits into the two collections of vertical
squares and the middle marked arrow `u : z → z'`.

* `SObj W s t x y`, `SHom`: triples `(z, B ∈ Z_s(x,z), A ∈ Z_t(z,y))`; arrows `(u, b, a)` with
  `u : z → z'` in `W` and vertical `W`-families `b`, `a` with identities at `x`, `y` and `u` at the
  cut.
* `splitF`, `glueF` and `splitF_comp_glueF : splitF ⋙ glueF = 𝟭`,
  `glueF_comp_splitF : glueF ⋙ splitF = 𝟭` (**an isomorphism of categories**).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]
  (s t : SWord) (x y : C)

/-- Objects of the split category: `(z, B ∈ Z_s(x,z), A ∈ Z_t(z,y))`. -/
structure SObj where
  /-- The middle object. -/
  z : C
  /-- The left hammock. -/
  B : Ham W s x z
  /-- The right hammock. -/
  A : Ham W t z y

variable {W s t x y}

lemma SObj.ext' {X Y : SObj W s t x y} (hz : X.z = Y.z) (hB : HEq X.B Y.B) (hA : HEq X.A Y.A) :
    X = Y := by
  cases X; cases Y
  dsimp at hz
  subst hz
  cases hB; cases hA
  rfl

/-- Arrows of the split category. -/
@[ext]
structure SHom (X Y : SObj W s t x y) where
  u : X.z ⟶ Y.z
  hu : W u
  vb : ∀ a : Vtx s, X.B.G.obj a ⟶ Y.B.G.obj a
  mb : ∀ a, W (vb a)
  nb : ∀ {i j : Vtx s} (e : i ⟶ j), X.B.G.map e ≫ vb j = vb i ≫ Y.B.G.map e
  sb : vb (toV 0) = eqToHom (X.B.src.trans Y.B.src.symm)
  tb : vb (toV (Fin.last s.n)) = eqToHom X.B.tgt ≫ u ≫ eqToHom Y.B.tgt.symm
  va : ∀ b : Vtx t, X.A.G.obj b ⟶ Y.A.G.obj b
  ma : ∀ b, W (va b)
  na : ∀ {i j : Vtx t} (e : i ⟶ j), X.A.G.map e ≫ va j = va i ≫ Y.A.G.map e
  sa : va (toV 0) = eqToHom X.A.src ≫ u ≫ eqToHom Y.A.src.symm
  ta : va (toV (Fin.last t.n)) = eqToHom (X.A.tgt.trans Y.A.tgt.symm)

instance : Category (SObj W s t x y) where
  Hom := SHom
  id X := ⟨𝟙 _, W.id_mem _, fun _ => 𝟙 _, fun _ => W.id_mem _, fun _ => by simp, by simp,
    by simp, fun _ => 𝟙 _, fun _ => W.id_mem _, fun _ => by simp, by simp, by simp⟩
  comp f g := ⟨f.u ≫ g.u, W.comp_mem _ _ f.hu g.hu, fun a => f.vb a ≫ g.vb a,
    fun a => W.comp_mem _ _ (f.mb a) (g.mb a),
    fun e => by rw [reassoc_of% f.nb e, g.nb e, Category.assoc],
    by rw [f.sb, g.sb, eqToHom_trans], by rw [f.tb, g.tb]; simp,
    fun b => f.va b ≫ g.va b, fun b => W.comp_mem _ _ (f.ma b) (g.ma b),
    fun e => by rw [reassoc_of% f.na e, g.na e, Category.assoc],
    by rw [f.sa, g.sa]; simp, by rw [f.ta, g.ta, eqToHom_trans]⟩
  id_comp f := SHom.ext (Category.id_comp _) (funext fun _ => Category.id_comp _)
    (funext fun _ => Category.id_comp _)
  comp_id f := SHom.ext (Category.comp_id _) (funext fun _ => Category.comp_id _)
    (funext fun _ => Category.comp_id _)
  assoc f g h := SHom.ext (Category.assoc _ _ _) (funext fun _ => Category.assoc _ _ _)
    (funext fun _ => Category.assoc _ _ _)

@[simp] lemma SHom.id_u (X : SObj W s t x y) : (𝟙 X : SHom X X).u = 𝟙 _ := rfl
@[simp] lemma SHom.id_vb (X : SObj W s t x y) (a) : (𝟙 X : SHom X X).vb a = 𝟙 _ := rfl
@[simp] lemma SHom.id_va (X : SObj W s t x y) (b) : (𝟙 X : SHom X X).va b = 𝟙 _ := rfl
@[simp] lemma SHom.comp_u {X Y Z : SObj W s t x y} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : SHom X Z).u = (f : SHom X Y).u ≫ (g : SHom Y Z).u := rfl
@[simp] lemma SHom.comp_vb {X Y Z : SObj W s t x y} (f : X ⟶ Y) (g : Y ⟶ Z) (a) :
    (f ≫ g : SHom X Z).vb a = (f : SHom X Y).vb a ≫ (g : SHom Y Z).vb a := rfl
@[simp] lemma SHom.comp_va {X Y Z : SObj W s t x y} (f : X ⟶ Y) (g : Y ⟶ Z) (b) :
    (f ≫ g : SHom X Z).va b = (f : SHom X Y).va b ≫ (g : SHom Y Z).va b := rfl

lemma SHom.eqToHom_u {X Y : SObj W s t x y} (h : X = Y) :
    (eqToHom h : SHom X Y).u = eqToHom (congrArg SObj.z h) := by subst h; rfl
lemma SHom.eqToHom_vb {X Y : SObj W s t x y} (h : X = Y) (a : Vtx s) :
    (eqToHom h : SHom X Y).vb a = eqToHom (congrArg (fun X : SObj W s t x y => X.B.G.obj a) h) := by
  subst h; rfl
lemma SHom.eqToHom_va {X Y : SObj W s t x y} (h : X = Y) (b : Vtx t) :
    (eqToHom h : SHom X Y).va b = eqToHom (congrArg (fun X : SObj W s t x y => X.A.G.obj b) h) := by
  subst h; rfl

lemma SHom.ext' {X Y : SObj W s t x y} {f g : X ⟶ Y} (hu : (f : SHom X Y).u = (g : SHom X Y).u)
    (hb : ∀ a, (f : SHom X Y).vb a = (g : SHom X Y).vb a)
    (ha : ∀ b, (f : SHom X Y).va b = (g : SHom X Y).va b) : f = g :=
  SHom.ext hu (funext hb) (funext ha)

/-! ### Membership of conjugates -/

omit [W.IsMultiplicative] in
lemma mem_conj {X X' Y Y' : C} {f : X ⟶ Y} (hf : W f) (a : X' = X) (b : Y = Y') :
    W (eqToHom a ≫ f ≫ eqToHom b) := by
  subst a b; simpa using hf

/-! ### Splitting -/

lemma sign_ιl {i j : Vtx s} (e : i ⟶ j) : sign ((ιl s t).map e) = sign e := by
  change (cat s t).s (pl s t _) = _
  rw [sign_pl]; rfl

lemma sign_ιr {i j : Vtx t} (e : i ⟶ j) : sign ((ιr s t).map e) = sign e := by
  change (cat s t).s (pr s t _) = _
  rw [sign_pr]; rfl

variable (s t) in
/-- The left part of a hammock of `st`. -/
def resS (X : Ham W (cat s t) x y) : Ham W s x (X.G.obj (vl s t (Fin.last s.n))) where
  G := ιl s t ⋙q X.G
  src := (congrArg X.G.obj (vl_zero s t)).trans X.src
  tgt := rfl
  bwd e he := X.bwd ((ιl s t).map e) (by rw [sign_ιl]; exact he)

variable (s t) in
/-- The right part of a hammock of `st`. -/
def resT (X : Ham W (cat s t) x y) : Ham W t (X.G.obj (vl s t (Fin.last s.n))) y where
  G := ιr s t ⋙q X.G
  src := congrArg X.G.obj (vl_last_eq_vr_zero s t).symm
  tgt := (congrArg X.G.obj (vr_last s t)).trans X.tgt
  bwd e he := X.bwd ((ιr s t).map e) (by rw [sign_ιr]; exact he)

lemma v_congr' {w : SWord} {x' y' : C} {A B : Ham W w x' y'} (f : A ⟶ B) {i i' : Vtx w}
    (h : i = i') : (f : HamHom A B).v i = eqToHom (congrArg A.G.obj h) ≫
      (f : HamHom A B).v i' ≫ eqToHom (congrArg B.G.obj h.symm) := by
  subst h; simp

variable (W s t x y) in
/-- **Splitting at the middle object.** -/
def splitF : Ham W (cat s t) x y ⥤ SObj W s t x y where
  obj X := ⟨_, resS s t X, resT s t X⟩
  map {X Y} f :=
    { u := (f : HamHom X Y).v (vl s t (Fin.last s.n))
      hu := f.mem _
      vb := fun a => (f : HamHom X Y).v (vl s t a)
      mb := fun _ => f.mem _
      nb := fun e => f.nat ((ιl s t).map e)
      sb := by
        refine (v_congr' f (show (vl s t (toV 0) : Vtx (cat s t)) = toV 0 from
          vl_zero s t)).trans ?_
        rw [f.src]
        simp [resS]
        rfl
      tb := v_congr' f rfl
      va := fun b => (f : HamHom X Y).v (vr s t b)
      ma := fun _ => f.mem _
      na := fun e => f.nat ((ιr s t).map e)
      sa := v_congr' f (show (vr s t (toV 0) : Vtx (cat s t)) = vl s t (Fin.last s.n) from
        (vl_last_eq_vr_zero s t).symm)
      ta := by
        refine (v_congr' f (show (vr s t (toV (Fin.last t.n)) : Vtx (cat s t)) =
          toV (Fin.last (cat s t).n) from vr_last s t)).trans ?_
        rw [f.tgt]
        simp [resT]
        rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Gluing -/

variable (X : SObj W s t x y)

lemma hzX : X.B.G.obj (toV (Fin.last s.n)) = X.A.G.obj (toV 0) := X.B.tgt.trans X.A.src.symm

/-- The glued hammock. -/
def glueObj : Ham W (cat s t) x y where
  G := glueG (hzX X)
  src := (gob_l X.B.G X.A.G 0).trans X.B.src
  tgt := ((congrArg (gob X.B.G X.A.G) (vr_last s t).symm).trans (gob_r (hzX X) _)).trans X.A.tgt
  bwd {i j} e he := by
    obtain ⟨p, ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩⟩ := e
    · exact absurd (hs.symm.trans he) Bool.noConfusion
    · change W ((mkPre _ (gcf (hzX X)) (gcb (hzX X))).map (bwdGen (cat s t) p hs))
      rw [mkPre_map_bwd]
      unfold gcb
      split_ifs with hp
      · exact mem_conj (X.B.bwd (bwdGen s ⟨p.val, hp⟩ _) (by
          show s.s ⟨p.val, hp⟩ = false
          rw [← sign_pl s t]; exact hs)) _ _
      · have hr : p.val - s.n < t.n := by have := p.2; simp [cat] at this; omega
        have hpr : pr s t ⟨p.val - s.n, hr⟩ = p := Fin.ext (by simp; omega)
        exact mem_conj (X.A.bwd (bwdGen t ⟨p.val - s.n, hr⟩ _) (by
          show t.s ⟨p.val - s.n, hr⟩ = false
          rw [← sign_pr s t, hpr]; exact hs)) _ _

lemma gob_le {i : Fin ((cat s t).n + 1)} (h : i.val ≤ s.n) :
    gob X.B.G X.A.G i = X.B.G.obj (toV ⟨i.val, by omega⟩) := by
  unfold gob; rw [dite_eq_left h]

lemma gob_gt {i : Fin ((cat s t).n + 1)} (h : ¬ i.val ≤ s.n) :
    gob X.B.G X.A.G i = X.A.G.obj (toV ⟨i.val - s.n, by have := lt_cat i; omega⟩) := by
  unfold gob; rw [dite_eq_right h]

/-! ### Columns of the glued prefunctor on the two halves -/

section Cols

variable {Bq : Vtx s ⥤q C} {Aq : Vtx t ⥤q C} (hz : Bq.obj (toV (Fin.last s.n)) = Aq.obj (toV 0))

omit [W.IsMultiplicative] in
lemma gcf_pl (q : Fin s.n) (h : (cat s t).s (pl s t q) = true) (h' : s.s q = true) :
    gcf hz (pl s t q) h = eqToHom (gob_l Bq Aq q.castSucc) ≫ Bq.map (fwdGen s q h') ≫
      eqToHom (gob_l Bq Aq q.succ).symm := by
  unfold gcf; rw [dite_eq_left (show (pl s t q).val < s.n from q.2)]
  rfl

omit [W.IsMultiplicative] in
lemma gcb_pl (q : Fin s.n) (h : (cat s t).s (pl s t q) = false) (h' : s.s q = false) :
    gcb hz (pl s t q) h = eqToHom (gob_l Bq Aq q.succ) ≫ Bq.map (bwdGen s q h') ≫
      eqToHom (gob_l Bq Aq q.castSucc).symm := by
  unfold gcb; rw [dite_eq_left (show (pl s t q).val < s.n from q.2)]
  rfl

omit [W.IsMultiplicative] in
lemma gcf_pr (r : Fin t.n) (h : (cat s t).s (pr s t r) = true) (h' : t.s r = true) :
    gcf hz (pr s t r) h = eqToHom (gob_r hz r.castSucc) ≫ Aq.map (fwdGen t r h') ≫
      eqToHom (gob_r hz r.succ).symm := by
  unfold gcf; rw [dite_eq_right (by simp)]
  dsimp only
  rw [map_fwd_congr Aq (show (⟨(pr s t r).val - s.n, by simp⟩ : Fin t.n) = r from
    Fin.ext (by simp)) _ h']
  exact conj_eq _ _ _ _ _ _ _

omit [W.IsMultiplicative] in
lemma gcb_pr (r : Fin t.n) (h : (cat s t).s (pr s t r) = false) (h' : t.s r = false) :
    gcb hz (pr s t r) h = eqToHom (gob_r hz r.succ) ≫ Aq.map (bwdGen t r h') ≫
      eqToHom (gob_r hz r.castSucc).symm := by
  unfold gcb; rw [dite_eq_right (by simp)]
  dsimp only
  rw [map_bwd_congr Aq (show (⟨(pr s t r).val - s.n, by simp⟩ : Fin t.n) = r from
    Fin.ext (by simp)) _ h']
  exact conj_eq _ _ _ _ _ _ _

end Cols

/-! ### Conjugation lemmas -/

omit [W.IsMultiplicative] in
lemma conj_sq {P Q P' Q' : C} {F : P ⟶ Q} {G : P ⟶ P'} {G' : Q ⟶ Q'} {F' : P' ⟶ Q'}
    (h : F ≫ G' = G ≫ F') {P₀ Q₀ P₀' Q₀' : C} (a : P₀ = P) (b : Q = Q₀) (b' : Q₀ = Q)
    (c : Q' = Q₀') (a' : P₀ = P) (d : P' = P₀') (d' : P₀' = P') (c' : Q' = Q₀') :
    (eqToHom a ≫ F ≫ eqToHom b) ≫ (eqToHom b' ≫ G' ≫ eqToHom c) =
      (eqToHom a' ≫ G ≫ eqToHom d) ≫ (eqToHom d' ≫ F' ≫ eqToHom c') := by
  subst a b c d; simpa using h

omit [W.IsMultiplicative] in
lemma heq_conj {P Q P' Q' : C} {f : P ⟶ Q} {g : P' ⟶ Q'} (a : P = P') (b : Q' = Q)
    (h : f = eqToHom a ≫ g ≫ eqToHom b) : HEq f g :=
  (conj_eqToHom_iff_heq' f g a b).1 h

omit [W.IsMultiplicative] in
lemma eq_eqToHom_of_heq {P Q P' Q' : C} {f : P ⟶ Q} (p : P' = Q') (q : P = Q) (hP : P = P')
    (hQ : Q = Q') (h : HEq f (eqToHom p)) : f = eqToHom q := by
  subst hP hQ; cases h; rfl

variable {X Y : SObj W s t x y} (f : X ⟶ Y)

lemma vb_heq {a a' : Vtx s} (h : a = a') : HEq ((f : SHom X Y).vb a) ((f : SHom X Y).vb a') := by
  subst h; rfl

lemma va_heq {b b' : Vtx t} (h : b = b') : HEq ((f : SHom X Y).va b) ((f : SHom X Y).va b') := by
  subst h; rfl

lemma vb_last_heq : HEq ((f : SHom X Y).vb (toV (Fin.last s.n))) (f : SHom X Y).u :=
  heq_conj _ _ f.tb

lemma va_zero_heq : HEq ((f : SHom X Y).va (toV 0)) (f : SHom X Y).u :=
  heq_conj _ _ f.sa

/-! ### Gluing arrows -/

/-- Vertical arrows of the glued arrow. -/
def gvert (i : Fin ((cat s t).n + 1)) : gob X.B.G X.A.G i ⟶ gob Y.B.G Y.A.G i :=
  if h : i.val ≤ s.n then
    eqToHom (gob_le X h) ≫ (f : SHom X Y).vb (toV ⟨i.val, by omega⟩) ≫ eqToHom (gob_le Y h).symm
  else
    eqToHom (gob_gt X h) ≫ (f : SHom X Y).va (toV ⟨i.val - s.n, by have := lt_cat i; omega⟩) ≫
      eqToHom (gob_gt Y h).symm

lemma gvert_heq_l (a : Fin (s.n + 1)) : HEq (gvert f (vl s t a)) ((f : SHom X Y).vb a) := by
  unfold gvert
  rw [dite_eq_left (show (vl s t a).val ≤ s.n from Nat.lt_succ_iff.1 a.2)]
  exact heq_conj _ _ rfl

lemma gvert_heq_r (b : Fin (t.n + 1)) : HEq (gvert f (vr s t b)) ((f : SHom X Y).va b) := by
  unfold gvert
  by_cases hb : b.val = 0
  · rw [dite_eq_left (show (vr s t b).val ≤ s.n by simp [hb])]
    refine (heq_conj _ _ rfl).trans ?_
    refine (vb_heq f (show (toV ⟨(vr s t b).val, by simp [hb]⟩ : Vtx s) = toV (Fin.last s.n) from
      Fin.ext (by simp [hb]))).trans ?_
    refine (vb_last_heq f).trans ?_
    refine (va_zero_heq f).symm.trans ?_
    exact va_heq f (Fin.ext (by simp [hb]))
  · rw [dite_eq_right (show ¬ (vr s t b).val ≤ s.n from fun h' => hb (by
      have : s.n + b.val ≤ s.n := h'
      omega))]
    refine (heq_conj _ _ rfl).trans ?_
    exact va_heq f (Fin.ext (by simp))

lemma gvert_heq_congr {i i' : Fin ((cat s t).n + 1)} (h : i = i') : HEq (gvert f i) (gvert f i') := by
  subst h; rfl

lemma gvert_mem (i : Fin ((cat s t).n + 1)) : W (gvert f i) := by
  unfold gvert
  split_ifs
  · exact mem_conj (f.mb _) _ _
  · exact mem_conj (f.ma _) _ _

lemma gvert_l (a : Fin (s.n + 1)) :
    gvert f (vl s t a) = eqToHom (gob_l _ _ a) ≫ (f : SHom X Y).vb a ≫ eqToHom (gob_l _ _ a).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (gvert_heq_l f a)

lemma gvert_r (b : Fin (t.n + 1)) :
    gvert f (vr s t b) = eqToHom (gob_r (hzX X) b) ≫ (f : SHom X Y).va b ≫
      eqToHom (gob_r (hzX Y) b).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (gvert_heq_r f b)

/-- **The glued arrow.** -/
def glueMap : HamHom (glueObj X) (glueObj Y) where
  v i := gvert f i
  mem i := gvert_mem f i
  nat {i j} e := by
    obtain ⟨p, ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩⟩ := e
    · change (mkPre _ (gcf (hzX X)) (gcb (hzX X))).map (fwdGen (cat s t) p hs) ≫ gvert f p.succ =
        gvert f p.castSucc ≫ (mkPre _ (gcf (hzX Y)) (gcb (hzX Y))).map (fwdGen (cat s t) p hs)
      rw [mkPre_map_fwd, mkPre_map_fwd]
      rcases pos_cases s t p with ⟨q, rfl⟩ | ⟨r, rfl⟩
      · have h' : s.s q = true := by rw [← sign_pl s t]; exact hs
        change _ ≫ gvert f (vl s t q.succ) = gvert f (vl s t q.castSucc) ≫ _
        rw [gcf_pl _ q hs h', gcf_pl _ q hs h', gvert_l, gvert_l]
        exact conj_sq (f.nb (fwdGen s q h')) _ _ _ _ _ _ _ _
      · have h' : t.s r = true := by rw [← sign_pr s t]; exact hs
        change _ ≫ gvert f (vr s t r.succ) = gvert f (vr s t r.castSucc) ≫ _
        rw [gcf_pr _ r hs h', gcf_pr _ r hs h', gvert_r, gvert_r]
        exact conj_sq (f.na (fwdGen t r h')) _ _ _ _ _ _ _ _
    · change (mkPre _ (gcf (hzX X)) (gcb (hzX X))).map (bwdGen (cat s t) p hs) ≫
          gvert f p.castSucc =
        gvert f p.succ ≫ (mkPre _ (gcf (hzX Y)) (gcb (hzX Y))).map (bwdGen (cat s t) p hs)
      rw [mkPre_map_bwd, mkPre_map_bwd]
      rcases pos_cases s t p with ⟨q, rfl⟩ | ⟨r, rfl⟩
      · have h' : s.s q = false := by rw [← sign_pl s t]; exact hs
        change _ ≫ gvert f (vl s t q.castSucc) = gvert f (vl s t q.succ) ≫ _
        rw [gcb_pl _ q hs h', gcb_pl _ q hs h', gvert_l, gvert_l]
        exact conj_sq (f.nb (bwdGen s q h')) _ _ _ _ _ _ _ _
      · have h' : t.s r = false := by rw [← sign_pr s t]; exact hs
        change _ ≫ gvert f (vr s t r.castSucc) = gvert f (vr s t r.succ) ≫ _
        rw [gcb_pr _ r hs h', gcb_pr _ r hs h', gvert_r, gvert_r]
        exact conj_sq (f.na (bwdGen t r h')) _ _ _ _ _ _ _ _
  src := by
    refine eq_eqToHom_of_heq (X.B.src.trans Y.B.src.symm) _ (gob_l X.B.G X.A.G 0)
      (gob_l Y.B.G Y.A.G 0) ?_
    refine (gvert_heq_congr f (show (toV 0 : Vtx (cat s t)) = vl s t 0 from Fin.ext rfl)).trans ?_
    refine (gvert_heq_l f 0).trans ?_
    exact heq_of_eq f.sb
  tgt := by
    refine eq_eqToHom_of_heq (X.A.tgt.trans Y.A.tgt.symm) _
      ((congrArg (gob X.B.G X.A.G) (vr_last s t).symm).trans (gob_r (hzX X) (Fin.last t.n)))
      ((congrArg (gob Y.B.G Y.A.G) (vr_last s t).symm).trans (gob_r (hzX Y) (Fin.last t.n))) ?_
    refine (gvert_heq_congr f (show (toV (Fin.last (cat s t).n) : Vtx (cat s t)) =
      vr s t (Fin.last t.n) from (vr_last s t).symm)).trans ?_
    refine (gvert_heq_r f _).trans ?_
    exact heq_of_eq f.ta

variable (W s t x y) in
/-- **Gluing at the middle object.** -/
def glueF : SObj W s t x y ⥤ Ham W (cat s t) x y where
  obj := glueObj
  map f := glueMap f
  map_id X := by
    ext i
    change gvert (𝟙 X) i = 𝟙 _
    unfold gvert; split_ifs <;> simp
  map_comp f g := by
    ext i
    change gvert (f ≫ g) i = gvert f i ≫ gvert g i
    unfold gvert; split_ifs <;> simp

/-- **`glue ∘ split = 1`.** -/
theorem splitF_comp_glueF : splitF W s t x y ⋙ glueF W s t x y = 𝟭 _ := by
  fapply CategoryTheory.Functor.ext
  · intro X
    exact Ham.ext (res_glue X.G)
  · intro X Y f
    ext i
    rw [comp_v, comp_v, eqToHom_v, eqToHom_v]
    change gvert ((splitF W s t x y).map f) i = _
    refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
    rcases vtx_cases s t i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact gvert_heq_l _ a
    · exact gvert_heq_r _ b

/-- **`split ∘ glue = 1`.** -/
theorem glueF_comp_splitF : glueF W s t x y ⋙ splitF W s t x y = 𝟭 _ := by
  have hz : ∀ X : SObj W s t x y, gob X.B.G X.A.G (vl s t (Fin.last s.n)) = X.z := fun X =>
    (gob_l _ _ _).trans X.B.tgt
  fapply CategoryTheory.Functor.ext
  · intro X
    exact SObj.ext' (hz X) (ham_heq rfl (hz X) (glue_l _)) (ham_heq (hz X) rfl (glue_r _))
  · intro X Y f
    refine SHom.ext' ?_ (fun a => ?_) (fun b => ?_)
    · rw [SHom.comp_u, SHom.comp_u, SHom.eqToHom_u, SHom.eqToHom_u]
      change gvert f (vl s t (Fin.last s.n)) = _
      exact (conj_eqToHom_iff_heq' _ _ _ _).2 ((gvert_heq_l f _).trans (vb_last_heq f))
    · rw [SHom.comp_vb, SHom.comp_vb, SHom.eqToHom_vb, SHom.eqToHom_vb]
      change gvert f (vl s t a) = _
      exact (conj_eqToHom_iff_heq' _ _ _ _).2 (gvert_heq_l f a)
    · rw [SHom.comp_va, SHom.comp_va, SHom.eqToHom_va, SHom.eqToHom_va]
      change gvert f (vr s t b) = _
      exact (conj_eqToHom_iff_heq' _ _ _ _).2 (gvert_heq_r f b)

end StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
