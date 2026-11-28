module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidImage
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Coordinates
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Continuity of the forward May rigid resets

For continuous fixed-smash action data, the resets `r_S` (grade basepoints at the `ε_{I,S}`
coordinates, all labels kept) are continuous internal functors on the forward May category
`𝓜_I(A)`, with `r_S r_T = r_{S ∩ T}` and `r_A = 1`; pointed maps intertwine `r_S` and `r_{d_I(S)}`;
the fixed-record subcategories are the full subcategories on objects whose singleton coordinates
outside `S` are basepoints.

The proof uses that an arrow of the action category is determined by its source and its label,
and that labels of identities, composites, tensors and symmetries are `1`, products, tensors and the
fixed symmetry labels: a coherent record with new points and the same labels is again coherent as
soon as its comparisons have the right targets.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset KBar

namespace FixedSmashData

variable (P : FixedSmashData.{u})

instance instTopMor : TopologicalSpace P.Mor := P.toKArrowCat.topMor
instance instTopOb : TopologicalSpace P.Ob := P.toKArrowCat.topOb

/-! ### The label calculus -/

/-- The arrow with coordinates `(k, x, g)`. -/
def mkMor (k : ℕ) (x : P.V k) (g : P.M k) : P.Mor :=
  P.morEquiv.symm ⟨k, show KSpace (P.V k × P.M k) from (x, g)⟩

lemma morEquiv_mkMor (k : ℕ) (x : P.V k) (g : P.M k) :
    P.morEquiv (P.mkMor k x g) = ⟨k, show KSpace (P.V k × P.M k) from (x, g)⟩ :=
  P.morEquiv.apply_symm_apply _

lemma labelAt_congr {m m' : P.Mor} (h : m = m') {k : ℕ} (e : P.morGrade m = k) (e' : P.morGrade m' = k) :
    P.labelAt m e = P.labelAt m' e' := by subst h; rfl

lemma labelAt_mkMor (k : ℕ) (x : P.V k) (g : P.M k) (e : P.morGrade (P.mkMor k x g) = k) :
    P.labelAt (P.mkMor k x g) e = g :=
  P.labelAt_eq _ (P.morEquiv_mkMor k x g) e

lemma labelAt_ident (a : P.Ob) {k : ℕ} (e : P.morGrade (P.ident a) = k) : P.labelAt (P.ident a) e = 1 := by
  have h := P.ident_eq a
  have hk : (P.obEquiv a).1 = k := (congrArg Sigma.fst h).symm.trans e
  rcases hh : P.obEquiv a with ⟨i, x⟩
  rw [hh] at h hk
  change i = k at hk
  subst hk
  exact P.labelAt_eq _ h e

lemma labelAt_comp (f g : P.Mor) (h : P.tgt f = P.src g) {k : ℕ} (e : P.morGrade (P.comp f g h) = k)
    (e₁ : P.morGrade f = k) (e₂ : P.morGrade g = k) :
    P.labelAt (P.comp f g h) e = P.labelAt f e₁ * P.labelAt g e₂ := by
  obtain ⟨i, x, a, hf⟩ := P.exists_coords f
  obtain ⟨j, y, b, hg⟩ := P.exists_coords g
  have hi : i = k := (congrArg Sigma.fst hf).symm.trans e₁
  have hj : j = k := (congrArg Sigma.fst hg).symm.trans e₂
  subst hi hj
  rw [P.labelAt_eq f hf, P.labelAt_eq g hg]
  exact P.labelAt_eq _ (P.morEquiv_comp' f g h hf hg) e

lemma labelAt_tensorMor (f g : P.Mor) {i j : ℕ} (e : P.morGrade (P.tensorMor f g) = i + j)
    (e₁ : P.morGrade f = i) (e₂ : P.morGrade g = j) :
    P.labelAt (P.tensorMor f g) e = P.tM i j (P.labelAt f e₁) (P.labelAt g e₂) := by
  obtain ⟨i', x, a, hf⟩ := P.exists_coords f
  obtain ⟨j', y, b, hg⟩ := P.exists_coords g
  have hi : i' = i := (congrArg Sigma.fst hf).symm.trans e₁
  have hj : j' = j := (congrArg Sigma.fst hg).symm.trans e₂
  subst hi hj
  rw [P.labelAt_eq f hf, P.labelAt_eq g hg]
  refine P.labelAt_eq (x := P.tV _ _ x y) _ ?_ e
  rw [P.tensorMor_eq, hf, hg]

lemma labelAt_sym (a b : P.Ob) {i j : ℕ} (ha : P.grade a = i) (hb : P.grade b = j)
    (e : P.morGrade (P.sym a b) = i + j) : P.labelAt (P.sym a b) e = (P.s i j : P.M (i + j)) := by
  have h := P.sym_eq a b
  rcases hx : P.obEquiv a with ⟨i', x⟩
  rcases hy : P.obEquiv b with ⟨j', y⟩
  rw [hx, hy] at h
  have ha' : i' = i := (congrArg Sigma.fst hx).symm.trans ha
  have hb' : j' = j := (congrArg Sigma.fst hy).symm.trans hb
  clear ha hb
  subst ha' hb'
  exact P.labelAt_eq _ h e

/-- **An arrow is determined by its source and its label.** -/
lemma mor_ext {m m' : P.Mor} (hs : P.src m = P.src m') {k : ℕ} (e : P.morGrade m = k) (e' : P.morGrade m' = k)
    (hl : P.labelAt m e = P.labelAt m' e') : m = m' := by
  obtain ⟨i, x, a, hm⟩ := P.exists_coords m
  obtain ⟨j, y, b, hm'⟩ := P.exists_coords m'
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  have hj : j = k := (congrArg Sigma.fst hm').symm.trans e'
  subst hi hj
  rw [P.labelAt_eq m hm, P.labelAt_eq m' hm'] at hl
  subst hl
  have hp := (P.obEquiv_src' m hm).symm.trans ((congrArg P.obEquiv hs).trans (P.obEquiv_src' m' hm'))
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hp).2
  exact P.morEquiv.injective (hm.trans hm'.symm)

lemma grade_tensorOb (a b : P.Ob) : P.grade (P.tensorOb a b) = P.grade a + P.grade b :=
  congrArg Sigma.fst (P.tensorOb_eq a b)

lemma morGrade_comp (f g : P.Mor) (h : P.tgt f = P.src g) : P.morGrade (P.comp f g h) = P.morGrade f :=
  (P.grade_src _).symm.trans ((congrArg P.grade (P.src_comp f g h)).trans (P.grade_src f))

lemma morGrade_comp' (f g : P.Mor) (h : P.tgt f = P.src g) : P.morGrade g = P.morGrade f :=
  (P.grade_src g).symm.trans ((congrArg P.grade h.symm).trans (P.grade_tgt f))

lemma morGrade_tensorMor (f g : P.Mor) : P.morGrade (P.tensorMor f g) = P.morGrade f + P.morGrade g :=
  (P.grade_src _).symm.trans ((congrArg P.grade (P.src_tensor f g)).trans
    ((P.grade_tensorOb _ _).trans (congrArg₂ (· + ·) (P.grade_src f) (P.grade_src g))))

lemma morGrade_ident (a : P.Ob) : P.morGrade (P.ident a) = P.grade a :=
  (P.grade_src _).symm.trans (congrArg P.grade (P.src_ident a))

lemma morGrade_sym (a b : P.Ob) : P.morGrade (P.sym a b) = P.grade a + P.grade b :=
  (P.grade_src _).symm.trans ((congrArg P.grade (P.src_sym a b)).trans (P.grade_tensorOb _ _))

/-! ### Arrows with the same labels -/

/-- Two arrows of the same grade with the same label. -/
def SameLabel (m m' : P.Mor) : Prop :=
  P.morGrade m = P.morGrade m' ∧ ∀ (K : ℕ) (e : P.morGrade m = K) (e' : P.morGrade m' = K),
    P.labelAt m e = P.labelAt m' e'

variable {P}

lemma SameLabel.of_eq {m m' : P.Mor} (h : m = m') : P.SameLabel m m' := by
  subst h; exact ⟨rfl, fun _ _ _ => rfl⟩

lemma SameLabel.symm {m m' : P.Mor} (h : P.SameLabel m m') : P.SameLabel m' m :=
  ⟨h.1.symm, fun K e e' => (h.2 K e' e).symm⟩

lemma SameLabel.trans {m m' m'' : P.Mor} (h : P.SameLabel m m') (h' : P.SameLabel m' m'') :
    P.SameLabel m m'' :=
  ⟨h.1.trans h'.1, fun K e e'' => (h.2 K e (h.1.symm.trans e)).trans (h'.2 K _ e'')⟩

lemma sameLabel_ident {a a' : P.Ob} (h : P.grade a = P.grade a') : P.SameLabel (P.ident a) (P.ident a') :=
  ⟨(P.morGrade_ident a).trans (h.trans (P.morGrade_ident a').symm), fun _ _ _ => by
    rw [P.labelAt_ident, P.labelAt_ident]⟩

lemma sameLabel_comp {f g f' g' : P.Mor} (h : P.tgt f = P.src g) (h' : P.tgt f' = P.src g')
    (hf : P.SameLabel f f') (hg : P.SameLabel g g') : P.SameLabel (P.comp f g h) (P.comp f' g' h') :=
  ⟨(P.morGrade_comp f g h).trans (hf.1.trans (P.morGrade_comp f' g' h').symm), fun K e e' => by
    have e₁ : P.morGrade f = K := (P.morGrade_comp f g h).symm.trans e
    have e₂ : P.morGrade g = K := (P.morGrade_comp' f g h).trans e₁
    have e₁' : P.morGrade f' = K := (P.morGrade_comp f' g' h').symm.trans e'
    have e₂' : P.morGrade g' = K := (P.morGrade_comp' f' g' h').trans e₁'
    rw [P.labelAt_comp f g h e e₁ e₂, P.labelAt_comp f' g' h' e' e₁' e₂', hf.2 K e₁ e₁', hg.2 K e₂ e₂']⟩

lemma sameLabel_tensorMor {f g f' g' : P.Mor} (hf : P.SameLabel f f') (hg : P.SameLabel g g') :
    P.SameLabel (P.tensorMor f g) (P.tensorMor f' g') :=
  ⟨(P.morGrade_tensorMor f g).trans ((congrArg₂ (· + ·) hf.1 hg.1).trans (P.morGrade_tensorMor f' g').symm),
    fun K e e' => by
    have hK : P.morGrade f + P.morGrade g = K := (P.morGrade_tensorMor f g).symm.trans e
    subst hK
    have e' : P.morGrade (P.tensorMor f' g') = P.morGrade f + P.morGrade g := e'
    rw [P.labelAt_tensorMor f g e rfl rfl, P.labelAt_tensorMor f' g' e' hf.1.symm hg.1.symm,
      hf.2 _ rfl hf.1.symm, hg.2 _ rfl hg.1.symm]⟩

lemma sameLabel_sym {a b a' b' : P.Ob} (ha : P.grade a = P.grade a') (hb : P.grade b = P.grade b') :
    P.SameLabel (P.sym a b) (P.sym a' b') :=
  ⟨(P.morGrade_sym a b).trans ((congrArg₂ (· + ·) ha hb).trans (P.morGrade_sym a' b').symm), fun K e e' => by
    have hK : P.grade a + P.grade b = K := (P.morGrade_sym a b).symm.trans e
    subst hK
    have e' : P.morGrade (P.sym a' b') = P.grade a + P.grade b := e'
    rw [P.labelAt_sym a b rfl rfl e, P.labelAt_sym a' b' ha.symm hb.symm e']⟩

lemma sameLabel_of_labelAt {m m' : P.Mor} {k : ℕ} (hk : P.morGrade m = k) (hk' : P.morGrade m' = k)
    (h : P.labelAt m hk = P.labelAt m' hk') : P.SameLabel m m' :=
  ⟨hk.trans hk'.symm, fun K e e' => by
    have hK : k = K := hk.symm.trans e
    subst hK
    exact h⟩

/-- **Arrows with the same source and the same label are equal.** -/
lemma eq_of_sameLabel {m m' : P.Mor} (hs : P.src m = P.src m') (hl : P.SameLabel m m') : m = m' :=
  P.mor_ext hs rfl hl.1.symm (hl.2 _ rfl _)

lemma obEquiv_eq_ptAt (x : P.Ob) {k : ℕ} (e : P.grade x = k) : P.obEquiv x = ⟨k, P.ptAt x e⟩ := by
  subst e; rfl

lemma src_mkMor (k : ℕ) (x : P.V k) (g : P.M k) : P.obEquiv (P.src (P.mkMor k x g)) = ⟨k, x⟩ := by
  rw [P.src_eq, P.morEquiv_mkMor]

lemma morGrade_mkMor (k : ℕ) (x : P.V k) (g : P.M k) : P.morGrade (P.mkMor k x g) = k :=
  congrArg Sigma.fst (P.morEquiv_mkMor k x g)

/-- `mkMor` keeps the label of an arrow of the same grade. -/
lemma sameLabel_mkMor (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) (x : P.V k) :
    P.SameLabel m (P.mkMor k x (P.labelAt m e)) :=
  ⟨e.trans (P.morGrade_mkMor k x _).symm, fun K e₁ e₂ => by
    have hK : k = K := (P.morGrade_mkMor k x _).symm.trans e₂
    subst hK
    rw [P.labelAt_mkMor]⟩

/-- **An arrow with a unit label is invertible.** -/
lemma isInvVal_of_labelAt (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) (g' : P.M k)
    (h₁ : P.labelAt m e * g' = 1) (h₂ : g' * P.labelAt m e = 1) : IsInvVal (P := P.toPermCat) m := by
  obtain ⟨i, x, a, hm⟩ := P.exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  subst hi
  rw [P.labelAt_eq m hm] at h₁ h₂
  let m' := P.mkMor i (P.act i x a) g'
  have hm' := P.morEquiv_mkMor i (P.act i x a) g'
  have ht : P.obEquiv (P.tgt m) = ⟨i, P.act i x a⟩ := by rw [P.tgt_eq, hm]
  have hs : P.obEquiv (P.src m) = ⟨i, x⟩ := P.obEquiv_src' m hm
  have e₁ : P.tgt m = P.src m' := P.obEquiv.injective (ht.trans (P.src_mkMor _ _ _).symm)
  have e₂ : P.tgt m' = P.src m := P.obEquiv.injective (by
    rw [P.tgt_eq, hm', hs]
    change (⟨i, P.act i (P.act i x a) g'⟩ : Σ j, P.V j) = ⟨i, x⟩
    rw [← P.act_mul, h₁, P.act_one])
  refine ⟨m', e₁, e₂, P.morEquiv.injective ?_, P.morEquiv.injective ?_⟩
  · rw [P.morEquiv_comp' m m' e₁ hm hm', P.morEquiv_ident' _ hs, h₁]
  · rw [P.morEquiv_comp' m' m e₂ hm' hm, P.morEquiv_ident' _ ht, h₂]

/-! ### Basepoint objects -/

/-- An object at the basepoint of its grade. -/
def IsPt (x : P.Ob) : Prop := ∃ k, P.obEquiv x = ⟨k, P.pt k⟩

/-- The basepoint object of grade `k`. -/
def ptOb (k : ℕ) : P.Ob := P.obEquiv.symm ⟨k, P.pt k⟩

lemma obEquiv_ptOb (k : ℕ) : P.obEquiv (P.ptOb k) = ⟨k, P.pt k⟩ := P.obEquiv.apply_symm_apply _

lemma grade_ptOb (k : ℕ) : P.grade (P.ptOb k) = k := congrArg Sigma.fst (P.obEquiv_ptOb k)

lemma isPt_ptOb (k : ℕ) : P.IsPt (P.ptOb k) := ⟨k, P.obEquiv_ptOb k⟩

lemma eq_of_isPt {x y : P.Ob} (hx : P.IsPt x) (hy : P.IsPt y) (h : P.grade x = P.grade y) : x = y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have e : k = l := (congrArg Sigma.fst hk).symm.trans (h.trans (congrArg Sigma.fst hl))
  subst e
  exact P.obEquiv.injective (hk.trans hl.symm)

lemma isPt_of_grade_zero {x : P.Ob} (h : P.grade x = 0) : P.IsPt x := by
  refine ⟨0, ?_⟩
  rcases hx : P.obEquiv x with ⟨i, v⟩
  have hi : i = 0 := (congrArg Sigma.fst hx).symm.trans h
  subst hi
  have := P.subsingleton_V_zero
  rw [Subsingleton.elim v (P.pt 0)]

lemma eq_unit_of_grade_zero {x : P.Ob} (h : P.grade x = 0) : x = P.unit :=
  P.eq_of_isPt (P.isPt_of_grade_zero h) ⟨0, P.unit_eq⟩ (h.trans (congrArg Sigma.fst P.unit_eq).symm)

lemma isPt_tgt {m : P.Mor} (h : P.IsPt (P.src m)) : P.IsPt (P.tgt m) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, x, a, hm⟩ := P.exists_coords m
  have hs := (P.obEquiv_src' m hm).symm.trans hk
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hs
  obtain rfl := eq_of_heq hx
  refine ⟨i, ?_⟩
  rw [P.tgt_eq, hm]
  change (⟨i, P.act i (P.pt i) a⟩ : Σ j, P.V j) = _
  rw [P.act_pt]

lemma isPt_src_of_isInvVal {m : P.Mor} (hm : IsInvVal (P := P.toPermCat) m) (h : P.IsPt (P.tgt m)) :
    P.IsPt (P.src m) := by
  obtain ⟨m', h₁, h₂, -, -⟩ := hm
  rw [← h₂]
  exact P.isPt_tgt (h₁ ▸ h)

/-- **Pointed tensor absorption**: a basepoint of positive grade absorbs every tensor factor. -/
lemma isPt_tensorOb_left {x : P.Ob} (hx : P.IsPt x) (hpos : 0 < P.grade x) (y : P.Ob) :
    P.IsPt (P.tensorOb x y) := by
  by_cases hy : P.grade y = 0
  · rw [P.eq_unit_of_grade_zero hy, P.tensorOb_unit]; exact hx
  obtain ⟨k, hk⟩ := hx
  have hk' : P.grade x = k := congrArg Sigma.fst hk
  rcases hyy : P.obEquiv y with ⟨j, v⟩
  have hj : P.grade y = j := congrArg Sigma.fst hyy
  refine ⟨k + j, ?_⟩
  rw [P.tensorOb_eq, hk, hyy]
  change (⟨k + j, P.tV k j (P.pt k) v⟩ : Σ i, P.V i) = _
  rw [P.collapse_left k j v (hk' ▸ hpos) (Nat.pos_of_ne_zero (hj ▸ hy))]

lemma isPt_tensorOb_right (x : P.Ob) {y : P.Ob} (hy : P.IsPt y) (hpos : 0 < P.grade y) :
    P.IsPt (P.tensorOb x y) := by
  by_cases hx : P.grade x = 0
  · rw [P.eq_unit_of_grade_zero hx, P.unit_tensorOb]; exact hy
  obtain ⟨k, hk⟩ := hy
  have hk' : P.grade y = k := congrArg Sigma.fst hk
  rcases hxx : P.obEquiv x with ⟨i, v⟩
  have hi : P.grade x = i := congrArg Sigma.fst hxx
  refine ⟨i + k, ?_⟩
  rw [P.tensorOb_eq, hk, hxx]
  change (⟨i + k, P.tV i k v (P.pt k)⟩ : Σ j, P.V j) = _
  rw [P.collapse_right i k v (Nat.pos_of_ne_zero (hi ▸ hx)) (hk' ▸ hpos)]

end FixedSmashData

namespace InversePair

open FixedSmashData

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] {a₀ : A}

/-! ### Relabeling a coherent record -/

lemma cmpGrade (a : MayObj P.toPermCat A a₀) (R T : RigidSubset A a₀) (h : Disj R T) :
    P.morGrade (a.cmpVal R T h) = P.grade (a.ob (R ⊔ T)) :=
  (P.grade_src _).symm.trans (congrArg P.grade (MayObj.src_cmpVal (a := a) R T h))

/-- The new comparison: source the new point, label the old label. -/
def newCmp (a : MayObj P.toPermCat A a₀) (ob : RigidSubset A a₀ → P.Ob)
    (hg : ∀ T, P.grade (ob T) = P.grade (a.ob T)) (R T : RigidSubset A a₀) (h : Disj R T) : P.Mor :=
  P.mkMor _ (P.ptAt (ob (R ⊔ T)) (hg _)) (P.labelAt (a.cmpVal R T h) (cmpGrade a R T h))

lemma src_newCmp (a : MayObj P.toPermCat A a₀) (ob : RigidSubset A a₀ → P.Ob)
    (hg : ∀ T, P.grade (ob T) = P.grade (a.ob T)) (R T : RigidSubset A a₀) (h : Disj R T) :
    P.src (newCmp a ob hg R T h) = ob (R ⊔ T) :=
  P.obEquiv.injective ((P.src_mkMor _ _ _).trans (P.obEquiv_eq_ptAt _ (hg _)).symm)

lemma sameLabel_newCmp (a : MayObj P.toPermCat A a₀) (ob : RigidSubset A a₀ → P.Ob)
    (hg : ∀ T, P.grade (ob T) = P.grade (a.ob T)) (R T : RigidSubset A a₀) (h : Disj R T) :
    P.SameLabel (a.cmpVal R T h) (newCmp a ob hg R T h) :=
  P.sameLabel_mkMor _ _ _

/-- Data for relabeling a coherent record: new objects of the same grades, the unit at `⊥`, such
that the new comparisons (old labels, new sources) have the right targets. -/
structure Relabel (a : MayObj P.toPermCat A a₀) where
  /-- the new objects -/
  ob : RigidSubset A a₀ → P.Ob
  grade_ob : ∀ T, P.grade (ob T) = P.grade (a.ob T)
  ob_bot : ob ⊥ = P.unit
  tgt_ok : ∀ R T (h : Disj R T), P.tgt (newCmp a ob grade_ob R T h) = P.tensorOb (ob R) (ob T)

lemma isIso_of_isInvVal' {X Y : P.Obj} (f : X ⟶ Y) (hm : IsInvVal (P := P.toPermCat) (f : ArrowCat.Hom _ X Y).val) :
    IsIso f := by
  obtain ⟨m', h₁, h₂, c₁, c₂⟩ := hm
  have hs : P.src m' = Y := h₁.symm.trans (f : ArrowCat.Hom _ X Y).tgt_eq
  have ht : P.tgt m' = X := h₂.trans (f : ArrowCat.Hom _ X Y).src_eq
  refine ⟨⟨⟨m', hs, ht⟩, ArrowCat.hom_ext ?_, ArrowCat.hom_ext ?_⟩⟩
  · exact c₁.trans (congrArg P.ident (f : ArrowCat.Hom _ X Y).src_eq)
  · exact c₂.trans (congrArg P.ident (f : ArrowCat.Hom _ X Y).tgt_eq)

namespace Relabel

variable {a : MayObj P.toPermCat A a₀} (r : Relabel a)

/-- The new comparison arrow. -/
def cmp' (R T : RigidSubset A a₀) (h : Disj R T) :
    (r.ob (R ⊔ T) : P.Obj) ⟶ (P.tensorOb (r.ob R) (r.ob T) : P.Obj) :=
  ⟨newCmp a r.ob r.grade_ob R T h, src_newCmp a r.ob r.grade_ob R T h, r.tgt_ok R T h⟩

lemma isInvVal_newCmp (R T : RigidSubset A a₀) (h : Disj R T) :
    IsInvVal (P := P.toPermCat) (newCmp a r.ob r.grade_ob R T h) := by
  obtain ⟨h₁, h₂, c₁, c₂⟩ := cmp_inv_facts a R T h
  have hk := cmpGrade a R T h
  have hk' : P.morGrade ((inv (a.cmp R T h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.grade (a.ob (R ⊔ T)) :=
    (P.grade_src _).symm.trans ((congrArg P.grade h₁.symm).trans ((P.grade_tgt _).trans hk))
  obtain ⟨u₁, u₂⟩ := P.labelAt_mul_inv _ _ h₁ h₂ c₁ c₂ hk hk'
  have hn : P.morGrade (newCmp a r.ob r.grade_ob R T h) = P.grade (a.ob (R ⊔ T)) :=
    (sameLabel_newCmp a r.ob r.grade_ob R T h).1.symm.trans hk
  have hl := (sameLabel_newCmp a r.ob r.grade_ob R T h).2 _ hk hn
  exact P.isInvVal_of_labelAt _ hn _ (hl ▸ u₁) (hl ▸ u₂)

lemma cmpVal_val_bot_left (T : RigidSubset A a₀) (h : Disj ⊥ T) :
    a.cmpVal ⊥ T h = P.ident (a.ob (⊥ ⊔ T)) := by
  have := congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_bot_left T h)
  exact this.trans (ArrowCat.eqToHom_val _)

lemma cmpVal_val_bot_right (S : RigidSubset A a₀) (h : Disj S ⊥) :
    a.cmpVal S ⊥ h = P.ident (a.ob (S ⊔ ⊥)) := by
  have := congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_bot_right S h)
  exact this.trans (ArrowCat.eqToHom_val _)

/-- **The relabeled coherent record.** -/
def obj : MayObj P.toPermCat A a₀ where
  ob := r.ob
  ob_bot := r.ob_bot
  cmp := r.cmp'
  isIso_cmp R T h := isIso_of_isInvVal' _ (r.isInvVal_newCmp R T h)
  cmp_bot_left T h := ArrowCat.hom_ext (by
    refine (P.eq_of_sameLabel ((src_newCmp a r.ob r.grade_ob ⊥ T h).trans (P.src_ident _).symm) ?_).trans
      (ArrowCat.eqToHom_val _).symm
    exact (sameLabel_newCmp a r.ob r.grade_ob ⊥ T h).symm.trans
      ((SameLabel.of_eq (cmpVal_val_bot_left (a := a) T h)).trans (sameLabel_ident (r.grade_ob _).symm)))
  cmp_bot_right S h := ArrowCat.hom_ext (by
    refine (P.eq_of_sameLabel ((src_newCmp a r.ob r.grade_ob S ⊥ h).trans (P.src_ident _).symm) ?_).trans
      (ArrowCat.eqToHom_val _).symm
    exact (sameLabel_newCmp a r.ob r.grade_ob S ⊥ h).symm.trans
      ((SameLabel.of_eq (cmpVal_val_bot_right (a := a) S h)).trans (sameLabel_ident (r.grade_ob _).symm)))
  cmp_assoc R S T hRS hST h₁ h₂ := ArrowCat.hom_ext (by
    have hA := congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_assoc R S T hRS hST h₁ h₂)
    simp only [ArrowCat.comp_val, PermCat.whiskerRight_val, PermCat.whiskerLeft_val, ArrowCat.eqToHom_val,
      PermCat.associator_inv_val] at hA ⊢
    refine P.eq_of_sameLabel ?_ ?_
    · rw [P.src_comp, P.src_comp]
      exact (src_newCmp a r.ob r.grade_ob _ _ h₁).trans (P.src_ident _).symm
    · refine (sameLabel_comp _ _ (sameLabel_newCmp a r.ob r.grade_ob _ _ h₁).symm
        (sameLabel_tensorMor (sameLabel_newCmp a r.ob r.grade_ob _ _ hRS).symm
          (sameLabel_ident (r.grade_ob T)))).trans ((SameLabel.of_eq hA).trans ?_)
      exact sameLabel_comp _ _ (sameLabel_ident (r.grade_ob _).symm)
        (sameLabel_comp _ _ (sameLabel_newCmp a r.ob r.grade_ob _ _ h₂)
          (sameLabel_comp _ _ (sameLabel_tensorMor (sameLabel_ident (r.grade_ob R).symm)
            (sameLabel_newCmp a r.ob r.grade_ob _ _ hST)) (sameLabel_ident (by
            rw [P.grade_tensorOb, P.grade_tensorOb, P.grade_tensorOb, P.grade_tensorOb, r.grade_ob R,
              r.grade_ob S, r.grade_ob T])))))
  cmp_sym S T h h' := ArrowCat.hom_ext (by
    have hA := congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_sym S T h h')
    simp only [ArrowCat.comp_val, PermCat.braiding_hom_val, ArrowCat.eqToHom_val] at hA ⊢
    refine P.eq_of_sameLabel ?_ ?_
    · rw [P.src_comp, P.src_comp]
      exact (src_newCmp a r.ob r.grade_ob _ _ h).trans (P.src_ident _).symm
    · refine (sameLabel_comp _ _ (sameLabel_newCmp a r.ob r.grade_ob _ _ h).symm
        (sameLabel_sym (r.grade_ob S) (r.grade_ob T))).trans ((SameLabel.of_eq hA).trans ?_)
      exact sameLabel_comp _ _ (sameLabel_ident (r.grade_ob _).symm) (sameLabel_newCmp a r.ob r.grade_ob _ _ h'))

end Relabel

/-! ### Relabeling arrows -/

lemma compGrade {a b : MayObj P.toPermCat A a₀} (f : a ⟶ b) (T : RigidSubset A a₀) :
    P.morGrade ((f : MayObj.Hom a b).app T : ArrowCat.Hom _ _ _).val = P.grade (a.ob T) :=
  (P.grade_src _).symm.trans (congrArg P.grade (ArrowCat.Hom.src_eq _))

/-- The new component: source the new point, label the old label. -/
def newComp {a b : MayObj P.toPermCat A a₀} (f : a ⟶ b) (ra : Relabel a) (T : RigidSubset A a₀) : P.Mor :=
  P.mkMor _ (P.ptAt (ra.ob T) (ra.grade_ob T)) (P.labelAt _ (compGrade f T))

lemma src_newComp {a b : MayObj P.toPermCat A a₀} (f : a ⟶ b) (ra : Relabel a) (T : RigidSubset A a₀) :
    P.src (newComp f ra T) = ra.ob T :=
  P.obEquiv.injective ((P.src_mkMor _ _ _).trans (P.obEquiv_eq_ptAt _ (ra.grade_ob T)).symm)

lemma sameLabel_newComp {a b : MayObj P.toPermCat A a₀} (f : a ⟶ b) (ra : Relabel a) (T : RigidSubset A a₀) :
    P.SameLabel ((f : MayObj.Hom a b).app T : ArrowCat.Hom _ _ _).val (newComp f ra T) :=
  P.sameLabel_mkMor _ _ _

/-- **The relabeled arrow**, when the new components have the right targets. -/
def relabelHom {a b : MayObj P.toPermCat A a₀} (f : a ⟶ b) (ra : Relabel a) (rb : Relabel b)
    (htgt : ∀ T, P.tgt (newComp f ra T) = rb.ob T) : ra.obj ⟶ rb.obj where
  app T := ⟨newComp f ra T, src_newComp f ra T, htgt T⟩
  app_bot := ArrowCat.hom_ext (by
    refine (P.eq_of_sameLabel ((src_newComp f ra ⊥).trans (P.src_ident _).symm) ?_).trans
      (ArrowCat.eqToHom_val _).symm
    have hf := congrArg (fun g => (g : ArrowCat.Hom _ _ _).val) (f : MayObj.Hom a b).app_bot
    exact (sameLabel_newComp f ra ⊥).symm.trans ((SameLabel.of_eq (hf.trans (ArrowCat.eqToHom_val _))).trans
      (sameLabel_ident (ra.grade_ob _).symm)))
  naturality S T h := ArrowCat.hom_ext (by
    have hA := congrArg (fun g => (g : ArrowCat.Hom _ _ _).val) ((f : MayObj.Hom a b).naturality S T h)
    simp only [ArrowCat.comp_val, PermCat.tensorHom_val] at hA ⊢
    refine P.eq_of_sameLabel ?_ ?_
    · rw [P.src_comp, P.src_comp]
      exact (src_newCmp a ra.ob ra.grade_ob S T h).trans (src_newComp f ra _).symm
    · refine (sameLabel_comp _ _ (sameLabel_newCmp a ra.ob ra.grade_ob S T h).symm
        (sameLabel_tensorMor (sameLabel_newComp f ra S).symm (sameLabel_newComp f ra T).symm)).trans
          ((SameLabel.of_eq hA).trans ?_)
      exact sameLabel_comp _ _ (sameLabel_newComp f ra _) (sameLabel_newCmp b rb.ob rb.grade_ob S T h))

/-! ### The reset `r_S` -/

variable {I : NatGrade A a₀}

lemma eps_sup (S R T : RigidSubset A a₀) : eps I S (R ⊔ T) ↔ eps I S R ∨ eps I S T := by
  simp only [eps, sup_carrier, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, h⟩
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, Or.inl ht, h⟩
    · exact ⟨t, Or.inr ht, h⟩

lemma mu_pos_of_eps {S T : RigidSubset A a₀} (h : eps I S T) : 0 < mu I T := by
  obtain ⟨t, ht, -, hpos⟩ := h
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht)

lemma not_eps_bot (S : RigidSubset A a₀) : ¬ eps I S ⊥ := by
  rintro ⟨t, ht, -, hpos⟩
  have ht' : t = a₀ := Finset.mem_singleton.1 ht
  subst ht'
  rw [I.base] at hpos
  exact lt_irrefl _ hpos

open Classical in
/-- The reset objects: the grade basepoint at the `ε_{I,S}` coordinates. -/
noncomputable def resetOb (S : RigidSubset A a₀) (a : FwdOb P I) (T : RigidSubset A a₀) : P.Ob :=
  if eps I S T then P.ptOb (mu I T) else a.1.ob T

lemma resetOb_pos {S T : RigidSubset A a₀} (a : FwdOb P I) (h : eps I S T) :
    resetOb S a T = P.ptOb (mu I T) := ite_eq_left h

lemma resetOb_neg {S T : RigidSubset A a₀} (a : FwdOb P I) (h : ¬ eps I S T) :
    resetOb S a T = a.1.ob T := ite_eq_right h

lemma grade_resetOb (S : RigidSubset A a₀) (a : FwdOb P I) (T : RigidSubset A a₀) :
    P.grade (resetOb S a T) = P.grade (a.1.ob T) := by
  by_cases h : eps I S T
  · rw [resetOb_pos a h, P.grade_ptOb, a.2 T]
  · rw [resetOb_neg a h]

/-- **The reset of a coherent record** is again coherent: the relabeling data. -/
noncomputable def resetRelabel (S : RigidSubset A a₀) (a : FwdOb P I) : Relabel a.1 where
  ob := resetOb S a
  grade_ob := grade_resetOb S a
  ob_bot := (resetOb_neg a (not_eps_bot S)).trans a.1.ob_bot
  tgt_ok R T h := by
    by_cases hRT : eps I S (R ⊔ T)
    · have hsrc : P.IsPt (P.src (newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h)) := by
        rw [src_newCmp, resetOb_pos a hRT]; exact P.isPt_ptOb _
      have hg : P.grade (P.tgt (newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h)) =
          P.grade (P.tensorOb (resetOb S a R) (resetOb S a T)) := by
        rw [P.grade_tgt, ← (sameLabel_newCmp a.1 _ (grade_resetOb S a) R T h).1, ← P.grade_tgt,
          MayObj.tgt_cmpVal, P.grade_tensorOb, P.grade_tensorOb, grade_resetOb, grade_resetOb]
      refine P.eq_of_isPt (P.isPt_tgt hsrc) ?_ hg
      rcases (eps_sup S R T).1 hRT with hR | hT
      · refine P.isPt_tensorOb_left ?_ ?_ _
        · rw [resetOb_pos a hR]; exact P.isPt_ptOb _
        · rw [resetOb_pos a hR, P.grade_ptOb]; exact mu_pos_of_eps hR
      · refine P.isPt_tensorOb_right _ ?_ ?_
        · rw [resetOb_pos a hT]; exact P.isPt_ptOb _
        · rw [resetOb_pos a hT, P.grade_ptOb]; exact mu_pos_of_eps hT
    · have hR : ¬ eps I S R := fun hR => hRT ((eps_sup S R T).2 (Or.inl hR))
      have hT : ¬ eps I S T := fun hT => hRT ((eps_sup S R T).2 (Or.inr hT))
      have he : newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h = a.1.cmpVal R T h :=
        P.eq_of_sameLabel ((src_newCmp _ _ _ _ _ _).trans ((resetOb_neg a hRT).trans
          (MayObj.src_cmpVal (a := a.1) R T h).symm)) (sameLabel_newCmp a.1 _ _ R T h).symm
      rw [he, MayObj.tgt_cmpVal, resetOb_neg a hR, resetOb_neg a hT]

/-- **The reset `r_S` on objects of `𝓜_I(A)`.** -/
noncomputable def resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) : FwdOb P I :=
  ⟨(resetRelabel S a).obj, fun T => (grade_resetOb S a T).trans (a.2 T)⟩

lemma reset_tgt_ok (S : RigidSubset A a₀) (f : FwdMor P I) (T : RigidSubset A a₀) :
    P.tgt (newComp f.1.hom (resetRelabel S f.srcOb) T) = resetOb S f.tgtOb T := by
  by_cases hT : eps I S T
  · have hsrc : P.IsPt (P.src (newComp f.1.hom (resetRelabel S f.srcOb) T)) := by
      rw [show P.src (newComp f.1.hom (resetRelabel S f.srcOb) T) = resetOb S f.srcOb T from
        src_newComp _ _ _, resetOb_pos _ hT]
      exact P.isPt_ptOb _
    rw [resetOb_pos _ hT]
    refine P.eq_of_isPt (P.isPt_tgt hsrc) (P.isPt_ptOb _) ?_
    rw [P.grade_tgt, ← (sameLabel_newComp f.1.hom (resetRelabel S f.srcOb) T).1, ← P.grade_tgt,
      ArrowCat.Hom.tgt_eq, P.grade_ptOb]
    exact f.2.2 T
  · have he : newComp f.1.hom (resetRelabel S f.srcOb) T = f.1.cv T :=
      P.eq_of_sameLabel ((src_newComp _ _ _).trans ((resetOb_neg _ hT).trans (MayArr.src_cv f.1 T).symm))
        (sameLabel_newComp f.1.hom (resetRelabel S f.srcOb) T).symm
    rw [he, MayArr.tgt_cv, resetOb_neg _ hT]
    rfl

/-- **The reset `r_S` on total arrows of `𝓜_I(A)`**: both coherent endpoints are reset and every
component label is kept. -/
noncomputable def resetMor (S : RigidSubset A a₀) (f : FwdMor P I) : FwdMor P I :=
  ⟨⟨(resetRelabel S f.srcOb).obj, (resetRelabel S f.tgtOb).obj,
    relabelHom f.1.hom (resetRelabel S f.srcOb) (resetRelabel S f.tgtOb) (reset_tgt_ok S f)⟩,
    (resetFwd S f.srcOb).2, (resetFwd S f.tgtOb).2⟩

lemma srcOb_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) : (resetMor S f).srcOb = resetFwd S f.srcOb := rfl

lemma tgtOb_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) : (resetMor S f).tgtOb = resetFwd S f.tgtOb := rfl

lemma cv_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) (T : RigidSubset A a₀) :
    (resetMor S f).1.cv T = newComp f.1.hom (resetRelabel S f.srcOb) T := rfl

lemma FwdMor.ext' {f g : FwdMor P I} (hs : f.1.src = g.1.src) (ht : f.1.tgt = g.1.tgt)
    (h : ∀ T, f.1.cv T = g.1.cv T) : f = g :=
  Subtype.ext (MayArr.ext_cv hs ht h)

/-- **`r_S` preserves identities.** -/
lemma resetMor_ident (S : RigidSubset A a₀) (a : FwdOb P I) :
    resetMor S ((fwdCat P I).ident a) = (fwdCat P I).ident (resetFwd S a) :=
  FwdMor.ext' rfl rfl fun T => P.eq_of_sameLabel ((src_newComp _ _ _).trans (P.src_ident _).symm)
    ((sameLabel_newComp _ _ T).symm.trans (sameLabel_ident (grade_resetOb S a T).symm))

/-- **`r_S` preserves composition.** -/
lemma resetMor_comp (S : RigidSubset A a₀) (f g : FwdMor P I) (h : (fwdCat P I).tgt f = (fwdCat P I).src g)
    (h' : (fwdCat P I).tgt (resetMor S f) = (fwdCat P I).src (resetMor S g)) :
    resetMor S ((fwdCat P I).comp f g h) = (fwdCat P I).comp (resetMor S f) (resetMor S g) h' := by
  have hfg : f.1.tgt = g.1.src := congrArg Subtype.val h
  refine FwdMor.ext' rfl rfl fun T => ?_
  · refine Eq.trans ?_ (MayArr.cv_comp (resetMor S f).1 (resetMor S g).1 _ T).symm
    refine P.eq_of_sameLabel ((src_newComp _ _ _).trans (src_newComp _ _ _).symm |>.trans
      (P.src_comp _ _ _).symm) ?_
    refine (sameLabel_newComp _ _ T).symm.trans ?_
    have hc : ((MayArr.comp f.1 g.1 hfg).hom.app T : ArrowCat.Hom _ _ _).val =
        P.comp (f.1.cv T) (g.1.cv T) (by rw [MayArr.tgt_cv, MayArr.src_cv, hfg]) := MayArr.cv_comp _ _ _ _
    refine (SameLabel.of_eq hc).trans (sameLabel_comp _ _ (sameLabel_newComp _ _ T) ?_)
    have hsrc : resetRelabel S g.srcOb = resetRelabel S g.srcOb := rfl
    exact sameLabel_newComp g.1.hom (resetRelabel S g.srcOb) T

/-! ### Records of resets -/

lemma MayObj.ext_val {a b : MayObj P.toPermCat A a₀} (hob : ∀ S, a.ob S = b.ob S)
    (hcmp : ∀ S T h, a.cmpVal S T h = b.cmpVal S T h) : a = b :=
  MayObj.ext' hob fun S T h => ArrowCat.hom_ext ((hcmp S T h).trans
    (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm)

lemma ptAt_congr {x y : P.Ob} (h : x = y) {k : ℕ} (e : P.grade x = k) (e' : P.grade y = k) :
    P.ptAt x e = P.ptAt y e' := by subst h; rfl

lemma ptAt_of_obEquiv {x : P.Ob} {k : ℕ} {v : P.V k} (h : P.obEquiv x = ⟨k, v⟩) (e : P.grade x = k) :
    P.ptAt x e = v := by
  unfold FixedSmashData.ptAt FixedSmashData.grade at *
  revert e
  rw [h]
  intro e
  rfl

lemma ptAt_ptOb (k : ℕ) (e : P.grade (P.ptOb k) = k) : P.ptAt (P.ptOb k) e = P.pt k :=
  ptAt_of_obEquiv (P.obEquiv_ptOb k) e

lemma cmpLabel_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) (p : DisjPair A a₀) :
    cmpLabel (resetFwd S a) p = cmpLabel a p :=
  ((sameLabel_newCmp a.1 (resetOb S a) (grade_resetOb S a) p.1.1 p.1.2 p.2).2 _ _ _).symm

open Classical in
/-- **On forward coordinates the reset is the proposed coordinate reset.** -/
theorem fwdRec_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) :
    fwdRec (resetFwd S a) = resetRec S (fwdRec a) := by
  refine Prod.ext (funext fun T => ?_) (funext fun p => cmpLabel_resetFwd S a p)
  change P.ptAt (resetOb S a T) _ = (if eps I S T then P.pt (mu I T) else P.ptAt (a.1.ob T) (a.2 T))
  by_cases h : eps I S T
  · rw [ite_eq_left h]
    exact (ptAt_congr (resetOb_pos a h) _ (P.grade_ptOb _)).trans (ptAt_ptOb _ _)
  · rw [ite_eq_right h]
    exact ptAt_congr (resetOb_neg a h) _ _

lemma compLabel_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) :
    (resetMor S f).compLabel = f.compLabel :=
  funext fun T => ((sameLabel_newComp f.1.hom (resetRelabel S f.srcOb) T).2 _ _ _).symm

/-- **On arrow records the reset is the proposed coordinate reset.** -/
theorem arrRaw_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) :
    arrRaw (resetMor S f) = resetArr S (arrRaw f) :=
  Prod.ext (fwdRec_resetFwd S f.srcOb) (Prod.ext (fwdRec_resetFwd S f.tgtOb) (compLabel_resetMor S f))

/-! ### Continuity -/

lemma continuous_fwdRec : Continuous (fwdRec (P := P) (I := I)) :=
  @Continuous.comp (FwdOb P I) (FwdOb P I) _ _ (induced fwdRec inferInstance) _ _ _ continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (FwdOb P I) (induced fwdRec inferInstance))

lemma continuous_to_fwdOb {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {g : X → FwdOb P I}
    (h : Continuous (fun x => fwdRec (g x))) : Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (FwdOb P I) _ (induced fwdRec inferInstance) _ g).1
    (continuous_induced_rng.2 h)

lemma continuous_arrRec : Continuous (arrRec (P := P) (I := I)) :=
  @Continuous.comp (FwdMor P I) (FwdMor P I) _ _ (induced arrRec inferInstance) _ _ _ continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (FwdMor P I) (induced arrRec inferInstance))

lemma continuous_to_fwdMor {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {g : X → FwdMor P I}
    (h : Continuous (fun x => arrRec (g x))) : Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (FwdMor P I) _ (induced arrRec inferInstance) _ g).1
    (continuous_induced_rng.2 h)

lemma continuous_resetRec (S : RigidSubset A a₀) : Continuous (resetRec (P := P) (I := I) S) := by
  refine Continuous.prodMk (continuous_pi fun T => ?_) continuous_snd
  by_cases h : eps I S T
  · simp only [ite_eq_left h]; exact continuous_const
  · simp only [ite_eq_right h]; exact (continuous_apply T).comp continuous_fst

/-- **`r_S` is continuous on objects.** -/
theorem continuous_resetFwd (S : RigidSubset A a₀) : Continuous (resetFwd (P := P) (I := I) S) :=
  continuous_to_fwdOb (by
    simp only [fwdRec_resetFwd]
    exact (continuous_resetRec S).comp continuous_fwdRec)

/-- **`r_S` is continuous on total arrows.** -/
theorem continuous_resetMor (S : RigidSubset A a₀) : Continuous (resetMor (P := P) (I := I) S) := by
  refine continuous_to_fwdMor ?_
  change Continuous fun f => ((resetMor S f).srcOb, (resetMor S f).tgtOb, (resetMor S f).compLabel)
  simp only [srcOb_resetMor, tgtOb_resetMor, compLabel_resetMor]
  have h1 : Continuous fun f : FwdMor P I => f.srcOb := continuous_fst.comp continuous_arrRec
  have h2 : Continuous fun f : FwdMor P I => f.tgtOb := continuous_fst.comp (continuous_snd.comp continuous_arrRec)
  have h3 : Continuous fun f : FwdMor P I => f.compLabel := continuous_snd.comp (continuous_snd.comp continuous_arrRec)
  exact ((continuous_resetFwd S).comp h1).prodMk (((continuous_resetFwd S).comp h2).prodMk h3)

/-! ### `r_S r_T = r_{S ∩ T}` and `r_A = 1` -/

/-- The intersection of pointed subsets. -/
def rInter (S T : RigidSubset A a₀) : RigidSubset A a₀ :=
  ⟨S.carrier ∩ T.carrier, Finset.mem_inter.2 ⟨S.base_mem, T.base_mem⟩⟩

omit [DecidableEq A] in
lemma eps_rInter [DecidableEq A] (S T U : RigidSubset A a₀) : eps I (rInter S T) U ↔ eps I S U ∨ eps I T U := by
  simp only [eps, rInter, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨t, ht, h | h, hp⟩
    · exact Or.inl ⟨t, ht, h, hp⟩
    · exact Or.inr ⟨t, ht, h, hp⟩
  · rintro (⟨t, ht, h, hp⟩ | ⟨t, ht, h, hp⟩)
    · exact ⟨t, ht, Or.inl h, hp⟩
    · exact ⟨t, ht, Or.inr h, hp⟩

lemma resetOb_resetFwd (S T : RigidSubset A a₀) (a : FwdOb P I) (U : RigidSubset A a₀) :
    resetOb S (resetFwd T a) U = resetOb (rInter S T) a U := by
  by_cases hS : eps I S U
  · rw [resetOb_pos _ hS, resetOb_pos _ ((eps_rInter S T U).2 (Or.inl hS))]
  · rw [resetOb_neg _ hS]
    change resetOb T a U = _
    by_cases hT : eps I T U
    · rw [resetOb_pos _ hT, resetOb_pos _ ((eps_rInter S T U).2 (Or.inr hT))]
    · rw [resetOb_neg _ hT, resetOb_neg _ (fun h => ((eps_rInter S T U).1 h).elim hS hT)]

lemma cmpVal_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) (R T : RigidSubset A a₀) (h : Disj R T) :
    (resetFwd S a).1.cmpVal R T h = newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h := rfl

/-- **`r_S r_T = r_{S ∩ T}` on objects.** -/
theorem resetFwd_resetFwd (S T : RigidSubset A a₀) (a : FwdOb P I) :
    resetFwd S (resetFwd T a) = resetFwd (rInter S T) a :=
  Subtype.ext (MayObj.ext_val (resetOb_resetFwd S T a) fun R T' h => by
    rw [cmpVal_resetFwd, cmpVal_resetFwd]
    refine P.eq_of_sameLabel ((src_newCmp _ _ _ _ _ _).trans ((resetOb_resetFwd S T a _).trans
      (src_newCmp a.1 (resetOb (rInter S T) a) (grade_resetOb (rInter S T) a) R T' h).symm)) ?_
    exact (sameLabel_newCmp (resetFwd T a).1 (resetOb S (resetFwd T a)) (grade_resetOb S (resetFwd T a)) R T' h).symm.trans
      ((sameLabel_newCmp a.1 (resetOb T a) (grade_resetOb T a) R T' h).symm.trans
        (sameLabel_newCmp a.1 (resetOb (rInter S T) a) (grade_resetOb (rInter S T) a) R T' h)))

/-- **`r_S r_T = r_{S ∩ T}` on total arrows.** -/
theorem resetMor_resetMor (S T : RigidSubset A a₀) (f : FwdMor P I) :
    resetMor S (resetMor T f) = resetMor (rInter S T) f :=
  FwdMor.ext' (congrArg Subtype.val (resetFwd_resetFwd S T f.srcOb))
    (congrArg Subtype.val (resetFwd_resetFwd S T f.tgtOb)) fun U => by
    rw [cv_resetMor, cv_resetMor]
    refine P.eq_of_sameLabel ((src_newComp _ _ _).trans ((resetOb_resetFwd S T f.srcOb U).trans
      (src_newComp f.1.hom (resetRelabel (rInter S T) f.srcOb) U).symm)) ?_
    exact (sameLabel_newComp (resetMor T f).1.hom (resetRelabel S (resetMor T f).srcOb) U).symm.trans
      ((sameLabel_newComp f.1.hom (resetRelabel T f.srcOb) U).symm.trans
        (sameLabel_newComp f.1.hom (resetRelabel (rInter S T) f.srcOb) U))

variable [Fintype A]

/-- The full pointed subset `A`. -/
def rTop : RigidSubset A a₀ := ⟨Finset.univ, Finset.mem_univ _⟩

lemma not_eps_rTop (U : RigidSubset A a₀) : ¬ eps I rTop U := by
  rintro ⟨t, -, ht, -⟩
  exact ht (Finset.mem_univ t)

/-- **`r_A = 1` on objects.** -/
theorem resetFwd_rTop (a : FwdOb P I) : resetFwd rTop a = a :=
  Subtype.ext (MayObj.ext_val (fun U => resetOb_neg a (not_eps_rTop U)) fun R T h => by
    rw [cmpVal_resetFwd]
    exact P.eq_of_sameLabel ((src_newCmp _ _ _ _ _ _).trans ((resetOb_neg a (not_eps_rTop _)).trans
      (MayObj.src_cmpVal (a := a.1) R T h).symm)) (sameLabel_newCmp _ _ _ R T h).symm)

omit [Fintype A] in
/-- **Forward coordinates determine coherent records.** -/
theorem fwdRec_injective : Function.Injective (fwdRec (P := P) (I := I)) := by
  intro a b h
  have hob : ∀ T, a.1.ob T = b.1.ob T := fun T => P.obEquiv.injective
    ((P.obEquiv_eq_ptAt _ (a.2 T)).trans ((congrArg (fun x => (⟨mu I T, x⟩ : Σ k, P.V k))
      (congrFun (congrArg Prod.fst h) T)).trans (P.obEquiv_eq_ptAt _ (b.2 T)).symm))
  refine Subtype.ext (MayObj.ext_val hob fun R T hRT => ?_)
  refine P.eq_of_sameLabel ((MayObj.src_cmpVal (a := a.1) R T hRT).trans ((hob _).trans
    (MayObj.src_cmpVal (a := b.1) R T hRT).symm)) ?_
  exact P.sameLabel_of_labelAt (cmp_grade a ⟨(R, T), hRT⟩) (cmp_grade b ⟨(R, T), hRT⟩)
    (congrFun (congrArg Prod.snd h) ⟨(R, T), hRT⟩)

omit [Fintype A] in
/-- **The fixed-record subcategory is exactly the image of the reset.** -/
theorem fixOb_iff (S : RigidSubset A a₀) (a : FwdOb P I) :
    resetRec S (fwdRec a) = fwdRec a ↔ resetFwd S a = a := by
  rw [← fwdRec_resetFwd]
  exact ⟨fun h => fwdRec_injective h, fun h => congrArg fwdRec h⟩

/-- The pointed subset carried by a support. -/
def suppRS {S T : RigidSubset A a₀} (f : S ⟶ T) : RigidSubset A a₀ := ⟨f.supp, f.base_mem⟩

omit [Fintype A] in
/-- **Arrow records determine total arrows.** -/
theorem arrRaw_injective : Function.Injective (arrRaw (P := P) (I := I)) := by
  intro f g h
  have hs : f.srcOb = g.srcOb := fwdRec_injective (congrArg Prod.fst h)
  have ht : f.tgtOb = g.tgtOb := fwdRec_injective (congrArg (fun x : ArrRec P I => x.2.1) h)
  refine FwdMor.ext' (congrArg Subtype.val hs) (congrArg Subtype.val ht) fun T => ?_
  refine P.eq_of_sameLabel ((MayArr.src_cv f.1 T).trans ((congrArg (fun a : FwdOb P I => a.1.ob T) hs).trans
    (MayArr.src_cv g.1 T).symm)) ?_
  exact P.sameLabel_of_labelAt (f.comp_grade T) (g.comp_grade T)
    (congrFun (congrArg (fun x : ArrRec P I => x.2.2) h) T)

omit [Fintype A] in
lemma fixMor_iff' (S : RigidSubset A a₀) (f : FwdMor P I) :
    resetArr S (arrRaw f) = arrRaw f ↔ resetMor S f = f := by
  rw [← arrRaw_resetMor]
  exact ⟨fun h => arrRaw_injective h, fun h => congrArg arrRaw h⟩

/-! ### Fixed records are the basepoint-singleton full subcategory -/

omit [DecidableEq A] [Fintype A] in
lemma grade_tensorFam_ge {ι : Type*} (x : ι → P.Obj) {i : ι} :
    ∀ (l : List ι), i ∈ l → P.grade (x i) ≤ P.grade (Shuffle.tensorFam x l)
  | [], h => absurd h List.not_mem_nil
  | k :: l, h => by
    change _ ≤ P.grade (P.tensorOb (x k) (Shuffle.tensorFam x l))
    rw [P.grade_tensorOb]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (grade_tensorFam_ge x l h).trans (Nat.le_add_left _ _)

omit [DecidableEq A] [Fintype A] in
/-- **Positive tensor absorption for ordered tensors**: an ordered tensor with a basepoint factor of
positive grade is the basepoint. -/
lemma isPt_tensorFam {ι : Type*} (x : ι → P.Obj) {i : ι} (hx : P.IsPt (x i)) (hg : 0 < P.grade (x i)) :
    ∀ (l : List ι), i ∈ l → P.IsPt (Shuffle.tensorFam x l)
  | [], h => absurd h List.not_mem_nil
  | k :: l, h => by
    change P.IsPt (P.tensorOb (x k) (Shuffle.tensorFam x l))
    by_cases hk : i ∈ l
    · exact P.isPt_tensorOb_right _ (isPt_tensorFam x hx hg l hk)
        (lt_of_lt_of_le hg (grade_tensorFam_ge x l hk))
    · have hik : i = k := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · exact absurd h hk
      subst hik
      exact P.isPt_tensorOb_left hx hg _

omit [Fintype A] in
lemma mu_single (s : {s : A // s ≠ a₀}) : mu I (single s) = I s := by
  change ∑ t ∈ insert a₀ {(s : A)}, I t = _
  rw [Finset.sum_insert (by simpa using (Ne.symm s.2)), I.base, Finset.sum_singleton, zero_add]

omit [Fintype A] in
open Classical in
/-- **The fixed-record subcategory `𝓜_I^S(A)` is the full subcategory on objects whose singleton
coordinates outside `S` are basepoints.** (Arrows: `fixMor_iff`.) -/
theorem fixed_iff_singletons (S : RigidSubset A a₀) (a : FwdOb P I) :
    resetFwd S a = a ↔ ∀ s : {s : A // s ≠ a₀}, (s : A) ∉ S.carrier → P.IsPt (a.1.ob (single s)) := by
  constructor
  · intro h s hs
    by_cases hI : I s = 0
    · exact P.isPt_of_grade_zero ((a.2 _).trans ((mu_single s).trans hI))
    · have he : eps I S (single s) := ⟨s, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hs,
        Nat.pos_of_ne_zero hI⟩
      have := congrArg (fun b : FwdOb P I => b.1.ob (single s)) h
      change resetOb S a (single s) = a.1.ob (single s) at this
      rw [resetOb_pos a he] at this
      rw [← this]
      exact P.isPt_ptOb _
  · intro h
    have key : ∀ T, eps I S T → a.1.ob T = P.ptOb (mu I T) := by
      rintro T ⟨t, ht, htS, hpos⟩
      have ht0 : t ≠ a₀ := by rintro rfl; rw [I.base] at hpos; exact lt_irrefl 0 hpos
      -- the iterated forward comparison `a_T → ⊗_{s ∈ T∖0} a_{{0,s}}` along an enumeration of `T∖0`
      let l : List {s : A // s ≠ a₀} := (T.carrier.subtype (· ≠ a₀)).toList
      have hl : l.Nodup := Finset.nodup_toList _
      have hT : ofList l = T := by
        apply RigidSubset.ext
        ext x
        rw [mem_ofList]
        constructor
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact T.base_mem
          · exact (Finset.mem_subtype.1 (Finset.mem_toList.1 hs))
        · intro hx
          by_cases hx0 : x = a₀
          · exact Or.inl hx0
          · exact Or.inr ⟨⟨x, hx0⟩, Finset.mem_toList.2 (Finset.mem_subtype.2 hx), rfl⟩
      have hmem : (⟨t, ht0⟩ : {s : A // s ≠ a₀}) ∈ l := Finset.mem_toList.2 (Finset.mem_subtype.2 ht)
      have hpt : P.IsPt (a.1.ob (single ⟨t, ht0⟩)) := h ⟨t, ht0⟩ htS
      have hgrade : 0 < P.grade (a.1.ob (single ⟨t, ht0⟩)) := by rw [a.2, mu_single]; exact hpos
      -- positive tensor absorption makes the ordered tensor of singletons the basepoint
      have hJ : P.IsPt (Shuffle.tensorFam (singles a.1) l) := isPt_tensorFam (singles a.1) hpt hgrade l hmem
      have hI := isIso_itHom a.1 l hl
      have hinv := isInvVal_of_isIso (itHom a.1 l hl)
      -- a based isomorphism reflects the basepoint
      have hsrc := P.isPt_src_of_isInvVal hinv (by rw [ArrowCat.Hom.tgt_eq]; exact hJ)
      rw [ArrowCat.Hom.src_eq, hT] at hsrc
      exact P.eq_of_isPt hsrc (P.isPt_ptOb _) ((a.2 T).trans (P.grade_ptOb _).symm)
    refine (fixOb_iff S a).1 (Prod.ext (funext fun T => ?_) rfl)
    change (if eps I S T then P.pt (mu I T) else P.ptAt (a.1.ob T) (a.2 T)) = P.ptAt (a.1.ob T) (a.2 T)
    split_ifs with hT
    · exact ((ptAt_congr (key T hT) _ (P.grade_ptOb _)).trans (ptAt_ptOb _ _)).symm
    · rfl

/-! ### Pointed maps -/

section Pointed

variable {B : Type} [DecidableEq B] (d : A → B) (b₀ : B)

omit [DecidableEq A] in
/-- **The singleton criterion**: for an output point `b` of positive total grade,
`b ∉ d_I(S) ⇔ ∃ a ∈ d⁻¹(b) ∖ S, I(a) > 0`. -/
lemma not_mem_image_iff [DecidableEq A] (S : RigidSubset A a₀) {b : B} (hb : b ≠ b₀)
    (hpos : 0 < NatGrade.push d b₀ I b) :
    b ∉ (RigidSubset.image d b₀ I S).carrier ↔ ∃ a, d a = b ∧ a ∉ S.carrier ∧ 0 < I a := by
  constructor
  · intro hD
    by_contra hno
    push Not at hno
    have hall : ∀ a', d a' = b → a' ∈ S.carrier ∨ I a' = 0 := by
      intro a' ha'
      by_contra hc
      push Not at hc
      exact absurd (hno a' ha' hc.1) (by have := Nat.pos_of_ne_zero hc.2; omega)
    rw [NatGrade.push_apply_of_ne _ _ hb] at hpos
    obtain ⟨a, ha, hapos'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
    have had : d a = b := (Finset.mem_filter.1 ha).2
    have haS : a ∈ S.carrier := (hall a had).resolve_right hapos'
    exact hD ((mem_rigidImage).2 (Or.inr ⟨hb, ⟨a, haS, had⟩, hall⟩))
  · rintro ⟨a, had, haS, hapos⟩ hD
    rcases (mem_rigidImage).1 hD with h | ⟨-, -, hall⟩
    · exact hb h
    · rcases hall a had with h | h
      · exact haS h
      · rw [h] at hapos; exact lt_irrefl 0 hapos

omit [DecidableEq A] in
/-- **The reset predicate along a pointed map**: `ε_{I,S}(d^* Q) ⇔ ε_{d_* I, d_I(S)}(Q)`. -/
lemma eps_pullback_iff [DecidableEq A] (S : RigidSubset A a₀) (Q : RigidSubset B b₀) :
    eps I S (pullback (a₀ := a₀) d b₀ Q) ↔
      eps (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S) Q := by
  constructor
  · rintro ⟨t, ht, htS, hpos⟩
    rcases (mem_pullback (a₀ := a₀)).1 ht with rfl | ⟨hQ, hb⟩
    · rw [I.base] at hpos; exact absurd hpos (lt_irrefl 0)
    have hJ : 0 < NatGrade.push d b₀ I (d t) := by
      rw [NatGrade.push_apply_of_ne _ _ hb]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
    exact ⟨d t, hQ, (not_mem_image_iff d b₀ S hb hJ).2 ⟨t, rfl, htS, hpos⟩, hJ⟩
  · rintro ⟨b, hbQ, hbD, hpos⟩
    have hb : b ≠ b₀ := by rintro rfl; rw [NatGrade.push_apply_base] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨a, had, haS, hapos⟩ := (not_mem_image_iff d b₀ S hb hpos).1 hbD
    exact ⟨a, (mem_pullback (a₀ := a₀)).2 (Or.inr ⟨had ▸ hbQ, had ▸ hb⟩), haS, hapos⟩

omit [Fintype A] in
lemma reindexObj_cmpVal [Fintype A] (x : MayObj P.toPermCat A a₀) (Q Q' : RigidSubset B b₀) (h : Disj Q Q') :
    (MayObj.reindexObj d b₀ x).cmpVal Q Q' h =
      P.comp (P.ident (x.ob (pullback (a₀ := a₀) d b₀ (Q ⊔ Q'))))
        (x.cmpVal (pullback d b₀ Q) (pullback d b₀ Q') (pullback_disj h))
        ((P.tgt_ident _).trans (by rw [MayObj.src_cmpVal, pullback_sup])) := by
  change ((eqToHom _ ≫ x.cmp _ _ _ : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [ArrowCat.comp_val]
  exact ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _

lemma resetOb_reindex (S : RigidSubset A a₀) (a : FwdOb P I) (Q : RigidSubset B b₀) :
    resetOb S a (pullback (a₀ := a₀) d b₀ Q) =
      resetOb (RigidSubset.image d b₀ I S) (reindexOb d b₀ a) Q := by
  -- a block of total grade zero is the point case: both sides lie in `V_0 = ∗`
  by_cases hz : mu (NatGrade.push d b₀ I) Q = 0
  · refine P.eq_of_isPt (P.isPt_of_grade_zero ?_) (P.isPt_of_grade_zero ?_) ?_
    · rw [grade_resetOb, a.2, mu_pullback, hz]
    · rw [grade_resetOb, (reindexOb d b₀ a).2, hz]
    · rw [grade_resetOb, grade_resetOb, a.2, (reindexOb d b₀ a).2, mu_pullback]
  -- positive grade: the coordinate is reset on one side exactly when on the other
  by_cases h : eps I S (pullback (a₀ := a₀) d b₀ Q)
  · rw [resetOb_pos _ h, resetOb_pos _ ((eps_pullback_iff d b₀ S Q).1 h), mu_pullback]
  · rw [resetOb_neg _ h, resetOb_neg _ (fun h' => h ((eps_pullback_iff d b₀ S Q).2 h'))]
    rfl

/-- **Pointed maps intertwine the resets**: `d r_S = r_{d_I(S)} d` on objects. -/
theorem reindexOb_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) :
    reindexOb d b₀ (resetFwd S a) = resetFwd (RigidSubset.image d b₀ I S) (reindexOb d b₀ a) :=
  Subtype.ext (MayObj.ext_val (resetOb_reindex d b₀ S a) fun Q Q' h => by
    refine (reindexObj_cmpVal d b₀ (resetFwd S a).1 Q Q' h).trans ?_
    refine P.eq_of_sameLabel ((P.src_comp _ _ _).trans ((P.src_ident _).trans ((resetOb_reindex d b₀ S a _).trans
      (src_newCmp _ (resetOb (RigidSubset.image d b₀ I S) (reindexOb d b₀ a))
        (grade_resetOb _ (reindexOb d b₀ a)) Q Q' h).symm))) ?_
    have hmid : P.SameLabel (P.comp (P.ident ((resetFwd S a).1.ob (pullback (a₀ := a₀) d b₀ (Q ⊔ Q'))))
        ((resetFwd S a).1.cmpVal (pullback d b₀ Q) (pullback d b₀ Q') (pullback_disj h))
        ((P.tgt_ident _).trans (by rw [MayObj.src_cmpVal, pullback_sup])))
        ((reindexOb d b₀ a).1.cmpVal Q Q' h) := by
      rw [show (reindexOb d b₀ a).1.cmpVal Q Q' h = _ from reindexObj_cmpVal d b₀ a.1 Q Q' h]
      exact sameLabel_comp _ _ (sameLabel_ident (grade_resetOb S a _))
        (sameLabel_newCmp a.1 (resetOb S a) (grade_resetOb S a) _ _ (pullback_disj h)).symm
    exact hmid.trans (sameLabel_newCmp (reindexOb d b₀ a).1 _ (grade_resetOb _ (reindexOb d b₀ a)) Q Q' h))

/-- **Pointed maps intertwine the resets** on total arrows. -/
theorem reindexMor_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) :
    reindexMor d b₀ (resetMor S f) = resetMor (RigidSubset.image d b₀ I S) (reindexMor d b₀ f) :=
  FwdMor.ext' (congrArg Subtype.val (reindexOb_resetFwd d b₀ S f.srcOb))
    (congrArg Subtype.val (reindexOb_resetFwd d b₀ S f.tgtOb)) fun Q => by
    change newComp f.1.hom (resetRelabel S f.srcOb) (pullback d b₀ Q) = newComp _ _ Q
    refine P.eq_of_sameLabel ((src_newComp _ _ _).trans ((resetOb_reindex d b₀ S f.srcOb Q).trans
      (src_newComp (reindexMor d b₀ f).1.hom (resetRelabel _ (reindexMor d b₀ f).srcOb) Q).symm)) ?_
    exact (sameLabel_newComp f.1.hom (resetRelabel S f.srcOb) _).symm.trans
      (sameLabel_newComp (reindexMor d b₀ f).1.hom (resetRelabel _ (reindexMor d b₀ f).srcOb) Q)

/-- **Pointed maps preserve the fixed-record sections.** -/
theorem reindexOb_fix (S : RigidSubset A a₀) (a : FwdOb P I) (ha : resetFwd S a = a) :
    resetFwd (RigidSubset.image d b₀ I S) (reindexOb d b₀ a) = reindexOb d b₀ a := by
  rw [← reindexOb_resetFwd, ha]

end Pointed

end InversePair

end StableAdams.SectionedFibrationClassification
