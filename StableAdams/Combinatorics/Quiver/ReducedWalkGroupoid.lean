module

public import StableAdams.Combinatorics.Quiver.SignedWalk
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Signed reduction and the reduced-walk groupoid

Reduction and localization for the
signed walks of `DegreewiseHammockComparison.SignedPath` on an arbitrary quiver `G` (loops, parallel generators,
empty walks and disconnected `G` included):

* `Step`: deletion of two adjacent inverse letters; `reduces_red` (every walk reduces to
  `red p`), `red_step` (`red` is invariant under cancellation) and **`red_unique`**: every reduced
  descendant of `p` is `red p` — the unique reduced normal form;
* `red_append_red_left/right`: `red (red u v) = red (u v) = red (u red v)`;
* `RedGpd V`: the groupoid of reduced walks, composed by concatenation followed by reduction,
  with inverse the reversed walk with opposite signs;
* `Q : Paths V ⥤ RedGpd V`: positive paths as positive words;
* `strictUniversalProperty`, `isLocalization`: `Q` is a localization of `Path(G)` at all its
  arrows (`Functor.IsLocalization ⊤`), with lift evaluating positive letters by the functor and
  negative ones by inverses (`lift_map_cons`); `toLoc`, `fromLoc`, `toLoc_fromLoc`,
  `fromLoc_toLoc`: the isomorphism of categories with Mathlib's localization construction
  `(⊤ : MorphismProperty (Paths V)).Localization`, under `Path(G)`.
-/

open CategoryTheory Quiver

universe v u w w'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath

variable {V : Type u} [Quiver.{v} V]

/-! ### Letters -/

@[simp] lemma Letter.inv_inv {a b : V} (l : Letter a b) : l.inv.inv = l := by
  cases l <;> rfl

lemma isInv_iff {a b c : V} (l₁ : Letter a b) (l₂ : Letter b c) :
    IsInv l₁ l₂ ↔ ∃ h : c = a, (h ▸ l₂ : Letter b a) = l₁.inv := Iff.rfl

lemma not_isInv_pos_pos {a b c : V} (e : a ⟶ b) (e' : b ⟶ c) :
    ¬ IsInv (Letter.pos e) (Letter.pos e') := by
  rintro ⟨h, h'⟩
  subst h
  cases h'

/-! ### Concatenation and reversal -/

/-- Concatenation of walks. -/
def wapp {x y : V} (p : Walk V x y) : {z : V} → Walk V y z → Walk V x z
  | _, .nil => p
  | _, .cons q l => ((wapp p q)).cons l

@[simp] lemma append_nil {x y : V} (p : Walk V x y) : (wapp p .nil) = p := rfl

@[simp] lemma append_cons {x y b c : V} (p : Walk V x y) (q : Walk V y b) (l : Letter b c) :
    (wapp p (q.cons l)) = ((wapp p q)).cons l := rfl

@[simp] lemma nil_append {x y : V} : ∀ (p : Walk V x y), (wapp (Walk.nil : Walk V x x) p) = p
  | .nil => rfl
  | .cons p l => by rw [append_cons, nil_append p]

lemma append_assoc {x y z : V} (p : Walk V x y) (q : Walk V y z) :
    ∀ {t : V} (r : Walk V z t), (wapp ((wapp p q)) r) = (wapp p ((wapp q r)))
  | _, .nil => rfl
  | _, .cons r l => by rw [append_cons, append_cons, append_cons, append_assoc p q r]

/-- The reversed walk with opposite signs. -/
def wrev {x : V} : {y : V} → Walk V x y → Walk V y x
  | _, .nil => .nil
  | _, .cons p l => (wapp ((Walk.nil : Walk V _ _).cons l.inv) (wrev p))

lemma rev_append {x y : V} (p : Walk V x y) :
    ∀ {z : V} (q : Walk V y z), (wrev ((wapp p q))) = (wapp (wrev q) (wrev p))
  | _, .nil => by simp [wrev]
  | _, .cons q l => by
    rw [append_cons, wrev, wrev, rev_append p q, append_assoc]

lemma rev_rev {x : V} : ∀ {y : V} (p : Walk V x y), (wrev (wrev p)) = p
  | _, .nil => rfl
  | _, .cons p l => by
    rw [wrev, rev_append, rev_rev p]
    simp [wrev]

/-! ### The stack algorithm -/

lemma push_of_lastOK {x b c : V} (q : Walk V x b) (l : Letter b c) (h : LastOK q l) :
    push q l = q.cons l := by
  cases q with
  | nil => rfl
  | cons q l' => rw [push_cons, dite_eq_right h]

/-- **The stack property**: pushing a letter and then its inverse onto a reduced walk returns the
walk. -/
theorem push_push_inv {x b c : V} {s : Walk V x b} (hs : Reduced s) (l : Letter b c) :
    push (push s l) l.inv = s := by
  cases s with
  | nil =>
    change push (Walk.nil.cons l) l.inv = _
    rw [push_cons, dite_eq_left (isInv_inv l)]
    rfl
  | cons q l' =>
    rw [push_cons]
    split_ifs with h
    · obtain ⟨hca, hl⟩ := h
      subst hca
      change l = l'.inv at hl
      subst hl
      change push q l'.inv.inv = q.cons l'
      rw [Letter.inv_inv]
      exact push_of_lastOK q l' hs.2
    · rw [push_cons, dite_eq_left (isInv_inv l)]
      rfl

/-- Pushing the letters of a walk onto a stack. -/
def pushAll {x b : V} (s : Walk V x b) : {d : V} → Walk V b d → Walk V x d
  | _, .nil => s
  | _, .cons v l => push (pushAll s v) l

lemma reduced_pushAll {x b : V} {s : Walk V x b} (hs : Reduced s) :
    ∀ {d : V} (v : Walk V b d), Reduced (pushAll s v)
  | _, .nil => hs
  | _, .cons v l => reduced_push (reduced_pushAll hs v) l

lemma pushAll_append {x b : V} (s : Walk V x b) {d : V} (v : Walk V b d) :
    ∀ {e : V} (w : Walk V d e), pushAll s ((wapp v w)) = pushAll (pushAll s v) w
  | _, .nil => rfl
  | _, .cons w l => by
    change push (pushAll s ((wapp v w))) l = push (pushAll (pushAll s v) w) l
    rw [pushAll_append s v w]

lemma red_eq_pushAll {x : V} : ∀ {y : V} (p : Walk V x y), red p = pushAll .nil p
  | _, .nil => rfl
  | _, .cons p l => by
    change push (red p) l = push (pushAll .nil p) l
    rw [red_eq_pushAll p]

lemma red_append {x b : V} (u : Walk V x b) :
    ∀ {d : V} (v : Walk V b d), red ((wapp u v)) = pushAll (red u) v
  | _, .nil => rfl
  | _, .cons v l => by
    change push (red ((wapp u v))) l = push (pushAll (red u) v) l
    rw [red_append u v]

/-! ### Cancellation -/

/-- **Signed cancellation**: deletion of two adjacent inverse letters. -/
inductive Step {x : V} : {y : V} → Walk V x y → Walk V x y → Prop
  | cancel {b c y : V} (u : Walk V x b) (l : Letter b c) (w : Walk V b y) :
      Step ((wapp ((u.cons l).cons l.inv) w)) ((wapp u w))

lemma Step.cons {x y z : V} {p q : Walk V x y} (h : Step p q) (l : Letter y z) :
    Step (p.cons l) (q.cons l) := by
  cases h with
  | cancel u l' w => exact Step.cancel u l' (w.cons l)

lemma pushAll_step {x b : V} {s : Walk V x b} (hs : Reduced s) {d : V} {p q : Walk V b d}
    (h : Step p q) : pushAll s p = pushAll s q := by
  cases h with
  | cancel u l w =>
    rw [pushAll_append, pushAll_append]
    congr 1
    exact push_push_inv (reduced_pushAll hs u) l

lemma pushAll_rtc {x b : V} {s : Walk V x b} (hs : Reduced s) {d : V} {p q : Walk V b d}
    (h : Relation.ReflTransGen Step p q) : pushAll s p = pushAll s q := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (pushAll_step hs h)

/-- `red` is invariant under cancellation. -/
theorem red_step {x y : V} {p q : Walk V x y} (h : Step p q) : red p = red q := by
  rw [red_eq_pushAll, red_eq_pushAll]
  exact pushAll_step (s := (Walk.nil : Walk V x x)) trivial h

lemma rtc_cons {x y z : V} {p q : Walk V x y} (h : Relation.ReflTransGen Step p q)
    (l : Letter y z) : Relation.ReflTransGen Step (p.cons l) (q.cons l) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.cons l)

lemma rtc_push {x b c : V} (r : Walk V x b) (l : Letter b c) :
    Relation.ReflTransGen Step (r.cons l) (push r l) := by
  cases r with
  | nil => exact Relation.ReflTransGen.refl
  | cons q l' =>
    rw [push_cons]
    split_ifs with h
    · obtain ⟨hca, hl⟩ := h
      subst hca
      change l = l'.inv at hl
      subst hl
      exact Relation.ReflTransGen.single (Step.cancel q l' .nil)
    · exact Relation.ReflTransGen.refl

/-- Every walk reduces to `red p` by cancellations. -/
theorem reduces_red {x : V} : ∀ {y : V} (p : Walk V x y), Relation.ReflTransGen Step p (red p)
  | _, .nil => Relation.ReflTransGen.refl
  | _, .cons p l => (rtc_cons (reduces_red p) l).trans (rtc_push (red p) l)

/-- **Uniqueness of the reduced normal form**: every reduced descendant of `p` is `red p`. -/
theorem red_unique {x y : V} {p q : Walk V x y} (h : Relation.ReflTransGen Step p q)
    (hq : Reduced q) : q = red p := by
  have : red p = red q := by
    clear hq
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (red_step h)
  rw [this, red_of_reduced q hq]

lemma red_red {x y : V} (p : Walk V x y) : red (red p) = red p :=
  red_of_reduced _ (reduced_red p)

lemma pushAll_red {x b : V} {s : Walk V x b} (hs : Reduced s) {d : V} (w : Walk V b d) :
    pushAll s (red w) = pushAll s w :=
  (pushAll_rtc hs (reduces_red w)).symm

/-- `red (red u v) = red (u v)`. -/
theorem red_append_red_left {x y z : V} (u : Walk V x y) (v : Walk V y z) :
    red ((wapp (red u) v)) = red ((wapp u v)) := by
  rw [red_append, red_append, red_red]

/-- `red (u red v) = red (u v)`. -/
theorem red_append_red_right {x y z : V} (u : Walk V x y) (v : Walk V y z) :
    red ((wapp u (red v))) = red ((wapp u v)) := by
  rw [red_append, red_append, pushAll_red (reduced_red u)]

lemma rtc_append_rev {x : V} : ∀ {y : V} (p : Walk V x y),
    Relation.ReflTransGen Step ((wapp p (wrev p))) .nil
  | _, .nil => Relation.ReflTransGen.refl
  | _, .cons p l => by
    rw [wrev, ← append_assoc]
    exact Relation.ReflTransGen.head (Step.cancel p l (wrev p)) (rtc_append_rev p)

lemma red_append_rev {x y : V} (p : Walk V x y) : red ((wapp p (wrev p))) = .nil :=
  (red_unique (rtc_append_rev p) trivial).symm

lemma red_rev_append {x y : V} (p : Walk V x y) : red ((wapp (wrev p) p)) = .nil := by
  have := red_append_rev (wrev p)
  rwa [rev_rev] at this

/-! ### The reduced-walk groupoid -/

variable (V) in
/-- **The reduced-walk groupoid** (objects of `G`). -/
def RedGpd : Type u := V

/-- A vertex as an object of the reduced groupoid. -/
abbrev toR (x : V) : RedGpd V := x

instance : Category.{max u v} (RedGpd V) where
  Hom x y := {p : Walk V x y // Reduced p}
  id x := ⟨.nil, trivial⟩
  comp p q := ⟨red ((wapp p.1 q.1)), reduced_red _⟩
  id_comp p := Subtype.ext ((congrArg red (nil_append p.1)).trans (red_of_reduced _ p.2))
  comp_id p := Subtype.ext (red_of_reduced _ p.2)
  assoc p q r := Subtype.ext ((red_append_red_left _ _).trans
    ((congrArg red (append_assoc _ _ _)).trans (red_append_red_right _ _).symm))

lemma comp_val {x y z : RedGpd V} (p : x ⟶ y) (q : y ⟶ z) :
    (p ≫ q).1 = red ((wapp p.1 q.1)) := rfl

lemma id_val (x : RedGpd V) : (𝟙 x : x ⟶ x).1 = .nil := rfl

@[ext] lemma RedGpd.hom_ext {x y : RedGpd V} {p q : x ⟶ y} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

instance : Groupoid (RedGpd V) where
  inv p := ⟨red (wrev p.1), reduced_red _⟩
  inv_comp p := Subtype.ext ((red_append_red_left _ _).trans (red_rev_append _))
  comp_inv p := Subtype.ext ((red_append_red_right _ _).trans (red_append_rev _))

/-! ### Positive paths -/

/-- A positive path as a positive word. -/
def posW {a : V} : {b : V} → Path a b → Walk V a b
  | _, .nil => .nil
  | _, .cons p e => (posW p).cons (.pos e)

lemma reduced_posW {a : V} : ∀ {b : V} (p : Path a b), Reduced (posW p)
  | _, .nil => trivial
  | _, .cons p e => by
    refine ⟨reduced_posW p, ?_⟩
    cases p with
    | nil => trivial
    | cons p e' => exact not_isInv_pos_pos e' e

lemma posW_comp {a b : V} (p : Path a b) : ∀ {c : V} (q : Path b c),
    posW (p.comp q) = (wapp (posW p) (posW q))
  | _, .nil => rfl
  | _, .cons q e => by
    change (posW (p.comp q)).cons _ = ((wapp (posW p) (posW q))).cons _
    rw [posW_comp p q]

variable (V) in
/-- **The positive-path functor** `Path(G) → Path(G)[Path(G)⁻¹]`. -/
def Q : Paths V ⥤ RedGpd V where
  obj x := x
  map p := ⟨posW p, reduced_posW p⟩
  map_id _ := rfl
  map_comp p q := Subtype.ext (((posW_comp p q).trans
    (red_of_reduced _ ((posW_comp p q) ▸ reduced_posW (p.comp q))).symm))

@[simp] lemma Q_map_val {a b : Paths V} (p : a ⟶ b) : ((Q V).map p).1 = posW p := rfl


/-! ### The universal property of the localization at all positive paths -/

lemma Q_inverts : (⊤ : MorphismProperty (Paths V)).IsInvertedBy (Q V) :=
  fun _ _ _ _ => inferInstance

section Lift

variable {E : Type w} [Category.{w'} E] (F : Paths V ⥤ E)
  (hF : (⊤ : MorphismProperty (Paths V)).IsInvertedBy F)

/-- The evaluation of a signed letter: a positive letter by `F`, a negative one by the inverse. -/
def evalL : {a b : V} → Letter a b → (F.obj a ⟶ F.obj b)
  | _, _, .pos e => F.map e.toPath
  | _, _, .neg e => @inv _ _ _ _ (F.map e.toPath) (hF _ trivial)

/-- The evaluation of a signed walk. -/
def evalW {x : V} : {y : V} → Walk V x y → (F.obj x ⟶ F.obj y)
  | _, .nil => 𝟙 _
  | _, .cons p l => evalW p ≫ evalL F hF l

lemma evalL_inv {a b : V} (l : Letter a b) : evalL F hF l ≫ evalL F hF l.inv = 𝟙 _ := by
  cases l with
  | pos e =>
    have := hF (e.toPath) trivial
    change F.map e.toPath ≫ inv (F.map e.toPath) = 𝟙 _
    exact IsIso.hom_inv_id _
  | neg e =>
    have := hF (e.toPath) trivial
    change inv (F.map e.toPath) ≫ F.map e.toPath = 𝟙 _
    exact IsIso.inv_hom_id _

lemma evalW_append {x y : V} (p : Walk V x y) :
    ∀ {z : V} (q : Walk V y z), evalW F hF (wapp p q) = evalW F hF p ≫ evalW F hF q
  | _, .nil => (Category.comp_id _).symm
  | _, .cons q l => by
    change evalW F hF (wapp p q) ≫ _ = _ ≫ evalW F hF q ≫ _
    rw [evalW_append p q, Category.assoc]

lemma evalW_step {x y : V} {p q : Walk V x y} (h : Step p q) : evalW F hF p = evalW F hF q := by
  cases h with
  | cancel u l w =>
    rw [evalW_append, evalW_append]
    congr 1
    change (evalW F hF u ≫ evalL F hF l) ≫ evalL F hF l.inv = evalW F hF u
    rw [Category.assoc, evalL_inv, Category.comp_id]

lemma evalW_rtc {x y : V} {p q : Walk V x y} (h : Relation.ReflTransGen Step p q) :
    evalW F hF p = evalW F hF q := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (evalW_step F hF h)

lemma evalW_red {x y : V} (p : Walk V x y) : evalW F hF (red p) = evalW F hF p :=
  (evalW_rtc F hF (reduces_red p)).symm

/-- **The lift** `Path(G)[Path(G)⁻¹] → E` of a functor inverting all positive paths: positive
letters are evaluated by `F`, negative letters by the inverses. -/
def lift : RedGpd V ⥤ E where
  obj x := F.obj x
  map p := evalW F hF p.1
  map_id _ := rfl
  map_comp p q := (evalW_red F hF _).trans (evalW_append F hF _ _)

lemma lift_map_cons {x y z : V} (p : Walk V x y) (l : Letter y z)
    (hp : Reduced (p.cons l)) :
    (lift F hF).map (⟨p.cons l, hp⟩ : toR x ⟶ toR z) =
      (lift F hF).map (⟨p, hp.1⟩ : toR x ⟶ toR y) ≫ evalL F hF l := rfl

theorem fac : Q V ⋙ lift F hF = F := by
  refine Paths.ext_functor rfl fun a b e => ?_
  change 𝟙 _ ≫ F.map e.toPath = 𝟙 _ ≫ F.map e.toPath ≫ 𝟙 _
  simp

end Lift

/-- The one-letter morphism. -/
def letHom {a b : V} (l : Letter a b) : toR a ⟶ toR b :=
  ⟨Walk.nil.cons l, ⟨trivial, trivial⟩⟩

lemma evalL_Q {a b : V} (l : Letter a b) : evalL (Q V) Q_inverts l = letHom l := by
  cases l with
  | pos e => rfl
  | neg e =>
    change @inv _ _ _ _ ((Q V).map e.toPath) _ = _
    refine IsIso.inv_eq_of_hom_inv_id (RedGpd.hom_ext ?_)
    exact push_push_inv (s := Walk.nil) (by exact trivial) (Letter.pos e)

/-- **Every reduced walk is the composite of its letters** in the groupoid. -/
lemma hom_eq_evalW {x : V} : ∀ {y : V} (p : Walk V x y) (hp : Reduced p),
    (⟨p, hp⟩ : toR x ⟶ toR y) = evalW (Q V) Q_inverts p
  | _, .nil, _ => rfl
  | _, .cons p l, hp => by
    change _ = evalW (Q V) Q_inverts p ≫ evalL (Q V) Q_inverts l
    rw [← hom_eq_evalW p hp.1, evalL_Q]
    exact RedGpd.hom_ext (red_of_reduced _ hp).symm

lemma map_evalW {E : Type w} [Category.{w'} E] (G : RedGpd V ⥤ E) {x : V} :
    ∀ {y : V} (p : Walk V x y), G.map (evalW (Q V) Q_inverts p) =
      evalW (Q V ⋙ G) (fun _ _ f _ => (inferInstance : IsIso (G.map ((Q V).map f)))) p
  | _, .nil => G.map_id _
  | _, .cons p l => by
    change G.map (_ ≫ _) = _ ≫ _
    rw [G.map_comp, map_evalW G p]
    congr 1
    cases l with
    | pos e => rfl
    | neg e =>
      change G.map (@inv _ _ _ _ ((Q V).map e.toPath) _) = @inv _ _ _ _ (G.map ((Q V).map e.toPath)) _
      exact Functor.map_inv G _

lemma evalW_heq {E : Type w} [Category.{w'} E] {G₁ G₂ : Paths V ⥤ E} (h : G₁ = G₂)
    (h₁ : (⊤ : MorphismProperty (Paths V)).IsInvertedBy G₁)
    (h₂ : (⊤ : MorphismProperty (Paths V)).IsInvertedBy G₂) {x y : V} (p : Walk V x y) :
    HEq (evalW G₁ h₁ p) (evalW G₂ h₂ p) := by
  subst h
  rfl

theorem uniq {E : Type w} [Category.{w'} E] (F₁ F₂ : RedGpd V ⥤ E) (h : Q V ⋙ F₁ = Q V ⋙ F₂) :
    F₁ = F₂ := by
  refine Functor.hext (fun x => congrArg (fun G : Paths V ⥤ E => G.obj x) h) fun x y p => ?_
  obtain ⟨p, hp⟩ := p
  have e : (⟨p, hp⟩ : x ⟶ y) = evalW (Q V) Q_inverts p := hom_eq_evalW p hp
  rw [e]
  exact HEq.trans (heq_of_eq (map_evalW F₁ p))
    ((evalW_heq h _ _ p).trans (heq_of_eq (map_evalW F₂ p).symm))

/-- **The strict universal property of the localization at all arrows of `Path(G)`.** -/
def strictUniversalProperty (E : Type w) [Category.{w'} E] :
    Localization.StrictUniversalPropertyFixedTarget (Q V) (⊤ : MorphismProperty (Paths V)) E where
  inverts := Q_inverts
  lift F hF := lift F hF
  fac F hF := fac F hF
  uniq F₁ F₂ h := uniq F₁ F₂ h

/-- **`Q : Path(G) → RedGpd` is the localization at all arrows**: the reduced signed walks form
`Path(G)[Path(G)⁻¹]`. -/
instance isLocalization : (Q V).IsLocalization (⊤ : MorphismProperty (Paths V)) :=
  Functor.IsLocalization.mk' _ _ (strictUniversalProperty _) (strictUniversalProperty _)

/-- From the reduced groupoid to the stipulated localization construction. -/
def toLoc : RedGpd V ⥤ (⊤ : MorphismProperty (Paths V)).Localization :=
  lift (⊤ : MorphismProperty (Paths V)).Q (MorphismProperty.Q_inverts _)

/-- From the stipulated localization construction to the reduced groupoid. -/
def fromLoc : (⊤ : MorphismProperty (Paths V)).Localization ⥤ RedGpd V :=
  Localization.Construction.lift (Q V) Q_inverts

theorem Q_toLoc : Q V ⋙ toLoc = (⊤ : MorphismProperty (Paths V)).Q := fac _ _

theorem Q_fromLoc : (⊤ : MorphismProperty (Paths V)).Q ⋙ fromLoc = Q V :=
  Localization.Construction.fac _ _

/-- **The two are inverse isomorphisms of categories under `Path(G)`.** -/
theorem toLoc_fromLoc : toLoc ⋙ fromLoc = 𝟭 (RedGpd V) := by
  refine uniq _ _ ?_
  rw [← Functor.assoc, Q_toLoc, Q_fromLoc]
  rfl

theorem fromLoc_toLoc :
    fromLoc ⋙ toLoc = 𝟭 ((⊤ : MorphismProperty (Paths V)).Localization) := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Q_fromLoc, Q_toLoc]
  rfl

end StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed

end
