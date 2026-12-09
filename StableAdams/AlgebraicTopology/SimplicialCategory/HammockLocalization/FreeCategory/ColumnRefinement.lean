module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutWord
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Refining forward columns at their `E` letters

Each positive arrow is cut
immediately before and after each of its `E` letters; the new intermediate objects are the
source and target of that very generator, independent of row, and their vertical arrows are
identities; the cut is unique.

* `IsWCol`, `AllWP`: columns (paths) with all components in `W = Path(M)`; steps preserve them;
* `IsFwdFact p α`: `p` is a word of forward columns composing to `α`; `FwdFact r α` for cut words;
* `exists_fwdFact`: **every forward column has a factorization through `W` columns and constant
  `E` columns** (the components of a forward column share their `E` letters, with constant middle
  words, by `last_unique` and naturality);
* `bnorm_eq_of_fwdFact`: **any two such factorizations have the same block normal form**.
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

/-! ### `W` columns -/

/-- A column all of whose components lie in `W = Path(M)`. -/
def IsWCol {F G : Ch M E q} : Column F G → Prop
  | .fwd α => ∀ j, IsM (α.app j)
  | .bwd _ _ => True

/-- A word all of whose columns lie in `W`. -/
def AllWP {F : Ch M E q} : {G : Ch M E q} → Path F G → Prop
  | _, Path.nil => True
  | _, Path.cons p c => AllWP p ∧ IsWCol c

lemma allWP_comp {F G : Ch M E q} (p : Path F G) : ∀ {H : Ch M E q} (r : Path G H),
    AllWP (p.comp r) ↔ AllWP p ∧ AllWP r
  | _, Path.nil => by simp [AllWP]
  | _, Path.cons r c => by
    rw [Path.comp_cons]
    change (AllWP (p.comp r) ∧ IsWCol c) ↔ AllWP p ∧ (AllWP r ∧ IsWCol c)
    rw [allWP_comp p r]; tauto

lemma allWP_of_step {F G : Ch M E q} {p p' : Path F G} (h : Step p p') (hp : AllWP p) :
    AllWP p' := by
  cases h with
  | compFwd p α α' r =>
    rw [allWP_comp] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    refine ⟨⟨h1, fun j => ?_⟩, h4⟩
    exact (isM_comp _ _).2 ⟨h2 j, h3 j⟩
  | compBwd p β hβ β' hβ' r =>
    rw [allWP_comp] at hp ⊢
    exact ⟨⟨hp.1.1.1, trivial⟩, hp.2⟩
  | del p e he r =>
    rw [allWP_comp] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩

lemma allWP_of_rtg {F G : Ch M E q} {p p' : Path F G} (h : Relation.ReflTransGen Step p p')
    (hp : AllWP p) : AllWP p' := by
  induction h with
  | refl => exact hp
  | tail _ hs ih => exact allWP_of_step hs ih

lemma allWP_norm {F G : Ch M E q} (p : Path F G) (hp : AllWP p) : AllWP (norm p) :=
  allWP_of_rtg (reflTransGen_norm p) hp

/-- All blocks of a cut word lie in `W`. -/
def EW.AllW {F : Ch M E q} : {G : Ch M E q} → EW F G → Prop
  | _, EW.blk p => AllWP p
  | _, EW.ex r _ p => EW.AllW r ∧ AllWP p

lemma EW.allW_bnorm {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G), r.AllW → r.bnorm.AllW
  | _, EW.blk p, h => allWP_norm p h
  | _, EW.ex r _ p, h => ⟨allW_bnorm r h.1, allWP_norm p h.2⟩

lemma EW.allW_appendBlk {F G H : Ch M E q} (r : EW F G) (p : Path G H) (hr : r.AllW)
    (hp : AllWP p) : (r.appendBlk p).AllW := by
  cases r with
  | blk p' => exact (allWP_comp _ _).2 ⟨hr, hp⟩
  | ex r e p' => exact ⟨hr.1, (allWP_comp _ _).2 ⟨hr.2, hp⟩⟩

lemma EW.allW_append {F G : Ch M E q} (r : EW F G) (hr : r.AllW) : ∀ {H : Ch M E q}
    (r' : EW G H), r'.AllW → (r.append r').AllW
  | _, EW.blk p, h => allW_appendBlk r p hr h
  | _, EW.ex r' _ p, h => ⟨allW_append r hr r' h.1, h.2⟩

/-! ### Forward factorizations -/

/-- `p` is a word of forward columns composing to `α`. -/
inductive IsFwdFact {F : Ch M E q} : {G : Ch M E q} → Path F G → (F.F ⟶ G.F) → Prop
  | nil : IsFwdFact Path.nil (𝟙 _)
  | cons {G H : Ch M E q} {p : Path F G} {β : F.F ⟶ G.F} (h : IsFwdFact p β) (γ : G.F ⟶ H.F) :
      IsFwdFact (p.cons (Column.fwd γ)) (β ≫ γ)

lemma IsFwdFact.congr {F G : Ch M E q} {p : Path F G} {α α' : F.F ⟶ G.F} (h : IsFwdFact p α)
    (e : α = α') : IsFwdFact p α' := e ▸ h

lemma isFwdFact_single {F G : Ch M E q} (α : F.F ⟶ G.F) :
    IsFwdFact (Path.nil.cons (Column.fwd α)) α :=
  (IsFwdFact.cons IsFwdFact.nil α).congr (Category.id_comp α)

lemma IsFwdFact.isM {F G : Ch M E q} {p : Path F G} {α : F.F ⟶ G.F} (h : IsFwdFact p α)
    (hp : AllWP p) (j : Fin (q + 1)) : IsM (α.app j) := by
  induction h with
  | nil => exact isM_nil _
  | cons h γ ih => exact (isM_comp _ _).2 ⟨ih hp.1, hp.2 j⟩

/-- **The normal form of a forward word depends only on its composite.** -/
lemma IsFwdFact.norm_eq {F G : Ch M E q} {p : Path F G} {α : F.F ⟶ G.F} (h : IsFwdFact p α) :
    norm p = norm (Path.nil.cons (Column.fwd α)) := by
  induction h with
  | nil =>
    exact (norm_eq_of_step (Step.del Path.nil (Column.fwd (𝟙 F.F)) (Column.IsId.fwd F)
      Path.nil)).symm
  | cons h γ ih =>
    rename_i G' H' p' β
    have e1 : norm (p'.cons (Column.fwd γ)) = norm ((norm p').cons (Column.fwd γ)) := by
      have := norm_comp_norm_left p' (show G' ⟶ H' from Column.fwd γ).toPath
      simpa using this.symm
    rw [e1, ih]
    have e2 := norm_comp_norm_left (Path.nil.cons (Column.fwd β) : Path F G')
      (show G' ⟶ H' from Column.fwd γ).toPath
    simp only [Path.comp_toPath_eq_cons] at e2
    rw [e2]
    exact norm_eq_of_step (Step.compFwd Path.nil β γ Path.nil)

/-- A cut word of forward columns and `E` columns composing to `α`. -/
def EW.FwdFact {F : Ch M E q} : {G : Ch M E q} → EW F G → (F.F ⟶ G.F) → Prop
  | _, EW.blk p, α => IsFwdFact p α
  | _, @EW.ex _ _ _ _ _ a b _ r e p, α => ∃ (β : F.F ⟶ (cc q a).F) (γ : (cc q b).F ⟶ _),
      EW.FwdFact r β ∧ IsFwdFact p γ ∧ α = β ≫ eNat e ≫ γ

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

/-! ### Forward columns share their `E` letters -/

/-- The number of `E` letters of an arrow of `C`. -/
def nEc {x y : Cf M E} (f : x ⟶ y) : ℕ := @nE V M E x y f

/-- An arrow of `C` lies in `W`. -/
def IsMc {x y : Cf M E} (f : x ⟶ y) : Prop := nEc f = 0

lemma nEc_comp {x y z : Cf M E} (f : x ⟶ y) (g : y ⟶ z) : nEc (f ≫ g) = nEc f + nEc g :=
  @nE_comp V M E x y f z g

lemma isMc_comp {x y z : Cf M E} (f : x ⟶ y) (g : y ⟶ z) : IsMc (f ≫ g) ↔ IsMc f ∧ IsMc g := by
  unfold IsMc; rw [nEc_comp]; omega

lemma eArr_comp {x y : Cf M E} {a b : V} (v : x ⟶ vx a) (e : E a b) (s : vx b ⟶ y) :
    (v ≫ eArr e ≫ s : x ⟶ y) = @Path.comp (MEQ M E) _ x _ _ (@Path.cons (MEQ M E) _ x a b v (eA e)) s :=
  (@Path.comp_assoc (MEQ M E) _ x a b y v _ s).symm.trans
    (congrArg (fun t => @Path.comp (MEQ M E) _ x b y t s) (@Path.comp_toPath_eq_cons (MEQ M E) _ x a b v (eA e)))

lemma nEc_eArr {x y : Cf M E} {a b : V} (v : x ⟶ vx a) (e : E a b) (s : vx b ⟶ y) (hs : IsMc s) :
    nEc (v ≫ eArr e ≫ s) = nEc v + 1 := by
  rw [eArr_comp]; exact @nE_last V M E x y a b v e s hs

/-- **Cancellation at the last `E` letter**, for arrows of `C`. -/
theorem last_unique_c {x y : Cf M E} {c d c' d' : V} (v : x ⟶ vx c) (e : E c d) (s : vx d ⟶ y)
    (v' : x ⟶ vx c') (e' : E c' d') (s' : vx d' ⟶ y) (hs : IsMc s) (hs' : IsMc s')
    (h : v ≫ eArr e ≫ s = v' ≫ eArr e' ≫ s') :
    c = c' ∧ d = d' ∧ HEq v v' ∧ HEq e e' ∧ HEq s s' :=
  @last_unique V M E x c d c' d' v e v' e' y s s' hs hs'
    ((eArr_comp v e s).symm.trans (h.trans (eArr_comp v' e' s')))

/-- A decomposition at the last `E` letter, for arrows of `C`. -/
theorem exists_last_c {x y : Cf M E} (f : x ⟶ y) (h : ¬ IsMc f) :
    ∃ (c d : V) (v : x ⟶ vx c) (e : E c d) (s : vx d ⟶ y), IsMc s ∧ f = v ≫ eArr e ≫ s := by
  obtain ⟨c, d, v, e, s, hs, hf⟩ := @exists_last V M E x y f h
  exact ⟨c, d, v, e, s, hs, hf.trans (eArr_comp v e s).symm⟩

lemma nEc_app {F G : Ch M E q} (α : F.F ⟶ G.F) (i j : Fin (q + 1)) (hij : i ≤ j) :
    nEc (α.app i) = nEc (α.app j) := by
  have h1 := congrArg nEc (α.naturality (homOfLE hij))
  rw [nEc_comp, nEc_comp, show nEc (F.F.map (homOfLE hij)) = 0 from F.mem _,
    show nEc (G.F.map (homOfLE hij)) = 0 from G.mem _] at h1
  omega

lemma nEc_app_zero {F G : Ch M E q} (α : F.F ⟶ G.F) (j : Fin (q + 1)) :
    nEc (α.app j) = nEc (α.app 0) := (nEc_app α 0 j (Fin.zero_le j)).symm

/-- **The uniform last-letter decomposition of a forward column.** -/
theorem fwd_split {F G : Ch M E q} (α : F.F ⟶ G.F) (h : ¬ IsMc (α.app 0)) :
    ∃ (a b : V) (e : E a b) (v : F.F ⟶ (cc q a).F) (s : (cc q b).F ⟶ G.F),
      (∀ j, IsMc (s.app j)) ∧ α = v ≫ eNat e ≫ s := by
  obtain ⟨c, d, v0, e, s0, hs0, h0⟩ := exists_last_c (α.app 0) h
  -- every row decomposes at the same letter
  have hrow : ∀ j : Fin (q + 1), ∃ (vj : F.F.obj j ⟶ vx c) (sj : vx d ⟶ G.F.obj j),
      IsMc sj ∧ α.app j = vj ≫ eArr e ≫ sj := by
    intro j
    have hn := α.naturality (homOfLE (Fin.zero_le j))
    rw [h0, Category.assoc, Category.assoc] at hn
    have hj : ¬ IsMc (α.app j) := by
      unfold IsMc; rw [nEc_app_zero, h0, nEc_eArr _ _ _ hs0]; omega
    obtain ⟨c', d', vj, ej, sj, hsj, hj'⟩ := exists_last_c (α.app j) hj
    rw [hj', ← Category.assoc] at hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := last_unique_c _ _ _ _ _ _ hsj
      ((isMc_comp _ _).2 ⟨hs0, G.mem _⟩) hn
    subst r1 r2
    obtain rfl := eq_of_heq r4
    exact ⟨vj, sj, hsj, hj'⟩
  choose vj sj hsj hαj using hrow
  have nat : ∀ (i j : Fin (q + 1)) (hij : i ≤ j),
      F.F.map (homOfLE hij) ≫ vj j = vj i ∧ sj j = sj i ≫ G.F.map (homOfLE hij) := by
    intro i j hij
    have hn := α.naturality (homOfLE hij)
    rw [hαj i, hαj j] at hn
    simp only [Category.assoc] at hn
    rw [← Category.assoc (F.F.map _) (vj j)] at hn
    obtain ⟨-, -, r3, -, r5⟩ := last_unique_c _ _ _ _ _ _ (hsj j)
      ((isMc_comp _ _).2 ⟨hsj i, G.mem _⟩) hn
    exact ⟨eq_of_heq r3, eq_of_heq r5⟩
  refine ⟨c, d, e, ⟨fun j => vj j, fun i j f => ?_⟩, ⟨fun j => sj j, fun i j f => ?_⟩,
    hsj, ?_⟩
  · change F.F.map f ≫ vj j = vj i ≫ 𝟙 _
    rw [Category.comp_id, show f = homOfLE (leOfHom f) from rfl, (nat i j (leOfHom f)).1]
  · change 𝟙 _ ≫ sj j = sj i ≫ G.F.map f
    rw [Category.id_comp, show f = homOfLE (leOfHom f) from rfl, ← (nat i j (leOfHom f)).2]
  · ext j
    exact hαj j

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

/-! ### Existence and uniqueness of factorizations -/

lemma nEc_eNat {F G : Ch M E q} {a b : V} (v : F.F ⟶ (cc q a).F) (e : E a b)
    (s : (cc q b).F ⟶ G.F) (j : Fin (q + 1)) (hs : IsMc (s.app j)) :
    nEc ((v ≫ eNat e ≫ s).app j) = nEc (v.app j) + 1 :=
  nEc_eArr (v.app j) e (s.app j) hs

/-- **Every forward column factors through `W` columns and constant `E` columns.** -/
theorem exists_fwdFact : ∀ (n : ℕ) {F G : Ch M E q} (α : F.F ⟶ G.F), nEc (α.app 0) = n →
    ∃ r : EW F G, r.FwdFact α ∧ r.AllW := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F G α hn
    by_cases h : IsMc (α.app 0)
    · refine ⟨EW.blk (Path.nil.cons (Column.fwd α)), isFwdFact_single α, trivial, fun j => ?_⟩
      change nEc (α.app j) = 0
      rw [nEc_app_zero]; exact h
    · obtain ⟨a, b, e, v, s, hs, rfl⟩ := fwd_split α h
      have hv : nEc (v.app 0) < n := by
        rw [← hn, nEc_eNat v e s 0 (hs 0)]; omega
      obtain ⟨r, hr, hrW⟩ := ih _ hv v rfl
      exact ⟨EW.ex r e (Path.nil.cons (Column.fwd s)), ⟨v, s, hr, isFwdFact_single s, rfl⟩,
        hrW, trivial, hs⟩

theorem exists_fwdFact' {F G : Ch M E q} (α : F.F ⟶ G.F) :
    ∃ r : EW F G, r.FwdFact α ∧ r.AllW := exists_fwdFact _ α rfl

lemma EW.FwdFact.isMc_of_blk {F G : Ch M E q} {p : Path F G} {α : F.F ⟶ G.F}
    (h : (EW.blk p).FwdFact α) (hp : AllWP p) : IsMc (α.app 0) :=
  IsFwdFact.isM h hp 0

lemma EW.FwdFact.not_isMc_of_ex {F G : Ch M E q} {a b : V} {r : EW F (cc q a)} {e : E a b}
    {p : Path (cc q b) G} {α : F.F ⟶ G.F} (h : (EW.ex r e p).FwdFact α) (hp : AllWP p) :
    ¬ IsMc (α.app 0) := by
  obtain ⟨β, γ, -, hγ, rfl⟩ := h
  unfold IsMc
  rw [nEc_eNat β e γ 0 (hγ.isM hp 0)]; omega

/-- **Any two factorizations of a forward column have the same block normal form.** -/
theorem bnorm_eq_of_fwdFact {F : Ch M E q} : ∀ {G : Ch M E q} (r r' : EW F G) (α : F.F ⟶ G.F),
    r.FwdFact α → r'.FwdFact α → r.AllW → r'.AllW → r.bnorm = r'.bnorm := by
  intro G r
  induction r with
  | blk p =>
    intro r' α h h' hW hW'
    cases r' with
    | blk p' =>
      change EW.blk (norm p) = EW.blk (norm p')
      rw [IsFwdFact.norm_eq h, IsFwdFact.norm_eq h']
    | ex r' e p' => exact absurd (h.isMc_of_blk hW) (h'.not_isMc_of_ex hW'.2)
  | ex r e p ih =>
    intro r' α h h' hW hW'
    cases r' with
    | blk p' => exact absurd (h'.isMc_of_blk hW') (h.not_isMc_of_ex hW.2)
    | ex r' e' p' =>
      obtain ⟨β, γ, hβ, hγ, hα⟩ := h
      obtain ⟨β', γ', hβ', hγ', hα'⟩ := h'
      have key : ∀ j, _ := fun j => last_unique_c (β.app j) e (γ.app j) (β'.app j) e' (γ'.app j)
        (hγ.isM hW.2 j) (hγ'.isM hW'.2 j) (congrArg (fun t => NatTrans.app t j) (hα.symm.trans hα'))
      obtain ⟨rfl, rfl, -, he, -⟩ := key 0
      obtain rfl := eq_of_heq he
      have hββ : β = β' := by ext j; exact eq_of_heq (key j).2.2.1
      have hγγ : γ = γ' := by ext j; exact eq_of_heq (key j).2.2.2.2
      subst hββ hγγ
      change EW.ex (EW.bnorm r) e (norm p) = EW.ex (EW.bnorm r') e (norm p')
      rw [ih r' β hβ hβ' hW.1 hW'.1, IsFwdFact.norm_eq hγ, IsFwdFact.norm_eq hγ']
      rfl

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
