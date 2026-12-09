module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.ColumnRefinement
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
# The cut invariant of hammock words

For a word `p` of `(C, W)`,
`refine p` replaces every forward column by a chosen factorization through `W` columns and
constant `E` columns (`exists_fwdFact'`) and keeps the backward columns; `inv p = bnorm (refine p)`
normalizes the blocks.

* `inv_comp`: `inv` is multiplicative; `inv_eq_of_step`, `inv_norm`: **it is invariant under
  the reductions**, hence under normalization (inserting identity columns or composing adjacent
  equal-sign columns cannot change the ordered `E` letters, and cutting their free-word composites
  gives exactly the same `M` blocks after normalization);
* `inv_toPath`: the invariant of a cut word with `W` blocks is its block normal form;
* `norm_toPath_inv`: re-inserting the `E` columns and normalizing recovers the normal form.
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

namespace EW

/-- Equality of block normal forms. -/
def Rel {F G : Ch M E q} (r r' : EW F G) : Prop := r.bnorm = r'.bnorm

lemma Rel.append_left {F G H : Ch M E q} {r r' : EW F G} (h : Rel r r') (s : EW G H) :
    Rel (r.append s) (r'.append s) := by
  unfold Rel at *
  rw [← bnorm_append_bnorm_left r, h, bnorm_append_bnorm_left]

lemma Rel.append_right {F G H : Ch M E q} (r : EW F G) {s s' : EW G H} (h : Rel s s') :
    Rel (r.append s) (r.append s') := by
  unfold Rel at *
  rw [← bnorm_append_bnorm_right r s, h, bnorm_append_bnorm_right]

lemma Rel.trans {F G : Ch M E q} {r r' r'' : EW F G} (h : Rel r r') (h' : Rel r' r'') :
    Rel r r'' := Eq.trans h h'

end EW

/-! ### Composites of forward factorizations -/

lemma IsFwdFact.comp {F G : Ch M E q} {p : Path F G} {β : F.F ⟶ G.F} (hp : IsFwdFact p β) :
    ∀ {H : Ch M E q} {r : Path G H} {γ : G.F ⟶ H.F}, IsFwdFact r γ → IsFwdFact (p.comp r) (β ≫ γ)
  | _, _, _, IsFwdFact.nil => hp.congr (Category.comp_id β).symm
  | _, _, _, IsFwdFact.cons h γ => by
    rw [Path.comp_cons]
    exact (IsFwdFact.cons (hp.comp h) γ).congr (Category.assoc _ _ _)

lemma EW.FwdFact.appendBlk {F G H : Ch M E q} {r : EW F G} {α : F.F ⟶ G.F} (hr : r.FwdFact α)
    {p : Path G H} {γ : G.F ⟶ H.F} (hp : IsFwdFact p γ) : (r.appendBlk p).FwdFact (α ≫ γ) := by
  cases r with
  | blk p' => exact IsFwdFact.comp hr hp
  | ex r e p' =>
    obtain ⟨β, γ', hβ, hγ', rfl⟩ := hr
    exact ⟨β, γ' ≫ γ, hβ, IsFwdFact.comp hγ' hp, by simp only [Category.assoc]⟩

lemma EW.FwdFact.append {F G : Ch M E q} {r : EW F G} {α : F.F ⟶ G.F} (hr : r.FwdFact α) :
    ∀ {H : Ch M E q} {r' : EW G H} {α' : G.F ⟶ H.F}, r'.FwdFact α' → (r.append r').FwdFact (α ≫ α')
  | _, EW.blk _, _, h => hr.appendBlk h
  | _, EW.ex _ _ _, _, h => by
    obtain ⟨β, γ, hβ, hγ, rfl⟩ := h
    exact ⟨α ≫ β, γ, hr.append hβ, hγ, by simp only [Category.assoc]⟩

/-! ### The refinement -/

/-- A chosen factorization of a forward column. -/
noncomputable def fact {F G : Ch M E q} (α : F.F ⟶ G.F) : EW F G :=
  (exists_fwdFact' α).choose

lemma fact_spec {F G : Ch M E q} (α : F.F ⟶ G.F) : (fact α).FwdFact α ∧ (fact α).AllW :=
  (exists_fwdFact' α).choose_spec

/-- The refinement of a column. -/
noncomputable def refCol {F G : Ch M E q} : Column F G → EW F G
  | .fwd α => fact α
  | .bwd β hβ => EW.blk (Path.nil.cons (Column.bwd β hβ))

/-- **The refinement of a word.** -/
noncomputable def refine {F : Ch M E q} : {G : Ch M E q} → Path F G → EW F G
  | _, Path.nil => EW.blk Path.nil
  | _, Path.cons p c => (refine p).append (refCol c)

/-- **The cut invariant.** -/
noncomputable def inv {F G : Ch M E q} (p : Path F G) : EW F G := (refine p).bnorm

lemma refine_comp {F G : Ch M E q} (p : Path F G) : ∀ {H : Ch M E q} (r : Path G H),
    refine (p.comp r) = (refine p).append (refine r)
  | _, Path.nil => (EW.append_blk_nil _).symm
  | _, Path.cons r c => by
    rw [Path.comp_cons]
    change (refine (p.comp r)).append (refCol c) = (refine p).append ((refine r).append (refCol c))
    rw [refine_comp p r, EW.append_assoc]

lemma allW_refCol {F G : Ch M E q} : ∀ (c : Column F G), (refCol c).AllW
  | .fwd α => (fact_spec α).2
  | .bwd _ _ => ⟨trivial, trivial⟩

lemma allW_refine {F : Ch M E q} : ∀ {G : Ch M E q} (p : Path F G), (refine p).AllW
  | _, Path.nil => trivial
  | _, Path.cons p c => EW.allW_append _ (allW_refine p) _ (allW_refCol c)

lemma allW_inv {F G : Ch M E q} (p : Path F G) : (inv p).AllW :=
  EW.allW_bnorm _ (allW_refine p)

lemma rel_fact {F G : Ch M E q} (α : F.F ⟶ G.F) (r : EW F G) (h : r.FwdFact α) (hr : r.AllW) :
    EW.Rel (fact α) r :=
  bnorm_eq_of_fwdFact _ _ α (fact_spec α).1 h (fact_spec α).2 hr

/-! ### Invariance under reductions -/

/-- **The cut invariant is invariant under every reduction.** -/
theorem inv_eq_of_step {F G : Ch M E q} {p p' : Path F G} (h : Step p p') : inv p = inv p' := by
  cases h with
  | compFwd p α α' r =>
    unfold inv
    rw [refine_comp, refine_comp]
    change EW.Rel ((((refine p).append (refCol (Column.fwd α))).append
      (refCol (Column.fwd α'))).append (refine r))
      (((refine p).append (refCol (Column.compFwd α α'))).append (refine r))
    rw [EW.append_assoc (refine p) (refCol (Column.fwd α)) (refCol (Column.fwd α'))]
    refine (EW.Rel.append_right _ ?_).append_left _
    change EW.Rel ((fact α).append (fact α')) (fact (α ≫ α'))
    exact (rel_fact _ _ ((fact_spec α).1.append (fact_spec α').1)
      (EW.allW_append _ (fact_spec α).2 _ (fact_spec α').2)).symm
  | compBwd p β hβ β' hβ' r =>
    unfold inv
    rw [refine_comp, refine_comp]
    change EW.Rel ((((refine p).append (refCol (Column.bwd β hβ))).append
      (refCol (Column.bwd β' hβ'))).append (refine r))
      (((refine p).append (refCol (Column.compBwd β hβ β' hβ'))).append (refine r))
    rw [EW.append_assoc (refine p) (refCol (Column.bwd β hβ)) (refCol (Column.bwd β' hβ'))]
    refine (EW.Rel.append_right _ ?_).append_left _
    change EW.blk (norm ((Path.nil.cons (Column.bwd β hβ)).comp
      (Path.nil.cons (Column.bwd β' hβ')))) = EW.blk (norm (Path.nil.cons (Column.compBwd β hβ β' hβ')))
    congr 1
    exact norm_eq_of_step (Step.compBwd Path.nil β hβ β' hβ' Path.nil)
  | del p e he r =>
    unfold inv
    rw [refine_comp, refine_comp]
    change EW.Rel (((refine p).append (refCol e)).append (refine r)) ((refine p).append (refine r))
    conv_rhs => rw [← EW.append_blk_nil (refine p)]
    refine (EW.Rel.append_right _ ?_).append_left _
    rename_i X
    cases he with
    | fwd =>
      exact rel_fact (𝟙 X.F) (EW.blk Path.nil) IsFwdFact.nil trivial
    | bwd h =>
      change EW.blk (norm (Path.nil.cons (Column.bwd (𝟙 X.F) h))) = EW.blk (norm Path.nil)
      congr 1
      exact norm_eq_of_step (Step.del Path.nil (Column.bwd (𝟙 X.F) h) (Column.IsId.bwd X h) Path.nil)

lemma inv_eq_of_rtg {F G : Ch M E q} {p p' : Path F G} (h : Relation.ReflTransGen Step p p') :
    inv p = inv p' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (inv_eq_of_step hs)

/-- **The cut invariant is invariant under normalization.** -/
theorem inv_norm {F G : Ch M E q} (p : Path F G) : inv (norm p) = inv p :=
  (inv_eq_of_rtg (reflTransGen_norm p)).symm

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {V : Type u} {M E : V → V → Type w} {q : ℕ}

/-! ### Cut words and normal forms -/

lemma norm_comp_norm {F G H : Ch M E q} (p : Path F G) (r : Path G H) :
    norm ((norm p).comp (norm r)) = norm (p.comp r) := by
  rw [norm_comp_norm_left, norm_comp_norm_right]

lemma rel_refCol_W {F G : Ch M E q} (c : Column F G) (hc : IsWCol c) :
    EW.Rel (refCol c) (EW.blk (Path.nil.cons c)) := by
  cases c with
  | fwd α => exact rel_fact α _ (isFwdFact_single α) ⟨trivial, hc⟩
  | bwd β hβ => rfl

lemma rel_refine_blk {F : Ch M E q} : ∀ {G : Ch M E q} (p : Path F G), AllWP p →
    EW.Rel (refine p) (EW.blk p)
  | _, Path.nil, _ => rfl
  | _, Path.cons p c, h => by
    change EW.Rel ((refine p).append (refCol c)) (EW.blk (p.cons c))
    refine ((rel_refine_blk p h.1).append_left _).trans ?_
    refine (EW.Rel.append_right _ (rel_refCol_W c h.2)).trans ?_
    rfl

lemma rel_refCol_eCol {a b : V} (e : E a b) :
    EW.Rel (refCol (eCol (M := M) (q := q) e)) (EW.ex (EW.blk Path.nil) e Path.nil) :=
  rel_fact (eNat e) _ ⟨𝟙 _, 𝟙 _, IsFwdFact.nil, IsFwdFact.nil, by simp⟩ ⟨trivial, trivial⟩

/-- **The invariant of a cut word with `W` blocks is its block normal form.** -/
theorem inv_toPath {F : Ch M E q} : ∀ {G : Ch M E q} (r : EW F G), r.AllW →
    inv r.toPath = r.bnorm
  | _, EW.blk p, h => rel_refine_blk p h
  | _, EW.ex r e p, h => by
    change EW.Rel (refine (((r.toPath).cons (eCol e)).comp p)) (EW.ex r e p)
    rw [refine_comp]
    change EW.Rel (((refine r.toPath).append (refCol (eCol e))).append (refine p)) (EW.ex r e p)
    refine (((show EW.Rel (refine r.toPath) r from inv_toPath r h.1).append_left _).append_left
      _).trans ?_
    refine ((EW.Rel.append_right _ (rel_refCol_eCol e)).append_left _).trans ?_
    refine (EW.Rel.append_right _ (rel_refine_blk p h.2)).trans ?_
    change EW.Rel ((EW.ex (r.append (EW.blk Path.nil)) e Path.nil).appendBlk p) (EW.ex r e p)
    rw [EW.append_blk_nil]
    change EW.Rel (EW.ex r e (Path.nil.comp p)) (EW.ex r e p)
    rw [Path.nil_comp]; rfl

lemma norm_two_fwd {F G H : Ch M E q} (a : F.F ⟶ G.F) (b : G.F ⟶ H.F) :
    norm ((Path.nil.cons (Column.fwd a)).cons (Column.fwd b)) =
      norm (Path.nil.cons (Column.fwd (a ≫ b))) :=
  norm_eq_of_step (Step.compFwd Path.nil a b Path.nil)

/-- The normal form of a forward factorization is that of its composite column. -/
theorem EW.FwdFact.norm_toPath {F : Ch M E q} : ∀ {G : Ch M E q} {r : EW F G} {α : F.F ⟶ G.F},
    r.FwdFact α → norm r.toPath = norm (Path.nil.cons (Column.fwd α))
  | _, EW.blk _, _, h => IsFwdFact.norm_eq h
  | _, @EW.ex _ _ _ _ _ a b G r e p, _, h => by
    obtain ⟨β, γ, hβ, hγ, rfl⟩ := h
    change norm (((r.toPath).cons (eCol e)).comp p) = _
    rw [← norm_comp_norm, IsFwdFact.norm_eq hγ]
    have h1 : norm ((r.toPath).cons (eCol e)) =
        norm (Path.nil.cons (Column.fwd (β ≫ eNat e))) := by
      have := norm_comp_norm (r.toPath) (show cc q a ⟶ cc q b from eCol e).toPath
      simp only [Path.comp_toPath_eq_cons] at this
      rw [← this, hβ.norm_toPath]
      have h2 := norm_comp_norm (Path.nil.cons (Column.fwd β) : Path F (cc q a))
        (show cc q a ⟶ cc q b from eCol e).toPath
      simp only [Path.comp_toPath_eq_cons] at h2
      rw [h2]
      exact norm_two_fwd β (eNat e)
    rw [h1, norm_comp_norm]
    change norm ((Path.nil.cons (Column.fwd (β ≫ eNat e))).cons (Column.fwd γ)) = _
    rw [norm_two_fwd, Category.assoc]

lemma norm_toPath_refCol {F G : Ch M E q} (c : Column F G) :
    norm (refCol c).toPath = norm (Path.nil.cons c) := by
  cases c with
  | fwd α => exact (fact_spec α).1.norm_toPath
  | bwd β hβ => rfl

lemma norm_toPath_refine {F : Ch M E q} : ∀ {G : Ch M E q} (p : Path F G),
    norm (refine p).toPath = norm p
  | _, Path.nil => rfl
  | _, Path.cons p c => by
    change norm ((refine p).append (refCol c)).toPath = _
    rw [EW.toPath_append, ← norm_comp_norm, norm_toPath_refine p, norm_toPath_refCol,
      norm_comp_norm]
    rfl

/-- **Re-inserting the `E` columns of the invariant recovers the normal form.** -/
theorem norm_toPath_inv {F G : Ch M E q} (p : Path F G) : norm (inv p).toPath = norm p :=
  (EW.norm_toPath_bnorm _).trans (norm_toPath_refine p)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
