module

public import StableAdams.Combinatorics.Quiver.ReducedWalkCover
public import Mathlib.CategoryTheory.PathCategory.Basic
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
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

@[expose] public section

/-!
# Lifting hammocks along prefunctors with unique path lifting

Let `π : U ⥤q V` be a
prefunctor of quivers along which every positive path lifts uniquely with a prescribed starting
lift (`π.pathStar` bijective) and uniquely with a prescribed ending lift (`pathCostar π`
bijective), e.g. the projection of the reduced-walk cover. Mark all arrows of both path categories
and let `projF π : Paths U ⥤ Paths V` be the induced functor.

* `star_bijective`: the action of `projF π` on the column quivers of width-`q` hammocks
  (`HammockColumnNormalization.Hammock.mapQ`) has bijective stars: a column out of the image of a lifted chain lifts
  uniquely, the lifted target chain included. Forward columns are lifted with the source-unique
  form and backward columns with the target-unique form; vertical arrows of a lifted forward
  target are lifted from its new vertices, those of a lifted backward target are lifted into
  them, and every commuting square lifts by uniqueness.
* `isId_of_isId_colMap`: identity columns are reflected; hence `wordMap` preserves reduced words
  (`isReduced_wordMap`) and `RWord.map` needs no renormalization (`RWord.map_val_eq`);
* `eq_const_of_chainMap_eq_const`: a lift of a constant chain is constant.
-/

open CategoryTheory Quiver

universe v₁ u₁ v₂ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.CoverLift

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathCover

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V] (π : U ⥤q V)

/-! ### Generic path lemmas -/

lemma heq_comp {a b c a' b' c' : V} (ha : a = a') (hb : b = b') (hc : c = c') {p : Path a b}
    {p' : Path a' b'} {r : Path b c} {r' : Path b' c'} (hp : HEq p p') (hr : HEq r r') :
    HEq (p.comp r) (p'.comp r') := by
  subst ha hb hc; rw [eq_of_heq hp, eq_of_heq hr]

lemma heq_nil {a a' : V} (h : a = a') : HEq (Path.nil : Path a a) (Path.nil : Path a' a') := by
  subst h; rfl

/-! ### Unique lifting -/

section Lift

variable {π} (hS : ∀ P, Function.Bijective (π.pathStar P))
  (hC : ∀ Q, Function.Bijective (pathCostar π Q))

include hS in
lemma star_lift (P : U) {y : V} (p : Path (π.obj P) y) :
    ∃ (Q : U) (pt : Path P Q), π.obj Q = y ∧ HEq (π.mapPath pt) p := by
  obtain ⟨⟨Q, pt⟩, h⟩ := (hS P).2 ⟨y, p⟩
  rw [Prefunctor.pathStar, Sigma.mk.inj_iff] at h
  exact ⟨Q, pt, h.1, h.2⟩

include hS in
lemma star_uniq {P P' Q Q' : U} (hP : P = P') (pt : Path P Q) (pt' : Path P' Q')
    (hQ : π.obj Q = π.obj Q') (h : HEq (π.mapPath pt) (π.mapPath pt')) : Q = Q' ∧ HEq pt pt' := by
  subst hP
  have := (hS P).1 (a₁ := ⟨Q, pt⟩) (a₂ := ⟨Q', pt'⟩) (Sigma.ext hQ h)
  rw [Sigma.mk.inj_iff] at this
  exact this

include hC in
lemma costar_lift (Q : U) {a : V} (p : Path a (π.obj Q)) :
    ∃ (P : U) (pt : Path P Q), π.obj P = a ∧ HEq (π.mapPath pt) p := by
  obtain ⟨⟨P, pt⟩, h⟩ := (hC Q).2 ⟨a, p⟩
  rw [pathCostar, Sigma.mk.inj_iff] at h
  exact ⟨P, pt, h.1, h.2⟩

include hC in
lemma costar_uniq {P P' Q Q' : U} (hQ : Q = Q') (pt : Path P Q) (pt' : Path P' Q')
    (hP : π.obj P = π.obj P') (h : HEq (π.mapPath pt) (π.mapPath pt')) : P = P' ∧ HEq pt pt' := by
  subst hQ
  have := (hC Q).1 (a₁ := ⟨P, pt⟩) (a₂ := ⟨P', pt'⟩) (Sigma.ext hP h)
  rw [Sigma.mk.inj_iff] at this
  exact this

include hS in
lemma mapPath_inj {P Q : U} (p p' : Path P Q) (h : HEq (π.mapPath p) (π.mapPath p')) : p = p' :=
  eq_of_heq (star_uniq hS rfl p p' rfl h).2

end Lift

/-! ### The induced functor of path categories -/

/-- The functor `Paths U ⥤ Paths V` induced by `π`. -/
def projF : Paths U ⥤ Paths V where
  obj P := π.obj P
  map p := π.mapPath p
  map_id _ := rfl
  map_comp p r := Prefunctor.mapPath_comp π p r

lemma hF : (⊤ : MorphismProperty (Paths U)) ≤ (⊤ : MorphismProperty (Paths V)).inverseImage
    (projF π) := fun _ _ _ _ => trivial

/-! ### Lifting chains and columns -/

variable {q : ℕ}

lemma vchain_ext_heq {W : Type*} [Category W] {M : MorphismProperty W} {c c' : VChain M q}
    (h₁ : ∀ i, c.F.obj i = c'.F.obj i)
    (h₂ : ∀ (i j : Fin (q + 1)) (f : i ⟶ j), HEq (c.F.map f) (c'.F.map f)) : c = c' :=
  VChain.ext (CategoryTheory.Functor.hext h₁ h₂)

lemma map_heq_of_eq {W : Type*} [Category W] {M : MorphismProperty W} {c c' : VChain M q}
    (h : c = c') {i j : Fin (q + 1)} (f : i ⟶ j) : HEq (c.F.map f) (c'.F.map f) := by
  subst h; rfl

lemma col_fwd_heq {W : Type*} [Category W] {M : MorphismProperty W} {c d₁ d₂ : VChain M q}
    (h : d₁ = d₂) (α₁ : c.F ⟶ d₁.F) (α₂ : c.F ⟶ d₂.F) (hα : ∀ i, HEq (α₁.app i) (α₂.app i)) :
    HEq (Column.fwd α₁ : Column c d₁) (Column.fwd α₂ : Column c d₂) := by
  subst h
  have : α₁ = α₂ := NatTrans.ext (funext fun i => eq_of_heq (hα i))
  subst this; rfl

lemma col_bwd_heq {W : Type*} [Category W] {M : MorphismProperty W} {c d₁ d₂ : VChain M q}
    (h : d₁ = d₂) (β₁ : d₁.F ⟶ c.F) (β₂ : d₂.F ⟶ c.F) (hβ₁ : ∀ i, M (β₁.app i))
    (hβ₂ : ∀ i, M (β₂.app i)) (hβ : ∀ i, HEq (β₁.app i) (β₂.app i)) :
    HEq (Column.bwd β₁ hβ₁ : Column c d₁) (Column.bwd β₂ hβ₂ : Column c d₂) := by
  subst h
  have : β₁ = β₂ := NatTrans.ext (funext fun i => eq_of_heq (hβ i))
  subst this; rfl

section Chains

variable {π} (hS : ∀ P, Function.Bijective (π.pathStar P))
  (hC : ∀ Q, Function.Bijective (pathCostar π Q))

/-- A chain with prescribed vertices and vertical paths, the functor laws coming from unique
lifting. -/
def mkChain (o : Fin (q + 1) → U) (r : ∀ {i j : Fin (q + 1)}, (i ⟶ j) → Path (o i) (o j))
    (hid : ∀ i, r (𝟙 i) = Path.nil)
    (hcomp : ∀ {i j k : Fin (q + 1)} (f : i ⟶ j) (g : j ⟶ k), r (f ≫ g) = (r f).comp (r g)) :
    VChain (⊤ : MorphismProperty (Paths U)) q where
  F :=
    { obj := o
      map := r
      map_id := hid
      map_comp := hcomp }
  mem _ := trivial

include hS in
lemma exists_mkChain' (d : VChain (⊤ : MorphismProperty (Paths V)) q) (o : Fin (q + 1) → U)
    (ho : ∀ i, π.obj (o i) = d.F.obj i)
    (hpaths : ∀ {i j : Fin (q + 1)} (f : i ⟶ j), ∃ r : Path (o i) (o j),
      HEq (π.mapPath r) (d.F.map f)) :
    ∃ (r : ∀ {i j : Fin (q + 1)}, (i ⟶ j) → Path (o i) (o j)) (hid : ∀ i, r (𝟙 i) = Path.nil)
      (hcomp : ∀ {i j k : Fin (q + 1)} (f : i ⟶ j) (g : j ⟶ k), r (f ≫ g) = (r f).comp (r g)),
      chainMap (projF π) (hF π) (mkChain o r hid hcomp) = d := by
  choose r hr using @hpaths
  have hid : ∀ i, r (𝟙 i) = Path.nil := fun i => mapPath_inj hS _ _
    ((hr (𝟙 i)).trans ((map_heq_of_eq rfl (𝟙 i)).trans (by
      rw [d.F.map_id]; exact heq_nil (ho i).symm)))
  have hcomp : ∀ {i j k : Fin (q + 1)} (f : i ⟶ j) (g : j ⟶ k),
      r (f ≫ g) = (r f).comp (r g) := fun f g => mapPath_inj hS _ _ (by
    refine (hr (f ≫ g)).trans ?_
    rw [d.F.map_comp, Prefunctor.mapPath_comp]
    exact (heq_comp (ho _) (ho _) (ho _) (hr f) (hr g)).symm)
  exact ⟨r, hid, hcomp, vchain_ext_heq (fun i => ho i) fun i j f => hr f⟩

include hS hC in
/-- **Columns lift uniquely: surjectivity of stars.** -/
theorem star_surjective (ct : VChain (⊤ : MorphismProperty (Paths U)) q) :
    Function.Surjective ((mapQ (projF π) (hF π)).star ct) := by
  rintro ⟨d, e⟩
  cases e with
  | fwd α =>
    have hl : ∀ i, ∃ (Q : U) (pt : @Path U _ (ct.F.obj i) Q), π.obj Q = d.F.obj i ∧
        HEq (π.mapPath pt) (α.app i) := fun i => star_lift hS (ct.F.obj i) (α.app i)
    choose o pα ho hpα using hl
    have hpaths : ∀ {i j : Fin (q + 1)} (f : i ⟶ j), ∃ r : Path (o i) (o j),
        HEq (π.mapPath r) (d.F.map f) := by
      intro i j f
      obtain ⟨R, r, hR, hr⟩ := star_lift hS (o i) (Quiver.Path.cast (U := V) (ho i).symm rfl (d.F.map f))
      have key := star_uniq hS rfl ((pα i).comp r) (Quiver.Path.comp (V := U) (ct.F.map f) (pα j))
        (hR.trans (ho j).symm) (by
          erw [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
          refine (heq_comp rfl (ho i) hR (hpα i) (hr.trans (Quiver.Path.cast_heq _ _ _))).trans ?_
          refine HEq.trans ?_ (heq_comp rfl rfl (ho j) HEq.rfl (hpα j)).symm
          exact heq_of_eq (α.naturality f).symm)
      obtain ⟨hRo, -⟩ := key
      subst hRo
      exact ⟨r, hr.trans (Quiver.Path.cast_heq _ _ _)⟩
    obtain ⟨r, hid, hcomp, hd⟩ := exists_mkChain' hS d o ho hpaths
    let αt : ct.F ⟶ (mkChain o r hid hcomp).F :=
      { app := pα
        naturality := fun i j f => mapPath_inj hS _ _ (by
          change HEq (π.mapPath (Quiver.Path.comp (V := U) (ct.F.map f) (pα j)))
            (π.mapPath ((pα i).comp (r f)))
          erw [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
          refine (heq_comp rfl rfl (ho j) HEq.rfl (hpα j)).trans ?_
          refine HEq.trans ?_ (heq_comp rfl (ho i) (ho j) (hpα i)
            ((map_heq_of_eq hd f))).symm
          exact heq_of_eq (α.naturality f)) }
    refine ⟨⟨mkChain o r hid hcomp, Column.fwd αt⟩, Sigma.ext hd ?_⟩
    exact col_fwd_heq hd _ α fun i => hpα i
  | bwd β hβ =>
    have hl : ∀ i, ∃ (P : U) (pt : @Path U _ P (ct.F.obj i)), π.obj P = d.F.obj i ∧
        HEq (π.mapPath pt) (β.app i) := fun i => costar_lift hC (ct.F.obj i) (β.app i)
    choose o pβ ho hpβ using hl
    have hpaths : ∀ {i j : Fin (q + 1)} (f : i ⟶ j), ∃ r : Path (o i) (o j),
        HEq (π.mapPath r) (d.F.map f) := by
      intro i j f
      obtain ⟨R, r, hR, hr⟩ := costar_lift hC (o j) (Quiver.Path.cast (U := V) rfl (ho j).symm (d.F.map f))
      have key := costar_uniq hC rfl (r.comp (pβ j)) (Quiver.Path.comp (V := U) (pβ i) (ct.F.map f))
        (hR.trans (ho i).symm) (by
          erw [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
          refine (heq_comp hR (ho j) rfl (hr.trans (Quiver.Path.cast_heq _ _ _)) (hpβ j)).trans ?_
          refine HEq.trans ?_ (heq_comp (ho i) rfl rfl (hpβ i) HEq.rfl).symm
          exact heq_of_eq (β.naturality f))
      obtain ⟨hRo, -⟩ := key
      subst hRo
      exact ⟨r, hr.trans (Quiver.Path.cast_heq _ _ _)⟩
    obtain ⟨r, hid, hcomp, hd⟩ := exists_mkChain' hS d o ho hpaths
    let βt : (mkChain o r hid hcomp).F ⟶ ct.F :=
      { app := pβ
        naturality := fun i j f => mapPath_inj hS _ _ (by
          change HEq (π.mapPath ((r f).comp (pβ j)))
            (π.mapPath (Quiver.Path.comp (V := U) (pβ i) (ct.F.map f)))
          erw [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
          refine (heq_comp (ho i) (ho j) rfl (map_heq_of_eq hd f) (hpβ j)).trans ?_
          refine HEq.trans ?_ (heq_comp (ho i) rfl rfl (hpβ i) HEq.rfl).symm
          exact heq_of_eq (β.naturality f)) }
    refine ⟨⟨mkChain o r hid hcomp, Column.bwd βt fun _ => trivial⟩, Sigma.ext hd ?_⟩
    exact col_bwd_heq hd _ β _ hβ fun i => hpβ i

/-- The component of a forward column at row `i`, as a path star (junk for backward columns). -/
def gFwd {W : Type*} [Category W] {M : MorphismProperty W} {c : VChain M q} (i : Fin (q + 1)) :
    (Σ d : VChain M q, Column c d) → Σ y : W, (c.F.obj i ⟶ y)
  | ⟨d, Column.fwd α⟩ => ⟨d.F.obj i, α.app i⟩
  | ⟨_, Column.bwd _ _⟩ => ⟨c.F.obj i, 𝟙 _⟩

/-- The component of a backward column at row `i`, as a path costar (junk for forward columns). -/
def gBwd {W : Type*} [Category W] {M : MorphismProperty W} {c : VChain M q} (i : Fin (q + 1)) :
    (Σ d : VChain M q, Column c d) → Σ y : W, (y ⟶ c.F.obj i)
  | ⟨d, Column.bwd β _⟩ => ⟨d.F.obj i, β.app i⟩
  | ⟨_, Column.fwd _⟩ => ⟨c.F.obj i, 𝟙 _⟩

/-- The direction of a column of a star. -/
def gDir {W : Type*} [Category W] {M : MorphismProperty W} {c : VChain M q} :
    (Σ d : VChain M q, Column c d) → Bool
  | ⟨_, e⟩ => e.IsFwd

include hS in
lemma chain_eq_of_obj_eq {dt dt' : VChain (⊤ : MorphismProperty (Paths U)) q}
    (hd : chainMap (projF π) (hF π) dt = chainMap (projF π) (hF π) dt')
    (hobj : ∀ i, dt.F.obj i = dt'.F.obj i) : dt = dt' :=
  vchain_ext_heq hobj fun i j f => (star_uniq hS (hobj i) (dt.F.map f) (dt'.F.map f)
    (congrArg π.obj (hobj j)) (map_heq_of_eq hd f)).2

include hS hC in
/-- **Columns lift uniquely: injectivity of stars.** -/
theorem star_injective (ct : VChain (⊤ : MorphismProperty (Paths U)) q) :
    Function.Injective ((mapQ (projF π) (hF π)).star ct) := by
  rintro ⟨dt, et⟩ ⟨dt', et'⟩ h
  have hd : chainMap (projF π) (hF π) dt = chainMap (projF π) (hF π) dt' := congrArg Sigma.fst h
  have hdir := congrArg gDir h
  cases et with
  | fwd αt =>
    cases et' with
    | bwd βt' _ => exact absurd hdir (by simp [gDir, mapQ, colMap, Column.IsFwd])
    | fwd αt' =>
      have hi : ∀ i, dt.F.obj i = dt'.F.obj i ∧ HEq (αt.app i) (αt'.app i) := fun i => by
        have := congrArg (gFwd i) h
        simp only [gFwd, Prefunctor.star, mapQ, colMap, Sigma.mk.inj_iff] at this
        exact star_uniq hS rfl (αt.app i) (αt'.app i) this.1 this.2
      obtain rfl := chain_eq_of_obj_eq hS hd fun i => (hi i).1
      have : αt = αt' := NatTrans.ext (funext fun i => eq_of_heq (hi i).2)
      subst this; rfl
  | bwd βt hβt =>
    cases et' with
    | fwd αt' => exact absurd hdir (by simp [gDir, mapQ, colMap, Column.IsFwd])
    | bwd βt' hβt' =>
      have hi : ∀ i, dt.F.obj i = dt'.F.obj i ∧ HEq (βt.app i) (βt'.app i) := fun i => by
        have := congrArg (gBwd i) h
        simp only [gBwd, Prefunctor.star, mapQ, colMap, Sigma.mk.inj_iff] at this
        exact costar_uniq hC rfl (βt.app i) (βt'.app i) this.1 this.2
      obtain rfl := chain_eq_of_obj_eq hS hd fun i => (hi i).1
      have : βt = βt' := NatTrans.ext (funext fun i => eq_of_heq (hi i).2)
      subst this; rfl

/-! ### Identity columns and reduced words -/

lemma isId_iff_star {W : Type*} [Category W] {M : MorphismProperty W} [M.ContainsIdentities]
    {c d : VChain M q} (e : Column c d) :
    IsId e ↔ ((⟨d, e⟩ : Σ d, Column c d) = ⟨c, Column.fwd (𝟙 c.F)⟩ ∨
      (⟨d, e⟩ : Σ d, Column c d) = ⟨c, Column.bwd (𝟙 c.F) (fun i => M.id_mem _)⟩) := by
  constructor
  · intro h
    cases h with
    | fwd => exact Or.inl rfl
    | bwd => exact Or.inr rfl
  · rintro (h | h)
    · rw [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]; exact IsId.fwd _
    · rw [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]; exact IsId.bwd _ _

include hS hC in
/-- **Identity columns are reflected.** -/
lemma isId_of_isId_colMap {c d : VChain (⊤ : MorphismProperty (Paths U)) q} (e : Column c d)
    (h : IsId (colMap (projF π) (hF π) e)) : IsId e := by
  rw [isId_iff_star] at h ⊢
  rcases h with h | h
  · refine Or.inl (star_injective hS hC c (h.trans ?_))
    exact Sigma.ext rfl (heq_of_eq (congrArg Column.fwd (Functor.whiskerRight_id' _).symm))
  · refine Or.inr (star_injective hS hC c (h.trans ?_))
    exact Sigma.ext rfl (col_bwd_heq rfl _ _ _ _ fun i => heq_of_eq
      (congrArg (fun β => NatTrans.app β i) (Functor.whiskerRight_id' (G := c.F) (F := projF π)).symm))

lemma isFwd_colMap' {c d : VChain (⊤ : MorphismProperty (Paths U)) q} (e : Column c d) :
    (colMap (projF π) (hF π) e).IsFwd = e.IsFwd := by
  cases e <;> rfl

include hS hC in
lemma hasRedex_of_mapPath : ∀ {a b : VChain (⊤ : MorphismProperty (Paths U)) q} (p : Path a b),
    HasRedex ((mapQ (projF π) (hF π)).mapPath p) → HasRedex p
  | _, _, Path.nil, h => by simp [HasRedex] at h
  | _, _, Path.cons Path.nil e, h => by
    simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil, HasRedex] at h
    simp only [HasRedex]
    exact isId_of_isId_colMap hS hC e h
  | _, _, Path.cons (Path.cons p e₀) e, h => by
    simp only [Prefunctor.mapPath_cons, HasRedex] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (hasRedex_of_mapPath (p.cons e₀)
        (by simpa only [Prefunctor.mapPath_cons] using h))
    · exact Or.inr (Or.inl (isId_of_isId_colMap hS hC e h))
    · refine Or.inr (Or.inr ?_)
      change (colMap (projF π) (hF π) e₀).IsFwd = (colMap (projF π) (hF π) e).IsFwd at h
      rw [isFwd_colMap', isFwd_colMap'] at h
      exact h

lemma hasRedex_mapPath : ∀ {a b : VChain (⊤ : MorphismProperty (Paths U)) q} (p : Path a b),
    HasRedex p → HasRedex ((mapQ (projF π) (hF π)).mapPath p)
  | _, _, Path.nil, h => by simp [HasRedex] at h
  | _, _, Path.cons Path.nil e, h => by
    simp only [HasRedex] at h
    simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil, HasRedex]
    exact isId_map (projF π) (hF π) h
  | _, _, Path.cons (Path.cons p e₀) e, h => by
    simp only [Prefunctor.mapPath_cons, HasRedex] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (by simpa only [Prefunctor.mapPath_cons] using hasRedex_mapPath (p.cons e₀) h)
    · exact Or.inr (Or.inl (isId_map (projF π) (hF π) h))
    · refine Or.inr (Or.inr ?_)
      change (colMap (projF π) (hF π) e₀).IsFwd = (colMap (projF π) (hF π) e).IsFwd
      rw [isFwd_colMap', isFwd_colMap']
      exact h

include hS hC in
lemma isReduced_mapPath_iff {a b : VChain (⊤ : MorphismProperty (Paths U)) q} (p : Path a b) :
    IsReduced ((mapQ (projF π) (hF π)).mapPath p) ↔ IsReduced p := by
  rw [RelativeCategoryHammocks.Hammock.isReduced_iff, RelativeCategoryHammocks.Hammock.isReduced_iff]
  exact ⟨fun h h' => h (hasRedex_mapPath p h'), fun h h' => h (hasRedex_of_mapPath hS hC p h')⟩

/-! ### Lifts of constant chains -/

include hS in
lemma eq_const_of_chainMap_eq_const (dt : VChain (⊤ : MorphismProperty (Paths U)) q) {y : Paths V}
    (h : chainMap (projF π) (hF π) dt = VChain.const q y) :
    dt = VChain.const q (dt.F.obj 0) := by
  have hy : ∀ i, π.obj (dt.F.obj i) = y := fun i => congrArg (fun c => c.F.obj i) h
  have hobj : ∀ i, dt.F.obj i = dt.F.obj 0 := fun i =>
    (star_uniq hS rfl (dt.F.map (homOfLE (Fin.zero_le i))) (@Quiver.Path.nil U _ (dt.F.obj 0))
      ((hy i).trans (hy 0).symm) ((map_heq_of_eq h (homOfLE (Fin.zero_le i))).trans
        (heq_nil (hy 0).symm))).1
  refine vchain_ext_heq hobj fun i j f => ?_
  refine (star_uniq hS (hobj i) (dt.F.map f) (@Quiver.Path.nil U _ (dt.F.obj 0))
    ((hy j).trans (hy 0).symm) ((map_heq_of_eq h f).trans (heq_nil (hy 0).symm))).2

end Chains

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.CoverLift
