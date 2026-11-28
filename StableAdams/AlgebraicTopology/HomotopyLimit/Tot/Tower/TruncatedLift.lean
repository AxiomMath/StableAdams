module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Lifting

@[expose] public section

/-!
# One-degree extension of truncated lifts in a Reedy category

For a Reedy category `R` (`StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy`), maps `i : F ⟶ G`,
`p : E ⟶ B` of `R`-diagrams and `n : ℕ`, suppose given a commutative square of
`R_{≤ n}`-diagrams `u : F|≤n ⟶ E|≤n`, `v : G|≤n ⟶ B|≤n`, together with a lift `α : G|<n ⟶ E|<n`
of its restriction to `R_{<n}`. If every relative latching map `λ_x(i)` with `deg x = n` lifts
against the relative matching map `μ_x(p)`, then `α` extends to a lift `β : G|≤n ⟶ E|≤n` of the
whole square (`exists_truncLift`).

This is the one-degree step of `StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy.hasLiftingProperty_of_rel`, in the
form where the square itself is only given on `R_{≤ n}` (needed for the stages of the Tot tower).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.TruncReedy

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

universe w v' u'

variable {R : Type w} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{w, w} C] [HasLimitsOfSize.{w, w} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {n : ℕ}

/-- The restriction of a transformation of `R_{≤ n}`-diagrams to `R_{< n}`. -/
@[simps]
def lower {F E : R ⥤ C} (u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E) :
    (lt r n).ι ⋙ F ⟶ (lt r n).ι ⋙ E where
  app y := u.app ⟨y.obj, le_of_lt y.property⟩
  naturality y y' f := u.naturality (X := ⟨y.obj, le_of_lt y.property⟩)
    (Y := ⟨y'.obj, le_of_lt y'.property⟩) (ObjectProperty.homMk f.hom)

lemma lower_comp {F E H : R ⥤ C} (u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E)
    (u' : (le r n).ι ⋙ E ⟶ (le r n).ι ⋙ H) : lower (u ≫ u') = lower u ≫ lower u' := rfl

lemma lower_whiskerLeft {F E : R ⥤ C} (f : F ⟶ E) :
    lower (r := r) (n := n) (Functor.whiskerLeft (le r n).ι f) =
      Functor.whiskerLeft (lt r n).ι f := rfl

variable (r) in
lemma latchMapAt_truncComm {F E : R ⥤ C} (u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E) {x : R}
    (hx : r.deg x = n) :
    latchMapAt r F hx.le ≫ u.app ⟨x, hx.le⟩ =
      latchingMap r (lower u) hx.le ≫ latchMapAt r E hx.le := by
  ext a
  simp only [latchι_latchMapAt_assoc, latchι_latchingMap_assoc, lower_app, latchι_latchMapAt]
  exact u.naturality (X := ⟨a.src, _⟩) (Y := ⟨x, hx.le⟩) (ObjectProperty.homMk a.hom)

variable (r) in
lemma matchMapAt_truncComm {F E : R ⥤ C} (u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E) {x : R}
    (hx : r.deg x = n) :
    u.app ⟨x, hx.le⟩ ≫ matchMapAt r E hx.le =
      matchMapAt r F hx.le ≫ matchingMap r (lower u) hx.le := by
  ext b
  simp only [Category.assoc, matchMapAt_matchπ, matchingMap_matchπ, matchMapAt_matchπ_assoc,
    lower_app]
  exact (u.naturality (X := ⟨x, hx.le⟩) (Y := ⟨b.tgt, _⟩) (ObjectProperty.homMk b.hom)).symm

section Step

variable {F G E B : R ⥤ C} {i : F ⟶ G} {p : E ⟶ B}
  {u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E} {v : (le r n).ι ⋙ G ⟶ (le r n).ι ⋙ B}
  (sq : u ≫ Functor.whiskerLeft (le r n).ι p = Functor.whiskerLeft (le r n).ι i ≫ v)
  {α : (lt r n).ι ⋙ G ⟶ (lt r n).ι ⋙ E}
  (h₁ : Functor.whiskerLeft (lt r n).ι i ≫ α = lower u)
  (h₂ : α ≫ Functor.whiskerLeft (lt r n).ι p = lower v)

section Local

variable {x : R} (hx : r.deg x = n)

include h₁ in
/-- The top map `F_x ⊔_{L_x F} L_x G → E_x`. -/
noncomputable def top : pushout (latchMapAt r F hx.le)
    (latchingMap r (Functor.whiskerLeft (lt r n).ι i) hx.le) ⟶ E.obj x :=
  pushout.desc (u.app ⟨x, hx.le⟩) (latchingMap r α hx.le ≫ latchMapAt r E hx.le) (by
    rw [latchMapAt_truncComm r u hx, ← latchingMap_comp_assoc, h₁])

include h₂ in
/-- The bottom map `G_x → B_x ×_{M_x B} M_x E`. -/
noncomputable def bot : G.obj x ⟶ pullback (matchMapAt r B hx.le)
    (matchingMap r (Functor.whiskerLeft (lt r n).ι p) hx.le) :=
  pullback.lift (v.app ⟨x, hx.le⟩) (matchMapAt r G hx.le ≫ matchingMap r α hx.le) (by
    rw [matchMapAt_truncComm r v hx, Category.assoc, ← matchingMap_comp, h₂])

include sq in
lemma commSq : CommSq (top h₁ hx) (relLatchAt r i hx.le) (relMatchAt r p hx.le) (bot h₂ hx) := by
  constructor
  refine pushout.hom_ext ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [top, bot, pushout.inl_desc_assoc, inl_relLatchAt_assoc, Category.assoc,
        relMatchAt_fst, pullback.lift_fst]
      exact NatTrans.congr_app sq ⟨x, hx.le⟩
    · simp only [top, bot, pushout.inl_desc_assoc, inl_relLatchAt_assoc, Category.assoc,
        relMatchAt_snd, pullback.lift_snd]
      rw [reassoc_of% (matchMapAt_comm r i hx.le), ← matchingMap_comp, h₁,
        matchMapAt_truncComm r u hx]
  · refine pullback.hom_ext ?_ ?_
    · simp only [top, bot, pushout.inr_desc_assoc, inr_relLatchAt_assoc, Category.assoc,
        relMatchAt_fst, pullback.lift_fst]
      rw [latchMapAt_comm r p, ← latchingMap_comp_assoc, h₂, latchMapAt_truncComm r v hx]
    · simp only [top, bot, pushout.inr_desc_assoc, inr_relLatchAt_assoc, Category.assoc,
        relMatchAt_snd, pullback.lift_snd]
      rw [reassoc_of% (latchMapAt_matchMapAt r G hx.le), latchMapAt_matchMapAt r E hx.le]
      exact (kappa_natural r hx.le α).symm

variable (hl : HasLiftingProperty (relLatchAt r i hx.le) (relMatchAt r p hx.le))

/-- The chosen lift at a degree-`n` object. -/
noncomputable def localLift : G.obj x ⟶ E.obj x := (commSq sq h₁ h₂ hx).lift

lemma localLift_i : i.app x ≫ localLift sq h₁ h₂ hx hl = u.app ⟨x, hx.le⟩ := by
  have h := congrArg (pushout.inl _ _ ≫ ·) (commSq sq h₁ h₂ hx).fac_left
  simp only [inl_relLatchAt_assoc, top, pushout.inl_desc] at h
  exact h

lemma localLift_p : localLift sq h₁ h₂ hx hl ≫ p.app x = v.app ⟨x, hx.le⟩ := by
  have h := congrArg (· ≫ pullback.fst _ _) (commSq sq h₁ h₂ hx).fac_right
  simp only [Category.assoc, relMatchAt_fst, bot, pullback.lift_fst] at h
  exact h

lemma localLift_latch :
    latchMapAt r G hx.le ≫ localLift sq h₁ h₂ hx hl =
      latchingMap r α hx.le ≫ latchMapAt r E hx.le := by
  have h := congrArg (pushout.inr _ _ ≫ ·) (commSq sq h₁ h₂ hx).fac_left
  simp only [inr_relLatchAt_assoc, top, pushout.inr_desc] at h
  exact h

lemma localLift_match :
    localLift sq h₁ h₂ hx hl ≫ matchMapAt r E hx.le =
      matchMapAt r G hx.le ≫ matchingMap r α hx.le := by
  have h := congrArg (· ≫ pullback.snd _ _) (commSq sq h₁ h₂ hx).fac_right
  simp only [Category.assoc, relMatchAt_snd, bot, pullback.lift_snd] at h
  exact h

end Local

variable (h : ∀ x, r.deg x = n → HasLiftingProperty (relLatch r i x) (relMatch r p x))

/-- The degree-`n` components. -/
noncomputable def comps (x : {x : R // r.deg x = n}) :
    ((le r n).ι ⋙ G).obj ⟨x.1, x.2.le⟩ ⟶ ((le r n).ι ⋙ E).obj ⟨x.1, x.2.le⟩ :=
  localLift sq h₁ h₂ x.2 (hasLiftingProperty_relAt r i p x.2 (h x.1 x.2))

lemma comps_compatible :
    Compatible (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) α (comps sq h₁ h₂ h) := fun x =>
  ⟨by rw [extℓ_restr, extℓ_restr]; exact localLift_latch sq h₁ h₂ x.2 _,
    by rw [extm_restr, extm_restr]; exact localLift_match sq h₁ h₂ x.2 _⟩

/-- The extended lift on `R_{≤ n}`. -/
noncomputable def truncLift : (le r n).ι ⋙ G ⟶ (le r n).ι ⋙ E :=
  TransGlue.trans (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) α (comps sq h₁ h₂ h)
    (comps_compatible sq h₁ h₂ h)

lemma truncLift_lt (y : (le r n).FullSubcategory) (hy : r.deg y.obj < n) :
    (truncLift sq h₁ h₂ h).app y = α.app ⟨y.obj, hy⟩ :=
  TransGlue.app_lt _ _ y hy

lemma truncLift_eq (y : (le r n).FullSubcategory) (hy : r.deg y.obj = n) :
    (truncLift sq h₁ h₂ h).app y =
      localLift sq h₁ h₂ hy (hasLiftingProperty_relAt r i p hy (h y.obj hy)) :=
  TransGlue.app_eq _ _ y hy

lemma lower_truncLift : lower (truncLift sq h₁ h₂ h) = α :=
  NatTrans.ext (funext fun y => truncLift_lt sq h₁ h₂ h ⟨y.obj, le_of_lt y.property⟩ y.property)

lemma whiskerLeft_comp_truncLift :
    Functor.whiskerLeft (le r n).ι i ≫ truncLift sq h₁ h₂ h = u := by
  refine NatTrans.ext (funext fun y => ?_)
  change i.app y.obj ≫ (truncLift sq h₁ h₂ h).app y = u.app y
  by_cases hy : r.deg y.obj < n
  · rw [truncLift_lt sq h₁ h₂ h y hy]
    exact NatTrans.congr_app h₁ ⟨y.obj, hy⟩
  · have hy' : r.deg y.obj = n := by have := y.property; omega
    rw [truncLift_eq sq h₁ h₂ h y hy']
    exact localLift_i sq h₁ h₂ hy' _

lemma truncLift_comp_whiskerLeft :
    truncLift sq h₁ h₂ h ≫ Functor.whiskerLeft (le r n).ι p = v := by
  refine NatTrans.ext (funext fun y => ?_)
  change (truncLift sq h₁ h₂ h).app y ≫ p.app y.obj = v.app y
  by_cases hy : r.deg y.obj < n
  · rw [truncLift_lt sq h₁ h₂ h y hy]
    exact NatTrans.congr_app h₂ ⟨y.obj, hy⟩
  · have hy' : r.deg y.obj = n := by have := y.property; omega
    rw [truncLift_eq sq h₁ h₂ h y hy']
    exact localLift_p sq h₁ h₂ hy' _

end Step

/-- **One-degree extension of lifts.** A commutative square of `R_{≤ n}`-diagrams, with a lift
`α` on `R_{<n}`, has a lift extending `α`, provided `λ_x(i)` lifts against `μ_x(p)` at every `x`
of degree `n`. -/
theorem exists_truncLift {F G E B : R ⥤ C} (i : F ⟶ G) (p : E ⟶ B)
    (h : ∀ x, r.deg x = n → HasLiftingProperty (relLatch r i x) (relMatch r p x))
    (u : (le r n).ι ⋙ F ⟶ (le r n).ι ⋙ E) (v : (le r n).ι ⋙ G ⟶ (le r n).ι ⋙ B)
    (sq : u ≫ Functor.whiskerLeft (le r n).ι p = Functor.whiskerLeft (le r n).ι i ≫ v)
    (α : (lt r n).ι ⋙ G ⟶ (lt r n).ι ⋙ E)
    (h₁ : Functor.whiskerLeft (lt r n).ι i ≫ α = lower u)
    (h₂ : α ≫ Functor.whiskerLeft (lt r n).ι p = lower v) :
    ∃ β : (le r n).ι ⋙ G ⟶ (le r n).ι ⋙ E, lower β = α ∧
      Functor.whiskerLeft (le r n).ι i ≫ β = u ∧ β ≫ Functor.whiskerLeft (le r n).ι p = v :=
  ⟨truncLift sq h₁ h₂ h, lower_truncLift sq h₁ h₂ h, whiskerLeft_comp_truncLift sq h₁ h₂ h,
    truncLift_comp_whiskerLeft sq h₁ h₂ h⟩

/-! ### Extending a stage to a global lift -/

end StableAdams.ArithmeticFractureSquare.BKCompleteness.TruncReedy
