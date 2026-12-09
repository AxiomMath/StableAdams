


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Lifting through relative latching and matching squares

If `λ_x(i)` lifts on the left against `μ_x(p)` for every `x`, then `i` lifts on the left against `p`
as a map of diagrams. A lift is built degree by degree: given a lift below degree `n`, at each
`x` of degree `n` the relative latching/matching square has a lift, and the one-degree theorem for
transformations extends the lower lift over `R_{≤n}`. No functorial choice of lifts is made.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

lemma extℓ_restr {n : ℕ} (G : R ⥤ C) (x : {x : R // r.deg x = n}) :
    extℓ ((le r n).ι ⋙ G) rfl x = latchMapAt r G x.2.le := by
  refine latching_hom_ext r _ _ fun a => ?_
  erw [latchι_extℓ, latchι_latchMapAt]
  simp only [eqToHom_refl, Category.id_comp]
  rfl

lemma extm_restr {n : ℕ} (G : R ⥤ C) (x : {x : R // r.deg x = n}) :
    extm ((le r n).ι ⋙ G) rfl x = matchMapAt r G x.2.le := by
  refine matching_hom_ext r _ _ fun b => ?_
  erw [extm_matchπ, matchMapAt_matchπ]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

namespace Lifting

variable {F G E B : R ⥤ C} {i : F ⟶ G} {p : E ⟶ B} {u : F ⟶ E} {v : G ⟶ B}

variable (r i p u v) in
/-- A lift of the square below degree `n`. -/
abbrev Stage (n : ℕ) : Type _ :=
  {α : (lt r n).ι ⋙ G ⟶ (lt r n).ι ⋙ E //
    Functor.whiskerLeft (lt r n).ι i ≫ α = Functor.whiskerLeft (lt r n).ι u ∧
      α ≫ Functor.whiskerLeft (lt r n).ι p = Functor.whiskerLeft (lt r n).ι v}

variable (sq : u ≫ p = i ≫ v)

section Local

variable {n : ℕ} (s : Stage r i p u v n) {x : R} (hx : r.deg x = n)

/-- The top map `F_x ⊔_{L_x F} L_x G → E_x` of the relative square. -/
noncomputable def top : pushout (latchMapAt r F hx.le)
    (latchingMap r (Functor.whiskerLeft (lt r n).ι i) hx.le) ⟶ E.obj x :=
  pushout.desc (u.app x) (latchingMap r s.1 hx.le ≫ latchMapAt r E hx.le) (by
    rw [latchMapAt_comm r u, ← latchingMap_comp_assoc, s.2.1])

/-- The bottom map `G_x → B_x ×_{M_x B} M_x E` of the relative square. -/
noncomputable def bot : G.obj x ⟶ pullback (matchMapAt r B hx.le)
    (matchingMap r (Functor.whiskerLeft (lt r n).ι p) hx.le) :=
  pullback.lift (v.app x) (matchMapAt r G hx.le ≫ matchingMap r s.1 hx.le) (by
    rw [matchMapAt_comm r v, Category.assoc, ← matchingMap_comp, s.2.2])

include sq in
lemma commSq : CommSq (top s hx) (relLatchAt r i hx.le) (relMatchAt r p hx.le) (bot s hx) := by
  constructor
  refine pushout.hom_ext ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [top, bot, pushout.inl_desc_assoc, inl_relLatchAt_assoc, Category.assoc,
        relMatchAt_fst, pullback.lift_fst]
      exact NatTrans.congr_app sq x
    · simp only [top, bot, pushout.inl_desc_assoc, inl_relLatchAt_assoc, Category.assoc,
        relMatchAt_snd, pullback.lift_snd]
      rw [reassoc_of% (matchMapAt_comm r i hx.le), ← matchingMap_comp, s.2.1, matchMapAt_comm r u]
  · refine pullback.hom_ext ?_ ?_
    · simp only [top, bot, pushout.inr_desc_assoc, inr_relLatchAt_assoc, Category.assoc,
        relMatchAt_fst, pullback.lift_fst]
      rw [latchMapAt_comm r p, ← latchingMap_comp_assoc, s.2.2, latchMapAt_comm r v]
    · simp only [top, bot, pushout.inr_desc_assoc, inr_relLatchAt_assoc, Category.assoc,
        relMatchAt_snd, pullback.lift_snd]
      rw [reassoc_of% (latchMapAt_matchMapAt r G hx.le), latchMapAt_matchMapAt r E hx.le]
      exact (kappa_natural r hx.le s.1).symm

variable (hl : HasLiftingProperty (relLatchAt r i hx.le) (relMatchAt r p hx.le))

/-- The chosen lift at a degree-`n` object. -/
noncomputable def localLift : G.obj x ⟶ E.obj x := (commSq sq s hx).lift

lemma localLift_i : i.app x ≫ localLift sq s hx hl = u.app x := by
  have h := congrArg (pushout.inl _ _ ≫ ·) (commSq sq s hx).fac_left
  simp only [inl_relLatchAt_assoc, top, pushout.inl_desc] at h
  exact h

lemma localLift_p : localLift sq s hx hl ≫ p.app x = v.app x := by
  have h := congrArg (· ≫ pullback.fst _ _) (commSq sq s hx).fac_right
  simp only [Category.assoc, relMatchAt_fst, bot, pullback.lift_fst] at h
  exact h

lemma localLift_latch :
    latchMapAt r G hx.le ≫ localLift sq s hx hl = latchingMap r s.1 hx.le ≫ latchMapAt r E hx.le := by
  have h := congrArg (pushout.inr _ _ ≫ ·) (commSq sq s hx).fac_left
  simp only [inr_relLatchAt_assoc, top, pushout.inr_desc] at h
  exact h

lemma localLift_match :
    localLift sq s hx hl ≫ matchMapAt r E hx.le = matchMapAt r G hx.le ≫ matchingMap r s.1 hx.le := by
  have h := congrArg (· ≫ pullback.snd _ _) (commSq sq s hx).fac_right
  simp only [Category.assoc, relMatchAt_snd, bot, pullback.lift_snd] at h
  exact h

end Local

variable (h : ∀ x, HasLiftingProperty (relLatch r i x) (relMatch r p x))

/-- The degree-`n` components of the next stage. -/
noncomputable def comps {n : ℕ} (s : Stage r i p u v n) (x : {x : R // r.deg x = n}) :
    ((le r n).ι ⋙ G).obj ⟨x.1, x.2.le⟩ ⟶ ((le r n).ι ⋙ E).obj ⟨x.1, x.2.le⟩ :=
  localLift sq s x.2 (hasLiftingProperty_relAt r i p x.2 (h x.1))

lemma comps_compatible {n : ℕ} (s : Stage r i p u v n) :
    Compatible (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) s.1 (comps sq h s) := fun x =>
  ⟨by rw [extℓ_restr, extℓ_restr]; exact localLift_latch sq s x.2 _,
    by rw [extm_restr, extm_restr]; exact localLift_match sq s x.2 _⟩

/-- The lift over `R_{≤n}` extending a stage. -/
noncomputable def extendStage {n : ℕ} (s : Stage r i p u v n) : (le r n).ι ⋙ G ⟶ (le r n).ι ⋙ E :=
  TransGlue.trans (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) s.1 (comps sq h s)
    (comps_compatible sq h s)

lemma extendStage_i {n : ℕ} (s : Stage r i p u v n) (y : (le r n).FullSubcategory) :
    i.app y.obj ≫ (extendStage sq h s).app y = u.app y.obj := by
  change i.app y.obj ≫ TransGlue.app (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) s.1
    (comps sq h s) y = _
  by_cases hy : r.deg y.obj < n
  · rw [TransGlue.app_lt _ _ y hy]
    exact NatTrans.congr_app s.2.1 ⟨y.obj, hy⟩
  · rw [TransGlue.app_eq _ _ y (by have := y.property; omega)]
    exact localLift_i sq s _ _

lemma extendStage_p {n : ℕ} (s : Stage r i p u v n) (y : (le r n).FullSubcategory) :
    (extendStage sq h s).app y ≫ p.app y.obj = v.app y.obj := by
  change TransGlue.app (G := (le r n).ι ⋙ G) (G' := (le r n).ι ⋙ E) s.1 (comps sq h s) y ≫
    p.app y.obj = _
  by_cases hy : r.deg y.obj < n
  · rw [TransGlue.app_lt _ _ y hy]
    exact NatTrans.congr_app s.2.2 ⟨y.obj, hy⟩
  · rw [TransGlue.app_eq _ _ y (by have := y.property; omega)]
    exact localLift_p sq s _ _

lemma extendStage_lt {n : ℕ} (s : Stage r i p u v n) (y : (le r n).FullSubcategory)
    (hy : r.deg y.obj < n) : (extendStage sq h s).app y = s.1.app ⟨y.obj, hy⟩ :=
  TransGlue.app_lt _ _ y hy

/-- The next stage. -/
noncomputable def step {n : ℕ} (s : Stage r i p u v n) : Stage r i p u v (n + 1) :=
  ⟨{ app := fun y => (extendStage sq h s).app ⟨y.obj, Nat.lt_succ_iff.mp y.property⟩
     naturality := fun y y' f =>
      (extendStage sq h s).naturality (X := ⟨y.obj, Nat.lt_succ_iff.mp y.property⟩)
        (Y := ⟨y'.obj, Nat.lt_succ_iff.mp y'.property⟩) (ObjectProperty.homMk f.hom) },
    ⟨NatTrans.ext (funext fun y => extendStage_i sq h s ⟨y.obj, Nat.lt_succ_iff.mp y.property⟩),
      NatTrans.ext (funext fun y => extendStage_p sq h s ⟨y.obj, Nat.lt_succ_iff.mp y.property⟩)⟩⟩

/-- The empty stage. -/
def stage0 : Stage r i p u v 0 :=
  ⟨{ app := fun y => absurd y.property (Nat.not_lt_zero _)
     naturality := fun y => absurd y.property (Nat.not_lt_zero _) },
    ⟨NatTrans.ext (funext fun y => absurd y.property (Nat.not_lt_zero _)),
      NatTrans.ext (funext fun y => absurd y.property (Nat.not_lt_zero _))⟩⟩

/-- All stages. -/
noncomputable def stages : ∀ n, Stage r i p u v n
  | 0 => stage0
  | n + 1 => step sq h (stages n)

lemma stages_succ_app {n : ℕ} (y : R) (hy : r.deg y < n) :
    (stages sq h (n + 1)).1.app ⟨y, Nat.lt_succ_of_lt hy⟩ = (stages sq h n).1.app ⟨y, hy⟩ :=
  extendStage_lt sq h _ ⟨y, hy.le⟩ hy

lemma stages_app {m N : ℕ} (hmN : m ≤ N) (y : R) (hy : r.deg y < m) :
    (stages sq h N).1.app ⟨y, lt_of_lt_of_le hy hmN⟩ = (stages sq h m).1.app ⟨y, hy⟩ := by
  induction N, hmN using Nat.le_induction with
  | base => rfl
  | succ N hmN ih => exact (stages_succ_app sq h y (lt_of_lt_of_le hy hmN)).trans ih

/-- The global lift. -/
noncomputable def lift : G ⟶ E where
  app y := (stages sq h (r.deg y + 1)).1.app ⟨y, Nat.lt_succ_self _⟩
  naturality y z f := by
    have hy := stages_app sq h (le_max_left (r.deg y + 1) (r.deg z + 1)) y (Nat.lt_succ_self _)
    have hz := stages_app sq h (le_max_right (r.deg y + 1) (r.deg z + 1)) z (Nat.lt_succ_self _)
    rw [← hy, ← hz]
    exact (stages sq h _).1.naturality (X := ⟨y, _⟩) (Y := ⟨z, _⟩) (ObjectProperty.homMk f)

lemma i_lift : i ≫ lift sq h = u :=
  NatTrans.ext (funext fun y => NatTrans.congr_app (stages sq h (r.deg y + 1)).2.1 ⟨y, _⟩)

lemma lift_p : lift sq h ≫ p = v :=
  NatTrans.ext (funext fun y => NatTrans.congr_app (stages sq h (r.deg y + 1)).2.2 ⟨y, _⟩)

end Lifting

variable (r) in
/-- **Reedy lifting.** If every relative latching map `λ_x(i)` lifts on the left against the
corresponding relative matching map `μ_x(p)`, then `i` lifts on the left against `p` as a map of
diagrams. -/
theorem hasLiftingProperty_of_rel {F G E B : R ⥤ C} (i : F ⟶ G) (p : E ⟶ B)
    (h : ∀ x, HasLiftingProperty (relLatch r i x) (relMatch r p x)) : HasLiftingProperty i p :=
  ⟨fun {_ _} sq => ⟨⟨⟨Lifting.lift sq.w h, Lifting.i_lift sq.w h, Lifting.lift_p sq.w h⟩⟩⟩⟩

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
