module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.Lifting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projective cofibrations of `G`-diagrams are free relative cells

For the one-object category `BG` (made `u`-small), every projective cofibration of diagrams
`BG ⥤ sSet` (i.e. every map in `Ibd.rlp.llp`) is a monomorphism with free `G`-action on the
simplices off its image (`GC`). This identifies the left class of the projective
small-object factorization with the pointed group cofibrations of the BF conventions.

Proof: `Ibd.rlp.llp` consists of the retracts of `ℕ`-indexed transfinite compositions of pushouts
of coproducts of the free cells `F_* ∂Δ[k] → F_* Δ[k]`
(`SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0`); `GC` contains the free cells
and is stable under coproducts, cobase change, `ℕ`-transfinite composition and retracts, all
checked on simplices (evaluation preserves colimits; colimits of types are described
elementwise).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory MorphismProperty

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma.GroupModel

open SSet CommaRect

variable {G : Type} [Group G]

/-- The object of `BG`. -/
abbrev st : BG.{u} G := AsSmall.up.obj (SingleObj.star G)

/-- The morphism `g` of `BG`. -/
abbrev gh (g : G) : (st : BG.{u} G) ⟶ st := AsSmall.up.map (g : SingleObj.star G ⟶ SingleObj.star G)

/-- Monomorphism with free action off the image, on simplices. -/
def GC : MorphismProperty (BG.{u} G ⥤ SSet.{u}) := fun F F' f =>
  ∀ n : SimplexCategoryᵒᵖ, Function.Injective ((f.app st).app n) ∧
    ∀ y : (F'.obj st).obj n, y ∉ Set.range ((f.app st).app n) →
      ∀ g : G, (F'.map (gh g)).app n y = y → g = 1

section Basic

variable {F F' F'' : BG.{u} G ⥤ SSet.{u}}

lemma app_act (f : F ⟶ F') (g : G) (n : SimplexCategoryᵒᵖ) (x : (F.obj st).obj n) :
    (f.app st).app n ((F.map (gh g)).app n x) = (F'.map (gh g)).app n ((f.app st).app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (gh g)) n) x

lemma GC_comp {f : F ⟶ F'} {f' : F' ⟶ F''} (hf : GC f) (hf' : GC f') : GC (f ≫ f') := by
  intro n
  refine ⟨(hf' n).1.comp (hf n).1, fun z hz g hg => ?_⟩
  by_cases hz' : z ∈ Set.range ((f'.app st).app n)
  · obtain ⟨y, rfl⟩ := hz'
    have hy : y ∉ Set.range ((f.app st).app n) := by
      rintro ⟨x, rfl⟩
      exact hz ⟨x, rfl⟩
    refine (hf n).2 y hy g ((hf' n).1 ?_)
    rw [app_act, hg]
  · exact (hf' n).2 z hz' g hg

lemma GC_of_isIso (f : F ⟶ F') [IsIso f] : GC f := by
  intro n
  have : IsIso ((f.app st).app n) := inferInstance
  have hb := (isIso_iff_bijective ((f.app st).app n)).mp this
  exact ⟨hb.1, fun y hy => absurd (hb.2 y) (by simpa using hy)⟩

lemma ev_eq {φ ψ : F ⟶ F'} (h : φ = ψ) (n : SimplexCategoryᵒᵖ) (x : (F.obj st).obj n) :
    (φ.app st).app n x = (ψ.app st).app n x := by rw [h]

lemma ev_comp (φ : F ⟶ F') (ψ : F' ⟶ F'') (n : SimplexCategoryᵒᵖ) (x : (F.obj st).obj n) :
    ((φ ≫ ψ).app st).app n x = (ψ.app st).app n ((φ.app st).app n x) := rfl

lemma GC_of_retract {f : F ⟶ F'} {W W' : BG.{u} G ⥤ SSet.{u}} {f' : W ⟶ W'}
    (h : RetractArrow f f') (hf' : GC f') : GC f := by
  intro n
  have hl : ∀ x, (h.r.left.app st).app n ((h.i.left.app st).app n x) = x := fun x =>
    (ev_comp _ _ n x).symm.trans ((ev_eq h.retract_left n x).trans rfl)
  have hr : ∀ y, (h.r.right.app st).app n ((h.i.right.app st).app n y) = y := fun y =>
    (ev_comp _ _ n y).symm.trans ((ev_eq h.retract_right n y).trans rfl)
  have hiw : ∀ x, (f'.app st).app n ((h.i.left.app st).app n x) =
      (h.i.right.app st).app n ((f.app st).app n x) := fun x =>
    (ev_comp _ _ n x).symm.trans ((ev_eq h.i_w n x).trans (ev_comp _ _ n x))
  have hrw : ∀ w, (f.app st).app n ((h.r.left.app st).app n w) =
      (h.r.right.app st).app n ((f'.app st).app n w) := fun w =>
    (ev_comp _ _ n w).symm.trans ((ev_eq h.r_w n w).trans (ev_comp _ _ n w))
  refine ⟨fun x y hxy => ?_, fun y hy g hg => ?_⟩
  · rw [← hl x, ← hl y]
    congr 1
    apply (hf' n).1
    rw [hiw, hiw, hxy]
  · refine (hf' n).2 ((h.i.right.app st).app n y) ?_ g ?_
    · rintro ⟨w, hw⟩
      apply hy
      refine ⟨(h.r.left.app st).app n w, ?_⟩
      rw [hrw, hw, hr]
    · exact (app_act h.i.right g n y).symm.trans (congrArg (fun z => (h.i.right.app st).app n z) hg)

end Basic

/-! ### Colimits of types, elementwise -/

section Types

lemma types_inl_inj {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
    {b : X₃ ⟶ X₄} (h : IsPushout t l r b) (hl : Function.Injective l) {x y : X₃}
    (hx : x ∉ Set.range l) (hxy : b y = b x) : y = x := by
  have : Mono l := (mono_iff_injective l).2 hl
  have he := h.flip.isColimit.comp_coconePointUniqueUpToIso_hom
    (Types.Pushout.isColimitCocone l t) WalkingSpan.left
  have h2 : Types.Pushout.inl l t y = Types.Pushout.inl l t x :=
    (ConcreteCategory.congr_hom he y).symm.trans ((congrArg ((h.flip.isColimit.coconePointUniqueUpToIso
      (Types.Pushout.isColimitCocone l t)).hom) hxy).trans (ConcreteCategory.congr_hom he x))
  have h3 := (Types.Pushout.quot_mk_eq_iff l t (Sum.inl y) (Sum.inl x)).1 h2
  rw [Types.Pushout.inl_rel'_inl_iff] at h3
  rcases h3 with h3 | ⟨_, y₀, _, _, rfl⟩
  · exact h3
  · exact absurd ⟨y₀, rfl⟩ hx

variable {J : Type u} {F : Discrete J ⥤ Type u} {c : Cocone F} (hc : IsColimit c)

/-- The cofan of a cocone over a discrete category. -/
def cofanOf (c : Cocone F) : Cofan (fun j : J => F.obj ⟨j⟩) := Cofan.mk c.pt (fun j => c.ι.app ⟨j⟩)

include hc in
lemma isColimit_cofanOf : Nonempty (IsColimit (cofanOf c)) := by
  refine ⟨(IsColimit.precomposeHomEquiv Discrete.natIsoFunctor (cofanOf c)).1
    (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun j => ?_))⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

include hc in
lemma disc_inj (j : Discrete J) : Function.Injective (c.ι.app j) :=
  Cofan.inj_injective_of_isColimit (isColimit_cofanOf hc).some j.as

include hc in
lemma disc_disj {j k : Discrete J} (x : F.obj j) (y : F.obj k) (h : c.ι.app j x = c.ι.app k y) :
    j = k :=
  congrArg Discrete.mk (Cofan.eq_of_inj_apply_eq_of_isColimit (isColimit_cofanOf hc).some x y h)

include hc in
lemma disc_surj (z : c.pt) : ∃ (j : Discrete J) (x : F.obj j), c.ι.app j x = z := by
  obtain ⟨j, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit (isColimit_cofanOf hc).some z
  exact ⟨⟨j⟩, x, hx⟩

end Types

/-! ### Closure properties of `GC` -/

section Closure

/-- Evaluation at `st` and simplicial degree `n`. -/
abbrev Ev (n : SimplexCategoryᵒᵖ) : (BG.{u} G ⥤ SSet.{u}) ⥤ Type u :=
  (evaluation (BG.{u} G) SSet.{u}).obj st ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n

lemma GC_Ibd : Ibd (B := BG.{u} G) ≤ GC := by
  rintro _ _ _ ⟨⟨b, k⟩⟩
  intro n
  obtain ⟨⟨m⟩⟩ := n
  refine ⟨fun x y hxy => ?_, fun y _ g hg => ?_⟩
  · rw [FbMap_app_apply, FbMap_app_apply] at hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact _root_.Prod.ext h1 (Subtype.ext h2)
  · rw [Fb_map_apply] at hg
    have h1 := congrArg (fun q => ULift.down (Prod.fst q)) hg
    change y.1.down ≫ g = y.1.down at h1
    rw [SingleObj.comp_as_mul] at h1
    exact mul_right_cancel (h1.trans (one_mul _).symm)

lemma GC_pushouts : GC.pushouts ≤ (GC : MorphismProperty (BG.{u} G ⥤ SSet.{u})) := by
  rintro X Y q ⟨A, B, p, f, g, hp, sq⟩
  intro n
  have h' := sq.map (Ev n)
  refine ⟨Types.pushoutCocone_inr_injective_of_isColimit h'.flip.isColimit (hp n).1,
    fun y hy γ hγ => ?_⟩
  rcases Types.eq_or_eq_of_isPushout' h' y with ⟨x₂, hx₂⟩ | ⟨x₃, hx₃, hx₃'⟩
  · exact absurd ⟨x₂, hx₂⟩ hy
  · refine (hp n).2 x₃ hx₃' γ (types_inl_inj h' (hp n).1 hx₃' ?_)
    change (g.app st).app n ((B.map (gh γ)).app n x₃) = (g.app st).app n x₃
    rw [app_act]
    rw [show (g.app st).app n x₃ = y from hx₃, hγ]

lemma GC_coproducts : coproducts.{u} (GC : MorphismProperty (BG.{u} G ⥤ SSet.{u})) ≤ GC := by
  intro X Y f hf
  rw [coproducts, iSup_iff] at hf
  obtain ⟨J, hJ⟩ := hf
  obtain ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩ := hJ
  intro n
  have d₁ := isColimitOfPreserves (Ev n) h₁
  have d₂ := isColimitOfPreserves (Ev n) h₂
  have hfac : ∀ (j : Discrete J) (a : (Ev n).obj (X₁.obj j)),
      (((h₁.desc (Cocone.mk _ (φ ≫ c₂.ι))).app st).app n) (((c₁.ι.app j).app st).app n a) =
        ((c₂.ι.app j).app st).app n (((φ.app j).app st).app n a) := fun j a =>
    (ev_comp _ _ n a).symm.trans ((ev_eq (h₁.fac _ j) n a).trans rfl)
  refine ⟨fun x x' hxx' => ?_, fun z hz γ hγ => ?_⟩
  · obtain ⟨j, a, rfl⟩ := disc_surj d₁ x
    obtain ⟨k, a', rfl⟩ := disc_surj d₁ x'
    change (((h₁.desc _).app st).app n) (((c₁.ι.app j).app st).app n a) =
      (((h₁.desc _).app st).app n) (((c₁.ι.app k).app st).app n a') at hxx'
    rw [hfac, hfac] at hxx'
    obtain rfl := disc_disj d₂ _ _ hxx'
    rw [(hφ j n).1 (disc_inj d₂ j hxx')]
  · obtain ⟨j, b, rfl⟩ := disc_surj d₂ z
    have hb : b ∉ Set.range (((φ.app j).app st).app n) := by
      rintro ⟨a, rfl⟩
      exact hz ⟨_, hfac j a⟩
    refine (hφ j n).2 b hb γ (disc_inj d₂ j ?_)
    change ((c₂.ι.app j).app st).app n ((((X₂.obj j)).map (gh γ)).app n b) =
      ((c₂.ι.app j).app st).app n b
    rw [app_act]
    exact hγ

lemma GC_id (F : BG.{u} G ⥤ SSet.{u}) : GC (𝟙 F) := GC_of_isIso _

lemma GC_of_eq {F F' : BG.{u} G ⥤ SSet.{u}} {f f' : F ⟶ F'} (e : f = f') (h : GC f') : GC f := by
  subst e; exact h

lemma GC_transfinite {W : MorphismProperty (BG.{u} G ⥤ SSet.{u})} (hW : W ≤ GC)
    {X Y : BG.{u} G ⥤ SSet.{u}} {f : X ⟶ Y} (h : W.TransfiniteCompositionOfShape ℕ f) :
    GC f := by
  have hstep : ∀ k, GC (h.F.map (homOfLE (Nat.le_succ k))) := fun k =>
    hW _ (h.map_mem k (not_isMax k))
  have hcomp : ∀ k j (hkj : k ≤ j), GC (h.F.map (homOfLE hkj)) := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base =>
      exact GC_of_eq ((congrArg h.F.map (Subsingleton.elim _ (𝟙 k))).trans (h.F.map_id k))
        (GC_id _)
    | succ j hkj ih =>
      exact GC_of_eq ((congrArg h.F.map (Subsingleton.elim _
        (homOfLE hkj ≫ homOfLE (Nat.le_succ j)))).trans (h.F.map_comp _ _)) (GC_comp ih (hstep j))
  have hmap : ∀ {k j : ℕ} (φ : k ⟶ j), GC (h.F.map φ) := fun φ => hcomp _ _ (leOfHom φ)
  rw [← h.fac]
  refine GC_comp (GC_of_isIso _) ?_
  intro n
  have hc := isColimitOfPreserves (Ev n) h.isColimit
  have hinj : ∀ k, Function.Injective (((h.incl.app k).app st).app n) := fun k x y hxy => by
    obtain ⟨j, φ, hj⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).1 hxy
    exact (hmap φ n).1 hj
  refine ⟨hinj ⊥, fun z hz γ hγ => ?_⟩
  obtain ⟨k, w, rfl⟩ := Types.jointly_surjective_of_isColimit hc z
  have hnat : ∀ a, ((h.incl.app k).app st).app n
      (((h.F.map (homOfLE (Nat.zero_le k))).app st).app n a) = ((h.incl.app ⊥).app st).app n a :=
    fun a => (ev_comp _ _ n a).symm.trans
      ((ev_eq (h.incl.naturality (homOfLE (Nat.zero_le k))) n a).trans rfl)
  have hw : w ∉ Set.range (((h.F.map (homOfLE (Nat.zero_le k))).app st).app n) := by
    rintro ⟨a, rfl⟩
    exact hz ⟨a, (hnat a).symm⟩
  refine (hcomp 0 k (Nat.zero_le k) n).2 w hw γ (hinj k ?_)
  rw [app_act]
  exact hγ

end Closure

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- **Projective cofibrations of `BG`-diagrams are monomorphisms with free action off the
image.** -/
theorem GC_of_projCof {X Y : BG.{u} G ⥤ SSet.{u}} (f : X ⟶ Y)
    (hf : (Ibd (B := BG.{u} G)).rlp.llp f) : GC f := by
  rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0] at hf
  obtain ⟨Z, W, g, hr, ⟨h⟩⟩ := hf
  exact GC_of_retract hr (GC_transfinite (fun _ _ _ hp =>
    GC_pushouts _ (pushouts_monotone (le_trans (coproducts_monotone GC_Ibd) GC_coproducts) _ hp)) h)

end StableAdams.SectionedFibrationClassification.BFGamma.GroupModel
