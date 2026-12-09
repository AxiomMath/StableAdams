module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.BaseChange
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.NilpotentThickening
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.MapDescent
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of effectivity along a square, and the reduction of an affine scheme (R1, part 2)

* `comm_of_pull`, `pullDatum_full`, `pullDatum_faithful`: for `u` finite, surjective and a monomorphism, and the induced
  `uR : R p' ⟶ R p` surjective, pulling back descent data is fully faithful (descent compatibility is reflected by
  rigidity of maps into étale schemes after the surjective base change along `uR`);
* `surjective_uR`: `uR` is surjective when `g` is a monomorphism and `u` is surjective;
* **`essSurj_of_square`**: if `pullFE g` is essentially surjective and every datum for `p'` is effective, then every
  datum for `p` is effective;
* `pullFE_essSurj_of_isIso`, `pullFE_comp_essSurj`, `redB`: the reduction `Spec (Γ(Y, ⊤) ⧸ nil) ⟶ Y` of an affine
  scheme with Noetherian sections, a surjective closed immersion along which `pullFE` is essentially surjective
  (`pullFE_iQ_isEquivalence`, the nilradical being nilpotent).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

section square

variable {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
  (hsq : u ≫ p = p' ≫ g)

/-- `uR` is surjective when `g` is a monomorphism and `u` is surjective. -/
lemma surjective_uR [Mono g] [Surjective u] : Surjective (uR u g hsq) := by
  refine ⟨fun x => ?_⟩
  have : x ∈ Set.range (uR u g hsq) := by
    rw [uR, Scheme.Pullback.range_map]
    exact ⟨u.surjective _, u.surjective _⟩
  exact this

/-- **Descent compatibility is reflected** along a surjective `uR`. -/
lemma comm_of_pull [Surjective (uR u g hsq)] {D D' : Datum p} (f : D.V ⟶ D'.V)
    (hc : (pb (p₁ p')).map ((pb u).map f.hom) ≫ (pullθ u g hsq D'.V.obj D'.θ).hom =
      (pullθ u g hsq D.V.obj D.θ).hom ≫ (pb (p₂ p')).map ((pb u).map f.hom)) :
    (pb (p₁ p)).map f.hom ≫ D'.θ.hom = D.θ.hom ≫ (pb (p₂ p)).map f.hom := by
  refine (comm_iff_act D.V.obj _ _ f.hom).2 (fun {W} v r h => ?_)
  let q := pullback.fst r (uR u g hsq)
  let r' := pullback.snd r (uR u g hsq)
  have hq : q ≫ r = r' ≫ uR u g hsq := pullback.condition
  refine eq_of_comp_eq_of_surjective D'.V.obj.hom (r ≫ p₂ p) _ _ (act_hom _ _ _ _ _) (by simp) q ?_
  let v' : pullback r (uR u g hsq) ⟶ ((pb u).obj D.V.obj).left :=
    pullback.lift (q ≫ v) (r' ≫ p₁ p') (by
      rw [Category.assoc, h, ← Category.assoc, hq, Category.assoc, uR_p₁, Category.assoc])
  have hv' : v' ≫ ((pb u).obj D.V.obj).hom = r' ≫ p₁ p' := pullback.lift_snd _ _ _
  have H1 := congrArg (· ≫ pullback.fst D'.V.obj.hom u)
    ((comm_iff_act ((pb u).obj D.V.obj) _ _ ((pb u).map f.hom)).1 hc v' r' hv')
  simp only [act_pull_fst, Category.assoc, pb_map_left, pullback.lift_fst, act_pull_fst_assoc] at H1
  have e1 : q ≫ v ≫ f.hom.left = v' ≫ pullback.fst D.V.obj.hom u ≫ f.hom.left := by simp [v']
  have e2 : q ≫ v = v' ≫ pullback.fst D.V.obj.hom u := by simp [v']
  rw [comp_act, comp_act_assoc, act_congr _ _ e1 hq, act_congr _ _ e2 hq]
  exact H1

/-- **`pullFE` along a finite surjective monomorphism is full.** -/
theorem pullFE_full_of_mono {Y S : Scheme.{u}} (f : Y ⟶ S) [IsFinite f] [Surjective f] [Mono f] :
    (pullFE f).Full where
  map_surjective {U₁ U₂} φ := by
    have hmono : pullback.fst (pullback.fst U₁.obj.hom f) (pullback.fst U₁.obj.hom f) =
        pullback.snd (pullback.fst U₁.obj.hom f) (pullback.fst U₁.obj.hom f) :=
      fst_eq_snd_of_mono_eq _
    have hh : pullback.fst U₁.obj.hom f ≫ U₁.obj.hom =
        (φ.hom.left ≫ pullback.fst U₂.obj.hom f) ≫ U₂.obj.hom := by
      have hw : φ.hom.left ≫ pullback.snd U₂.obj.hom f = pullback.snd U₁.obj.hom f := Over.w φ.hom
      rw [pullback.condition, Category.assoc, pullback.condition, ← Category.assoc]
      erw [hw]
    obtain ⟨ψ, hψb, hψq⟩ := descend_map (pullback.fst U₁.obj.hom f) U₂.obj.hom U₁.obj.hom
      (φ.hom.left ≫ pullback.fst U₂.obj.hom f) hh (by rw [hmono])
    refine ⟨ObjectProperty.homMk (Over.homMk ψ hψb), ?_⟩
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    show pullback.lift (pullback.fst U₁.obj.hom f ≫ ψ) (pullback.snd _ _) _ = φ.hom.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hψq]; rfl
    · rw [pullback.lift_snd]; exact (Over.w φ.hom).symm

instance pullDatum_faithful [Surjective u] : (pullDatum u g hsq).Faithful where
  map_injective {D D'} φ ψ hφψ := by
    ext : 1
    exact pullFE_map_injective u _ _ (congrArg (fun χ => (χ : Datum.Hom _ _).f) hφψ)

instance pullDatum_full [IsFinite u] [Surjective u] [Mono u] [Surjective (uR u g hsq)] :
    (pullDatum u g hsq).Full where
  map_surjective {D D'} ψ := by
    have := pullFE_full_of_mono u
    obtain ⟨f, hf⟩ := (pullFE u).map_surjective (ψ : Datum.Hom _ _).f
    have hc := (ψ : Datum.Hom _ _).comm
    rw [← hf] at hc
    exact ⟨⟨f, comm_of_pull u g hsq f hc⟩, by ext : 1; exact hf⟩

/-- **The square reduction.** If `pullFE g` is essentially surjective and every descent datum for `p'` is effective,
then every descent datum for `p` is effective. -/
theorem essSurj_of_square [IsFinite u] [Surjective u] [Mono u] [Surjective (uR u g hsq)]
    [(pullFE g).EssSurj] [(finiteEtaleToDescent p').EssSurj] : (finiteEtaleToDescent p).EssSurj where
  mem_essImage D := by
    let D' := (pullDatum u g hsq).obj D
    let U' := (finiteEtaleToDescent p').objPreimage D'
    let e' : (finiteEtaleToDescent p').obj U' ≅ D' := (finiteEtaleToDescent p').objObjPreimageIso D'
    let U := (pullFE g).objPreimage U'
    let eU : (pullFE g).obj U ≅ U' := (pullFE g).objObjPreimageIso U'
    let E : (pullDatum u g hsq).obj ((finiteEtaleToDescent p).obj U) ≅ (pullDatum u g hsq).obj D :=
      canPull u g hsq U ≪≫ (finiteEtaleToDescent p').mapIso eU ≪≫ e'
    exact ⟨U, ⟨(Functor.FullyFaithful.ofFullyFaithful (pullDatum u g hsq)).preimageIso E⟩⟩

end square

/-! ### Essential surjectivity of `pullFE` -/

instance pullFE_essSurj_of_isIso {Y S : Scheme.{u}} (e : Y ⟶ S) [IsIso e] : (pullFE e).EssSurj where
  mem_essImage V := by
    refine ⟨⟨Over.mk (V.obj.hom ≫ e), ⟨inferInstanceAs (IsFinite (V.obj.hom ≫ e)),
      inferInstanceAs (Etale (V.obj.hom ≫ e))⟩⟩,
      ⟨ObjectProperty.isoMk _ (Over.isoMk (asIso (pullback.fst (V.obj.hom ≫ e) e)) ?_)⟩⟩
    show pullback.fst (V.obj.hom ≫ e) e ≫ V.obj.hom = pullback.snd (V.obj.hom ≫ e) e
    rw [← cancel_mono e, Category.assoc]
    exact pullback.condition

lemma pullFE_comp_essSurj {Y S T : Scheme.{u}} (f : Y ⟶ S) (e : S ⟶ T) [(pullFE f).EssSurj]
    [(pullFE e).EssSurj] : (pullFE (f ≫ e)).EssSurj where
  mem_essImage V := by
    let U₁ := (pullFE f).objPreimage V
    let U₂ := (pullFE e).objPreimage U₁
    let c : (pullFE (f ≫ e)).obj U₂ ≅ (pullFE f).obj ((pullFE e).obj U₂) :=
      ObjectProperty.isoMk _ (cmp f e (f ≫ e) rfl U₂.obj).symm
    exact ⟨U₂, ⟨c ≪≫ (pullFE f).mapIso ((pullFE e).objObjPreimageIso U₁) ≪≫ (pullFE f).objObjPreimageIso V⟩⟩

/-! ### The reduction of an affine scheme -/

section red

variable (Y : Scheme.{u}) [IsAffine Y]

/-- The reduction `Spec (Γ(Y, ⊤) ⧸ nil) ⟶ Y`. -/
noncomputable abbrev redB : Spec (.of (Γ(Y, ⊤) ⧸ nilradical Γ(Y, ⊤))) ⟶ Y :=
  iQ (nilradical Γ(Y, ⊤)) ≫ Y.isoSpec.inv

omit [IsAffine Y] in
instance isReduced_red (A : Type u) [CommRing A] : IsReduced (A ⧸ nilradical A) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

variable [IsNoetherianRing Γ(Y, ⊤)]

omit [IsAffine Y] in
lemma isNilpotent_nil : IsNilpotent (nilradical Γ(Y, ⊤)) := IsNoetherianRing.isNilpotent_nilradical _

instance surjective_redB : Surjective (redB Y) := by
  have := surjective_iQ (isNilpotent_nil Y)
  infer_instance

instance essSurj_redB : (pullFE (redB Y)).EssSurj := by
  have := pullFE_iQ_isEquivalence (isNilpotent_nil Y)
  exact pullFE_comp_essSurj _ _

end red

/-! ### The two reduction steps -/

section steps

variable {X Z : Scheme.{u}}

instance isAffine_redPullback (p : X ⟶ Z) [IsFinite p] [IsAffine Z] : IsAffine (pullback p (redB Z)) :=
  isAffine_of_isAffineHom (pullback.snd p (redB Z))

end steps

/-! ### The reduced form of the effectivity statement -/

variable {X Z : Scheme.{u}}

/-- The sections of an affine scheme locally of finite type over `ℂ` are Noetherian. -/
theorem isNoetherianRing_context (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    IsNoetherianRing Γ(Z.left, ⊤) := by
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
