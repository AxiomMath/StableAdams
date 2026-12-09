module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.BaseChange
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.ReducedBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Effectivity along a composite (Lemma A)

* `essSurj_of_pullDatum`: the square reduction with a fully faithful `pullDatum` as hypothesis;
* `act_can_eq_pull`: on the kernel pair `R u ⊆ R (u ≫ p)`, the pulled-back gluing map of a datum for `p` is the
  canonical gluing map of `u` (diagonal condition);
* `pullDatumComp_full`: pulling data back along `u` (over the identity of `S`) is full when maps descend along `u`;
* **`essSurj_of_comp`**: for `u` surjective with `finiteEtaleToDescent u` full, effectivity along `u ≫ p` implies
  effectivity along `p`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

section general

variable {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
  (hsq : u ≫ p = p' ≫ g)

/-- **The square reduction with a fully faithful `pullDatum`.** -/
theorem essSurj_of_pullDatum (hF : (pullDatum u g hsq).Full) (hF' : (pullDatum u g hsq).Faithful)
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

end general

section comp

variable {X' X S : Scheme.{u}} (u : X' ⟶ X) (p : X ⟶ S)

lemma comp_sq : u ≫ p = (u ≫ p) ≫ 𝟙 S := (Category.comp_id _).symm

/-- The kernel pair of `u` inside that of `u ≫ p`. -/
noncomputable def jR : R u ⟶ R (u ≫ p) :=
  pullback.lift (p₁ u) (p₂ u) (by rw [← Category.assoc, pullback.condition, Category.assoc])

@[reassoc (attr := simp)] lemma jR_p₁ : jR u p ≫ p₁ (u ≫ p) = p₁ u := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma jR_p₂ : jR u p ≫ p₂ (u ≫ p) = p₂ u := pullback.lift_snd _ _ _

lemma jR_uR : jR u p ≫ uR u (𝟙 S) (comp_sq u p) = p₁ u ≫ u ≫ Δ p := by
  apply pullback.hom_ext
  · simp
  · simp [pullback.condition]

/-- **On the kernel pair of `u`, the pulled-back gluing map is the canonical one.** -/
lemma act_can_eq_pull (D : Datum p) {W : Scheme.{u}} (v : W ⟶ pullback D.V.obj.hom u) (r : W ⟶ R u)
    (h : v ≫ ((pb u).obj D.V.obj).hom = r ≫ p₁ u) :
    act ((pb u).obj D.V.obj) (canIso u D.V.obj).hom v r h =
      act ((pb u).obj D.V.obj) (pullθ u (𝟙 S) (comp_sq u p) D.V.obj D.θ).hom v (r ≫ jR u p)
        (by rw [h, Category.assoc, jR_p₁]) := by
  rw [act_can]
  refine pullback.hom_ext (f := D.V.obj.hom) (g := u) ?_ ?_
  · rw [pullback.lift_fst, act_pull_fst]
    refine (D.act_diag _ _ _ ?_).symm
    rw [Category.assoc, jR_uR]
    have h' : v ≫ pullback.snd D.V.obj.hom u = r ≫ p₁ u := h
    rw [← Category.assoc, ← h', Category.assoc, ← pullback.condition_assoc]
    simp only [Category.assoc]
  · rw [pullback.lift_snd, act_pull_snd, Category.assoc, jR_p₂]

variable [Surjective u]

/-- **Pulling data back along `u` is full** when maps descend along `u`. -/
theorem pullDatumComp_full [(finiteEtaleToDescent u).Full] : (pullDatum u (𝟙 S) (comp_sq u p)).Full where
  map_surjective {D₁ D₂} ψ := by
    -- `ψ.f` is a morphism of canonical `u`-data
    let ψf : (pullFE u).obj D₁.V ⟶ (pullFE u).obj D₂.V := (ψ : Datum.Hom _ _).f
    have hcomm : (pb (p₁ u)).map ψf.hom ≫ (canIso u D₂.V.obj).hom =
        (canIso u D₁.V.obj).hom ≫ (pb (p₂ u)).map ψf.hom := by
      refine (comm_iff_act ((pb u).obj D₁.V.obj) (canIso u D₁.V.obj).hom (canIso u D₂.V.obj).hom ψf.hom).2
        (fun v r h => ?_)
      rw [act_can_eq_pull u p D₂, act_can_eq_pull u p D₁]
      exact (comm_iff_act ((pb u).obj D₁.V.obj) (pullθ u (𝟙 S) (comp_sq u p) D₁.V.obj D₁.θ).hom
        (pullθ u (𝟙 S) (comp_sq u p) D₂.V.obj D₂.θ).hom ψf.hom).1 (ψ : Datum.Hom _ _).comm v (r ≫ jR u p) _
    let ψc : (finiteEtaleToDescent u).obj D₁.V ⟶ (finiteEtaleToDescent u).obj D₂.V := ⟨ψf, hcomm⟩
    obtain ⟨f, hf⟩ := (finiteEtaleToDescent u).map_surjective ψc
    have hf' : (pullFE u).map f = (ψ : Datum.Hom _ _).f := congrArg (fun χ => (χ : Datum.Hom _ _).f) hf
    have := surjective_uR u (𝟙 S) (comp_sq u p)
    have hc := (ψ : Datum.Hom _ _).comm
    rw [← hf'] at hc
    exact ⟨⟨f, comm_of_pull u (𝟙 S) (comp_sq u p) f hc⟩, by ext : 1; exact hf'⟩

/-- **Effectivity along a composite**: for `u` surjective with maps descending along `u`, effectivity along
`u ≫ p` implies effectivity along `p`. -/
theorem essSurj_of_comp [(finiteEtaleToDescent u).Full] [(finiteEtaleToDescent (u ≫ p)).EssSurj] :
    (finiteEtaleToDescent p).EssSurj := by
  have hF := pullDatumComp_full u p
  have hF' := pullDatum_faithful u (𝟙 S) (comp_sq u p)
  exact essSurj_of_pullDatum u (𝟙 S) (comp_sq u p) hF hF'

end comp

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
