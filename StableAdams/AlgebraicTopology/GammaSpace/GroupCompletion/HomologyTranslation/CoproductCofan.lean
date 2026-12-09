module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Coproduct cofans in `ModuleCat` give the direct-sum maps of `TranslationGlue`

Grade splittings of homology have the form `IsColimit (Cofan.mk P f)` in `ModuleCat R`. `cofan_toModule_bijective` turns such a cofan into the
bijective linear map `⨁ i, Z i → P`, `DirectSum.toModule (fun i ↦ (f i).hom)`, which is the input shape of
`TranslationGlue.ker_killed_of_graded` (surjective `eM`, injective `eN`).
-/

open CategoryTheory Limits DirectSum

namespace StableAdams.McDuffSegalGroupCompletion.TranslationGlue

universe u v w

variable {R : Type w} [Ring R] {ι : Type u} [DecidableEq ι] {Z : ι → ModuleCat.{max u v} R}

/-- **A coproduct cofan in `ModuleCat` is the direct sum.** -/
theorem cofan_toModule_bijective {P : ModuleCat.{max u v} R} (f : ∀ i, Z i ⟶ P)
    (hc : IsColimit (Cofan.mk P f)) :
    Function.Bijective (DirectSum.toModule R ι P fun i => (f i).hom) := by
  haveI : HasCoproduct Z := HasColimit.mk ⟨_, hc⟩
  let e : ModuleCat.of R (⨁ i, Z i) ≅ P :=
    (ModuleCat.coprodIsoDirectSum Z).symm ≪≫
      (colimit.isColimit (Discrete.functor Z)).coconePointUniqueUpToIso hc
  have hgen : ∀ i (x : Z i), e.hom.hom (DirectSum.lof R ι (fun i => Z i) i x) = (f i).hom x := by
    intro i x
    have h1 := ModuleCat.lof_coprodIsoDirectSum_inv Z i
    have h2 := (colimit.isColimit (Discrete.functor Z)).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    have h3 : ModuleCat.ofHom (DirectSum.lof R ι (fun i => Z i) i) ≫ e.hom = f i := by
      simp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, h1]
      exact h2
    exact congrArg (fun g => g.hom x) h3
  have heq : ∀ y, e.hom.hom y = DirectSum.toModule R ι P (fun i => (f i).hom) y := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [← DirectSum.lof_eq_of R, hgen, DirectSum.toModule_lof]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  have hb : Function.Bijective e.hom.hom := e.toLinearEquiv.bijective
  rwa [show (⇑e.hom.hom : _ → _) = ⇑(DirectSum.toModule R ι P fun i => (f i).hom) from funext heq] at hb

end StableAdams.McDuffSegalGroupCompletion.TranslationGlue
