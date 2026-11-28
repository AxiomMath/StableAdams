/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.R1ComponentVanishing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ShortExactSequence
import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killing a class through both rows of the Leray sequence, without `σ_* F = 0`

Let `σ : X ⟶ Y` and `F` be an abelian sheaf on `X` with `R^{≥2} σ_* F = 0` stalkwise. The sheaf `σ_* F` need not vanish. Take `c ∈ H^{m+2}(σ⁻¹V; F)` and a map `φ : Y' ⟶ Y` along which
the `R¹ σ_* F`-component of `c` dies.

**`leray_two_step`**: there is a class `β ∈ Ext^{m+2}(ℤ_{φ⁻¹V}, φ^* σ_* F)` (the remaining `E₂^{m+2,0}`-part) with
the following property. For every further `φ₂ : Y'' ⟶ Y'` with `φ₂^* β = 0`, and every commutative square
`ψ ≫ σ = σ'' ≫ (φ₂ ≫ φ)`, the class `c` pulls back to zero along `ψ`.

So killing a class reduces to killing one class with coefficients in `R¹ σ_* F` and then one class with coefficients
in `σ_* F`, both on the base and along any further maps. No base-change isomorphism is used, and `σ''` is arbitrary.

Proof. Write `c = σ^* y ∘ lerayE` and lift `φ^* y` to `x₁ ∈ Ext^{m+1}(φ^* B¹)`. Put `β = x₁ ∘ ∂`, with `∂`
the class of `φ^*(0 ⟶ σ_* F ⟶ σ_* I⁰ ⟶ B¹ ⟶ 0)`. If `φ₂^* β = 0`, then `φ₂^* x₁` lifts to `φ₂^* φ^* σ_* I⁰`.
The composite `σ^* σ_* I⁰ ⟶ σ^* B¹ ⟶ σ^* Z¹ ⟶ Z¹_I` is the counit followed by `I⁰ ⟶ Z¹_I`, which kills
`e ∈ Ext¹(Z¹_I, F)` (`piBZ_comp_lerayE`).

* `piBZ_comp_lerayE`, `extPull_factor_gen`, **`leray_two_step`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution
  StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact StableAdams.EtaleHomotopyType.ConstructibleEffacement.AbelianSheafLerayShift

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}} (σ : X ⟶ Y) (F : OSh X)

/-- **`σ^* σ_* I⁰ ⟶ σ^* B¹ ⟶ σ^* Z¹` kills `lerayE`**, with no hypothesis on `σ_* F`. -/
lemma piBZ_comp_lerayE :
    (Ext.mk₀ ((oPull σ).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F))).comp (lerayE σ F) (zero_add 1) = 0 := by
  have h := (bPsiMap σ F).comm₂₃
  change (oAdj σ).counit.app ((injRes F).cocomplex.X 0) ≫ (ses (injRes F).cocomplex (injη F) (injη_d F) 0).g =
    (oPull σ).map (cokernel.π (pushη σ (injη F))) ≫ ((oPull σ).map (genBZ σ F) ≫ zPsi σ F) at h
  have key : (Ext.mk₀ ((oAdj σ).counit.app ((injRes F).cocomplex.X 0) ≫
      (ses (injRes F).cocomplex (injη F) (injη_d F) 0).g)).comp
      (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).extClass (zero_add 1) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).comp_extClass, Ext.comp_zero]
  have h0 : (Ext.mk₀ ((oPull σ).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F) ≫ zPsi σ F)).comp
      (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).extClass (zero_add 1) = 0 := by
    rw [Functor.map_comp, Category.assoc, ← h]
    exact key
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero] at h0
  exact h0

/-- Through a factorization `g = σ' ≫ φ`, a class whose `φ`-pullback factors through `φ^* κ` has its `g`-pullback
factoring through `g^* κ`, for any morphism `κ : M ⟶ Z¹` on the base. -/
lemma extPull_factor_gen {X' Y' : TopCat.{0}} (φ : Y' ⟶ Y) (σ' : X' ⟶ Y') (V : Opens Y) {M : OSh Y}
    (κ : M ⟶ zOne (genP σ F)) {n : ℕ} (y : Ext.{0} (freeOpen V) (zOne (genP σ F)) n)
    (x₁ : Ext.{0} (freeOpen ((Opens.map φ).obj V)) ((oPull φ).obj M) n)
    (hx₁ : x₁.comp (Ext.mk₀ ((oPull φ).map κ)) (add_zero n) = extPull φ V (zOne (genP σ F)) n y) :
    ∀ (g : X' ⟶ Y), g = σ' ≫ φ → ∃ w : Ext.{0} (freeOpen ((Opens.map g).obj V)) ((oPull g).obj M) n,
      extPull g V (zOne (genP σ F)) n y = w.comp (Ext.mk₀ ((oPull g).map κ)) (add_zero n) := by
  rintro g rfl
  have h1 := extPull_comp σ' φ V (zOne (genP σ F)) n y
  rw [← hx₁, extPull_comp_mk₀] at h1
  refine ⟨(extPull σ' ((Opens.map φ).obj V) _ n x₁).comp (Ext.mk₀ ((pullCompIso σ' φ).inv.app M))
    (add_zero n), ?_⟩
  have s1 : extPull (σ' ≫ φ) V (zOne (genP σ F)) n y =
      ((extPull (σ' ≫ φ) V (zOne (genP σ F)) n y).comp (Ext.mk₀ ((pullCompIso σ' φ).hom.app _)) (add_zero n)).comp
        (Ext.mk₀ ((pullCompIso σ' φ).inv.app (zOne (genP σ F)))) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id]
  have s2 := congrArg (fun z => z.comp (Ext.mk₀ ((pullCompIso σ' φ).inv.app (zOne (genP σ F)))) (add_zero n)) h1
  have s3 : ((extPull σ' ((Opens.map φ).obj V) _ n x₁).comp
      (Ext.mk₀ ((oPull σ').map ((oPull φ).map κ))) (add_zero n)).comp
        (Ext.mk₀ ((pullCompIso σ' φ).inv.app (zOne (genP σ F)))) (add_zero n) =
      ((extPull σ' ((Opens.map φ).obj V) _ n x₁).comp (Ext.mk₀ ((pullCompIso σ' φ).inv.app M))
        (add_zero n)).comp (Ext.mk₀ ((oPull (σ' ≫ φ)).map κ)) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 2
    exact (pullCompIso σ' φ).inv.naturality κ
  exact s1.trans (s2.symm.trans s3)

/-- **Killing through both Leray rows.** If the `R¹ σ_* F`-component of `c ∈ H^{m+2}(σ⁻¹V; F)` dies along `φ`,
there is `β ∈ Ext^{m+2}(ℤ_{φ⁻¹V}, φ^* σ_* F)` such that `c` dies along every `ψ` lying over `φ₂ ≫ φ` with
`φ₂^* β = 0`. -/
theorem leray_two_step (hR : ∀ n, ExtLocVanish σ F (n + 1)) {Y' : TopCat.{0}} (φ : Y' ⟶ Y) (V : Opens Y) (m : ℕ)
    (c : Ext.{0} (freeOpen ((Opens.map σ).obj V)) F (m + 2))
    (hc : extPull φ V (genR σ F) (m + 1)
      (((genShiftEquiv σ F hR V m).symm c).comp (Ext.mk₀ (genZR σ F)) (add_zero _)) = 0) :
    ∃ β : Ext.{0} (freeOpen ((Opens.map φ).obj V)) ((oPull φ).obj ((oPush σ).obj F)) (m + 2),
      ∀ {X'' Y'' : TopCat.{0}} (φ₂ : Y'' ⟶ Y') (ψ : X'' ⟶ X) (σ'' : X'' ⟶ Y''), ψ ≫ σ = σ'' ≫ (φ₂ ≫ φ) →
        extPull φ₂ ((Opens.map φ).obj V) ((oPull φ).obj ((oPush σ).obj F)) (m + 2) β = 0 →
          extPull ψ ((Opens.map σ).obj V) F (m + 2) c = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, genShiftEquiv σ F hR V m y = c := ⟨_, AddEquiv.apply_symm_apply _ c⟩
  rw [AddEquiv.symm_apply_apply] at hc
  have hS₂ := TwoRow.ses₂_shortExact (genP σ F) (pushη σ (injη F)) (genη_d σ F)
    (pushη_exact σ (injη F) (injη_d F) (mono_injη F) (injη_exact F))
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Ext.{0} (freeOpen ((Opens.map φ).obj V)) ((oPull φ).obj (genB σ F)) (m + 1),
      x₁.comp (Ext.mk₀ ((oPull φ).map (genBZ σ F))) (add_zero _) =
        extPull φ V (zOne (genP σ F)) (m + 1) y := extPull_lift_of_quotient_zero φ V hS₂ y hc
  have hS₁ := TwoRow.ses₁_shortExact (genP σ F) (pushη σ (injη F)) (mono_pushη σ (injη F) (mono_injη F))
  have hS₁φ := hS₁.map_of_exact (oPull φ)
  refine ⟨x₁.comp hS₁φ.extClass (show m + 1 + 1 = m + 2 from rfl), ?_⟩
  intro X'' Y'' φ₂ ψ σ'' hsq hβ
  have hS₁φ₂ := hS₁φ.map_of_exact (oPull φ₂)
  have hβ' := (extPull_comp_ext φ₂ ((Opens.map φ).obj V) x₁ hS₁φ.extClass
    (show m + 1 + 1 = m + 2 from rfl)).symm.trans hβ
  rw [Ext.mapExactFunctor_extClass] at hβ'
  obtain ⟨u, hu⟩ : ∃ u : Ext.{0} (freeOpen ((Opens.map φ₂).obj ((Opens.map φ).obj V)))
      ((oPull φ₂).obj ((oPull φ).obj ((genP σ F).X 0))) (m + 1),
      u.comp (Ext.mk₀ ((oPull φ₂).map ((oPull φ).map (cokernel.π (pushη σ (injη F)))))) (add_zero _) =
        extPull φ₂ ((Opens.map φ).obj V) _ (m + 1) x₁ :=
    Ext.covariant_sequence_exact₃ _ hS₁φ₂ _ (show m + 1 + 1 = m + 2 from rfl) hβ'
  -- `u` lifts `φ₂^* x₁` to `φ₂^* φ^* σ_* I⁰`; transport it to `(φ₂ ≫ φ)^*`.
  let u' := u.comp (Ext.mk₀ ((pullCompIso φ₂ φ).inv.app ((genP σ F).X 0))) (add_zero _)
  have e1 := extPull_comp φ₂ φ V (zOne (genP σ F)) (m + 1) y
  rw [← hx₁, extPull_comp_mk₀, ← hu] at e1
  have hnat : (pullCompIso φ₂ φ).inv.app ((genP σ F).X 0) ≫
      (oPull (φ₂ ≫ φ)).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F) =
      ((oPull φ₂).map ((oPull φ).map (cokernel.π (pushη σ (injη F)))) ≫
        (oPull φ₂).map ((oPull φ).map (genBZ σ F))) ≫ (pullCompIso φ₂ φ).inv.app (zOne (genP σ F)) := by
    rw [← (pullCompIso φ₂ φ).inv.naturality]
    simp only [Functor.comp_map, Functor.map_comp]
  have hu' : u'.comp (Ext.mk₀ ((oPull (φ₂ ≫ φ)).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F))) (add_zero _) =
      extPull (φ₂ ≫ φ) V (zOne (genP σ F)) (m + 1) y := by
    have s1 : u'.comp (Ext.mk₀ ((oPull (φ₂ ≫ φ)).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F))) (add_zero _) =
        ((u.comp (Ext.mk₀ ((oPull φ₂).map ((oPull φ).map (cokernel.π (pushη σ (injη F)))))) (add_zero _)).comp
            (Ext.mk₀ ((oPull φ₂).map ((oPull φ).map (genBZ σ F)))) (add_zero _)).comp
            (Ext.mk₀ ((pullCompIso φ₂ φ).inv.app (zOne (genP σ F)))) (add_zero _) := by
      simp only [u', Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]
      rw [← Category.assoc, hnat, Category.assoc]
    have s2 := congrArg (fun z => z.comp (Ext.mk₀ ((pullCompIso φ₂ φ).inv.app (zOne (genP σ F)))) (add_zero _)) e1
    have s3 : (((extPull (φ₂ ≫ φ) V (zOne (genP σ F)) (m + 1) y).comp
            (Ext.mk₀ ((pullCompIso φ₂ φ).hom.app (zOne (genP σ F)))) (add_zero _))).comp
            (Ext.mk₀ ((pullCompIso φ₂ φ).inv.app (zOne (genP σ F)))) (add_zero _) =
          extPull (φ₂ ≫ φ) V (zOne (genP σ F)) (m + 1) y := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id]
    exact s1.trans (s2.trans s3)
  obtain ⟨w, hw⟩ := extPull_factor_gen σ F (φ₂ ≫ φ) σ'' V (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F) y u' hu'
    (ψ ≫ σ) hsq
  rw [genShiftEquiv_eq_lerayE, extPull_comp_ext, extPull_comp ψ σ V (zOne (genP σ F)) (m + 1) y, hw,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    (pullCompIso ψ σ).hom.naturality (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F),
    Functor.comp_map, ← Ext.mk₀_comp_mk₀]
  have h4 : (Ext.mk₀ ((oPull ψ).map ((oPull σ).map (cokernel.π (pushη σ (injη F)) ≫ genBZ σ F)))).comp
      ((lerayE σ F).mapExactFunctor (oPull ψ)) (zero_add 1) = 0 := by
    rw [← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp, piBZ_comp_lerayE σ F, Ext.mapExactFunctor_zero]
  refine comp_comp_eq_zero _ _ _ ?_ _
  rw [Ext.comp_assoc_of_second_deg_zero, h4, Ext.comp_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
