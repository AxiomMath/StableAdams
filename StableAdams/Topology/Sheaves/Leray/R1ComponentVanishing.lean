/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.ShiftPullback
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Leray class in `Ext¹(σ^* Z¹, F)`

Let `σ : X ⟶ Y` and `F` be an abelian sheaf on `X`, with injective resolution `I^•`, and put
`Z¹ = ker(σ_* I¹ ⟶ σ_* I²)` and `B¹ = coker(σ_* F ⟶ σ_* I⁰)`.

* `lerayE`: the class `zPsi ∘ e ∈ Ext¹(σ^* Z¹, F)`, where `zPsi : σ^* Z¹ ⟶ Z¹_I` and `e` is the class of
  `0 ⟶ F ⟶ I⁰ ⟶ Z¹_I ⟶ 0`;
* `genShiftEquiv_eq_lerayE`: if `R^{≥2} σ_* F = 0` stalkwise, then `genShiftEquiv y = σ^* y ∘ lerayE` for
  `y ∈ Ext^{m+1}(ℤ_V, Z¹)`;
* `bPsiMap`: the morphism from `σ^*(0 ⟶ σ_* F ⟶ σ_* I⁰ ⟶ B¹ ⟶ 0)` to `0 ⟶ F ⟶ I⁰ ⟶ Z¹_I ⟶ 0` whose third
  map is `σ^* B¹ ⟶ σ^* Z¹ ⟶ Z¹_I`;
* `ext_eq_zero_of_isZero`, `comp_comp_eq_zero`, `extPull_comp_ext`: vanishing and composition rules for
  `Ext` classes.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution
  StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact StableAdams.EtaleHomotopyType.ConstructibleEffacement.AbelianSheafLerayShift

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma ext_eq_zero_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {A B : C} (hB : IsZero B) {n : ℕ}
    (x : Ext.{0} A B n) : x = 0 := by
  rw [← Ext.comp_mk₀_id x, show 𝟙 B = 0 from hB.eq_of_src _ _, Ext.mk₀_zero, Ext.comp_zero]

lemma comp_comp_eq_zero {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {A B Z T : C} {n c : ℕ}
    (α : Ext.{0} A B n) (β : Ext.{0} B Z 0) (γ : Ext.{0} Z T 1) (hβγ : β.comp γ (zero_add 1) = 0)
    (h : n + 1 = c) : (α.comp β (add_zero n)).comp γ h = 0 := by
  rw [Ext.comp_assoc_of_second_deg_zero, hβγ, Ext.comp_zero]

variable {X Y : TopCat.{0}} (σ : X ⟶ Y) (F : OSh X)

/-- `extPull` of a composite with an arbitrary class. -/
lemma extPull_comp_ext {X' : TopCat.{0}} (g : X' ⟶ X) (U : Opens X) {G H : OSh X} {a b : ℕ}
    (x : Ext.{0} (freeOpen U) G a) (z : Ext.{0} G H b) {c : ℕ} (h : a + b = c) :
    extPull g U H c (x.comp z h) = (extPull g U G a x).comp (z.mapExactFunctor (oPull g)) h := by
  rw [extPull_apply, extPull_apply, Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add a) h (by omega)).symm

/-- The morphism from `σ^*(0 ⟶ σ_* F ⟶ σ_* I⁰ ⟶ B¹ ⟶ 0)` to `0 ⟶ F ⟶ I⁰ ⟶ Z¹_I ⟶ 0`. -/
def bPsiMap : (TwoRow.ses₁ (genP σ F) (pushη σ (injη F))).map (oPull σ) ⟶
    ses (injRes F).cocomplex (injη F) (injη_d F) 0 where
  τ₁ := (oAdj σ).counit.app F
  τ₂ := (oAdj σ).counit.app ((injRes F).cocomplex.X 0)
  τ₃ := (oPull σ).map (genBZ σ F) ≫ zPsi σ F
  comm₁₂ := ((oAdj σ).counit.naturality (injη F)).symm
  comm₂₃ := by
    have := mono_ιs (mono_injη F) (injη_exact F) (injRes_exact F) 1
    apply (cancel_mono (ιs (injRes F).cocomplex (injη F) (injη_d F) 1)).1
    change (oAdj σ).counit.app _ ≫ πs (injRes F).cocomplex (injη F) (injη_d F) 0 ≫ ιs _ _ _ 1 =
      ((oPull σ).map (cokernel.π (pushη σ (injη F))) ≫ (oPull σ).map (genBZ σ F) ≫ zPsi σ F) ≫ ιs _ _ _ 1
    rw [π_ι, Category.assoc, Category.assoc, zPsi_ι, ← Category.assoc ((oPull σ).map (genBZ σ F)),
      ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
    have hb : cokernel.π (pushη σ (injη F)) ≫ genBZ σ F ≫ zOneIncl (genP σ F) = (genP σ F).d 0 1 := by
      change cokernel.π (pushη σ (injη F)) ≫ TwoRow.bToZ _ _ _ ≫ kernel.ι _ = _
      rw [TwoRow.bToZ_ι, cokernel.π_desc]
    rw [hb, show (genP σ F).d 0 1 = (pushF σ).map ((injRes F).cocomplex.d 0 1) from pushCx_d _ _ 0]
    exact ((oAdj σ).counit.naturality ((injRes F).cocomplex.d 0 1)).symm

/-- **The fixed Leray class** `zPsi ∘ e ∈ Ext¹(σ^* Z¹, F)`. -/
abbrev lerayE : Ext.{0} ((oPull σ).obj (zOne (genP σ F))) F 1 :=
  (Ext.mk₀ (zPsi σ F)).comp (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).extClass (zero_add 1)

/-- `genShiftEquiv y = σ^* y ∘ lerayE`. -/
lemma genShiftEquiv_eq_lerayE (hR : ∀ n, ExtLocVanish σ F (n + 1)) (V : Opens Y) (m : ℕ)
    (y : Ext.{0} (freeOpen V) (zOne (genP σ F)) (m + 1)) :
    genShiftEquiv σ F hR V m y = (extPull σ V (zOne (genP σ F)) (m + 1) y).comp (lerayE σ F) rfl :=
  (genShiftEquiv_eq_pull σ F hR V m y).trans (Ext.comp_assoc_of_second_deg_zero _ _ _ _)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
