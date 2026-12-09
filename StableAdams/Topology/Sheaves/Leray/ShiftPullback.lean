/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Algebra.Homology.DerivedCategory.Ext.CoresolutionShift
public import StableAdams.Topology.Sheaves.Leray.ShiftAbelianSheafDuplicate
public import StableAdams.Topology.Sheaves.Cohomology.Pullback
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Leray shift is a pullback followed by a fixed class

Let `σ : X ⟶ Y` and let `F` be an abelian sheaf on `X` with `R^{≥2} σ_* F = 0` stalkwise. Write `I^•` for its
injective resolution, `P = σ_* I^•` and `Z¹ = ker(P¹ ⟶ P²)`. The two-row Leray shift is `genShiftEquiv : Ext^{m+1}(ℤ_V, Z¹) ≃+ Ext^{m+2}(ℤ_{σ⁻¹V}, F)`.

* `counitφ`: the counits `σ^* σ_* I^{n+1} ⟶ I^{n+1}`, commuting with the differentials (`counitφ_comm`);
* `zPsi : σ^* Z¹ ⟶ Z¹_I` into the first cosyzygy `Z¹_I = coker(F ⟶ I⁰)` of `I^•`;
* `cohEquivSecH_cohMapGS`: on sections, the map `cohMapGS` (for `σ^*`, the counits and
  `ℤ_{σ⁻¹V} ≅ σ^* ℤ_V`) is the identity `P^{m+2}(V) = I^{m+2}(σ⁻¹V)`. This is how `genShiftEquiv` is defined;
* **`genShiftEquiv_eq_pull`**: `genShiftEquiv y = (σ^* y ∘ zPsi) ∘ e`, where `σ^* y = extPull σ V Z¹ (m + 1) y` and
  `e ∈ Ext¹(Z¹_I, F)` is the class of `0 ⟶ F ⟶ I⁰ ⟶ Z¹_I ⟶ 0`.

So every class of degree `m + 2` on `σ⁻¹V` is obtained from a class on the base by pullback along `σ` and
composition with one class `zPsi ∘ e ∈ Ext¹(σ^* Z¹, F)` on the total space that does not depend on `V` or `m`.
Pullbacks along any further map `X' ⟶ X` can then be computed from pullbacks on the base.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution
  StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact StableAdams.EtaleHomotopyType.ConstructibleEffacement.AbelianSheafLerayShift

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma concHCongr_mk' {A : ℕ → Type} [∀ m, AddCommGroup (A m)] {d d' : ∀ m, A m →+ A (m + 1)} (h : d = d')
    (n : ℕ) (s : A (n + 1)) (hs : d (n + 1) s = 0) :
    concHCongr h (n + 1) (QuotientAddGroup.mk ⟨s, hs⟩) = QuotientAddGroup.mk ⟨s, by subst h; exact hs⟩ := by
  subst h; rfl

section gen

variable {Y : TopCat.{0}}

lemma cohEquivSecH_mk (R : CochainComplex (OSh Y) ℕ) (U : Opens Y) (n : ℕ) (a : cocyc R (freeOpen U) (n + 1)) :
    cohEquivSecH R U (n + 1) (QuotientAddGroup.mk a) = QuotientAddGroup.mk (cocycSecEquiv R U (n + 1) a) := rfl

lemma secHShiftEquiv_mk (P : CochainComplex (OSh Y) ℕ) (V : Opens Y) (m : ℕ)
    (z : secCocyc (shiftCx P) V (m + 1)) :
    secHShiftEquiv P V m (QuotientAddGroup.mk z) = QuotientAddGroup.mk ⟨z.1, by
      have h := z.2
      change ((P.d (m + 2) (m + 2 + 1)).hom.app (Opposite.op V)).hom z.1 = 0
      change (((shiftCx P).d (m + 1) (m + 1 + 1)).hom.app (Opposite.op V)).hom z.1 = 0 at h
      rw [shiftCx_d] at h
      exact h⟩ := by
  obtain ⟨s, hs⟩ := z
  exact concHCongr_mk' (A := fun n => (P.X (n + 1)).obj.obj (op V))
    (d := fun n => (((shiftCx P).d n (n + 1)).hom.app (op V)).hom)
    (d' := fun n => ((P.d (n + 1) (n + 2)).hom.app (op V)).hom) _ m s hs

lemma secHPushEquiv_mk {X : TopCat.{0}} (f : X ⟶ Y) (R : CochainComplex (OSh X) ℕ) (V : Opens Y) (m : ℕ)
    (z : secCocyc (pushCx f R) V (m + 1)) :
    secHPushEquiv f R V (m + 1) (QuotientAddGroup.mk z) = QuotientAddGroup.mk ⟨z.1, by
      have h := z.2
      change (((R.d (m + 1) (m + 1 + 1)).hom.app (Opposite.op ((Opens.map f).obj V)))).hom z.1 = 0
      change (((pushCx f R).d (m + 1) (m + 1 + 1)).hom.app (Opposite.op V)).hom z.1 = 0 at h
      rw [pushCx_d] at h
      exact h⟩ := by
  obtain ⟨s, hs⟩ := z
  exact concHCongr_mk' (A := fun m => (R.X m).obj.obj (op ((Opens.map f).obj V)))
    (d := fun m => (((pushCx f R).d m (m + 1)).hom.app (op V)).hom)
    (d' := fun m => (((R.d m (m + 1)).hom.app (op ((Opens.map f).obj V)))).hom) _ m s hs

end gen

variable {X Y : TopCat.{0}} (σ : X ⟶ Y) (F : OSh X)

/-- The counits `σ^* σ_* I^{n+1} ⟶ I^{n+1}`. -/
abbrev counitφ (n : ℕ) : (oPull σ).obj ((shiftCx (genP σ F)).X n) ⟶ (injRes F).cocomplex.X (n + 1) :=
  (oAdj σ).counit.app ((injRes F).cocomplex.X (n + 1))

lemma counitφ_comm (n : ℕ) : (oPull σ).map ((shiftCx (genP σ F)).d n (n + 1)) ≫ counitφ σ F (n + 1) =
    counitφ σ F n ≫ (injRes F).cocomplex.d (n + 1) (n + 2) := by
  rw [shiftCx_d, pushCx_d]
  exact (oAdj σ).counit.naturality _

lemma zPsi_aux : (oPull σ).map (zOneIncl (genP σ F)) ≫ counitφ σ F 0 ≫ (injRes F).cocomplex.d 1 2 = 0 := by
  have h := counitφ_comm σ F 0
  rw [← h, ← Category.assoc, ← Functor.map_comp, zOneIncl_d, Functor.map_zero, zero_comp]

/-- `σ^* Z¹ ⟶ Z¹_I`, the lift of the counit through the first cosyzygy of `I^•`. -/
def zPsi : (oPull σ).obj (zOne (genP σ F)) ⟶ Zs (injRes F).cocomplex (injη F) (injη_d F) 1 :=
  have := mono_ιs (mono_injη F) (injη_exact F) (injRes_exact F) 1
  (KernelFork.IsLimit.lift' (exact_stage (injη_exact F) (injRes_exact F) 1).fIsKernel
    ((oPull σ).map (zOneIncl (genP σ F)) ≫ counitφ σ F 0) (by
      rw [Category.assoc]; exact zPsi_aux σ F)).1

lemma zPsi_ι : zPsi σ F ≫ ιs (injRes F).cocomplex (injη F) (injη_d F) 1 =
    (oPull σ).map (zOneIncl (genP σ F)) ≫ counitφ σ F 0 :=
  (KernelFork.IsLimit.lift' _ _ _).2

/-- The sections of `σ^* a ≫ ε` over `σ⁻¹V` are those of `a` over `V`. -/
lemma secEquiv_counit (V : Opens Y) (n : ℕ) (a : freeOpen V ⟶ (shiftCx (genP σ F)).X n) :
    secEquiv ((Opens.map σ).obj V) ((injRes F).cocomplex.X (n + 1))
        ((freePullOpenIso σ V).inv ≫ (oPull σ).map a ≫ counitφ σ F n) =
      secEquiv V ((shiftCx (genP σ F)).X n) a := by
  rw [freePullOpenIso_inv_comp, secEquiv_freePullOpenEquiv]
  congr 1
  have h : (oPull σ).map a ≫ counitφ σ F n =
      ((oAdj σ).homEquiv (freeOpen V) ((injRes F).cocomplex.X (n + 1))).symm a :=
    ((oAdj σ).homEquiv_counit _ _ a).symm
  rw [h]
  exact Equiv.apply_symm_apply _ _

/-- **On sections, `cohMapGS` for `σ^*` and the counits is the identity `P^{m+2}(V) = I^{m+2}(σ⁻¹V)`.** -/
lemma cohEquivSecH_cohMapGS (V : Opens Y) (m : ℕ) (x : cohH (shiftCx (genP σ F)) (freeOpen V) (m + 1)) :
    secHPushEquiv σ (injRes F).cocomplex V (m + 2) (secHShiftEquiv (genP σ F) V m
        (cohEquivSecH (shiftCx (genP σ F)) V (m + 1) x)) =
      cohEquivSecH (injRes F).cocomplex ((Opens.map σ).obj V) (m + 2)
        (cohMapGS (oPull σ) (counitφ σ F) (counitφ_comm σ F) (freeOpen V) (freeOpen ((Opens.map σ).obj V))
          (freePullOpenIso σ V).inv m x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    have e1 := secEquiv_counit σ F V (m + 1) a.1
    rw [cohEquivSecH_mk, secHShiftEquiv_mk, secHPushEquiv_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext e1.symm)

lemma hexY (hR : ∀ n, ExtLocVanish σ F (n + 1)) (n : ℕ) :
    (ShortComplex.mk ((shiftCx (genP σ F)).d n (n + 1)) ((shiftCx (genP σ F)).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact :=
  shiftCx_exact (genP σ F) (fun n => pushCx_exact_of_extLocVanish σ (injη F) (injη_d F) (mono_injη F)
    (injη_exact F) (injRes_exact F) (injRes_flasque F) (n + 1) (hR n)) n

lemma hflY (p : ℕ) : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) ((shiftCx (genP σ F)).X p) :=
  isFlasque_pushCx σ (injRes_flasque F) (p + 1)

/-- The base side of the Leray shift: `H^{m+1}` of sections of `(σ_* I^•)^{•+1}` is `Ext^{m+1}(ℤ_V, Z¹)`. -/
abbrev eY (hR : ∀ n, ExtLocVanish σ F (n + 1)) (V : Opens Y) (m : ℕ) :=
  flasqueCohEquivExtSucc (shiftCx (genP σ F)) (zOneIncl _) (zOneIncl_d _) (mono_zOneIncl _)
    (zOneIncl_exact _) (hexY σ F hR) (hflY σ F) V m

/-- The total-space side: `H^{m+2}` of sections of `I^•` over `σ⁻¹V` is `Ext^{m+2}(ℤ_{σ⁻¹V}, F)`. -/
abbrev eX (V : Opens Y) (m : ℕ) :=
  flasqueCohEquivExtSucc (injRes F).cocomplex (injη F) (injη_d F) (mono_injη F) (injη_exact F)
    (injRes_exact F) (injRes_flasque F) ((Opens.map σ).obj V) (m + 1)

private lemma equiv_chain_apply {A B C D E G : Type*}
    (g : A ≃ G) (e₁ : B ≃ A) (e₂ : B ≃ C) (e₃ : C ≃ D) (e₄ : D ≃ E) (e₅ : G ≃ E)
    (hg : g = e₁.symm.trans (e₂.trans (e₃.trans (e₄.trans e₅.symm)))) (x : B) :
    g (e₁ x) = e₅.symm (e₄ (e₃ (e₂ x))) := by
  subst hg
  simp

attribute [local irreducible] Equiv.trans Equiv.symm in
private lemma genShiftEquiv_toEquiv (hR : ∀ n, ExtLocVanish σ F (n + 1)) (V : Opens Y) (m : ℕ) :
    (genShiftEquiv σ F hR V m).toEquiv = (eY σ F hR V m).toEquiv.symm.trans
      ((cohEquivSecH (shiftCx (genP σ F)) V (m + 1)).toEquiv.trans
        ((secHShiftEquiv (genP σ F) V m).toEquiv.trans
          ((secHPushEquiv σ (injRes F).cocomplex V (m + 2)).toEquiv.trans
            (extSecEquiv (injRes_flasque F) (injη F) (injη_d F) (mono_injη F) (injη_exact F)
              (injRes_exact F) ((Opens.map σ).obj V) (m + 1)).toEquiv.symm))) :=
  rfl

lemma genShiftEquiv_eY (hR : ∀ n, ExtLocVanish σ F (n + 1)) (V : Opens Y) (m : ℕ)
    (x : cohH (shiftCx (genP σ F)) (freeOpen V) (m + 1)) :
    genShiftEquiv σ F hR V m (eY σ F hR V m x) = (extSecEquiv (injRes_flasque F) (injη F) (injη_d F)
      (mono_injη F) (injη_exact F) (injRes_exact F) ((Opens.map σ).obj V) (m + 1)).symm
        (secHPushEquiv σ (injRes F).cocomplex V (m + 2) (secHShiftEquiv (genP σ F) V m
          (cohEquivSecH (shiftCx (genP σ F)) V (m + 1) x))) := by
  exact equiv_chain_apply _ _ _ _ _ _ (genShiftEquiv_toEquiv σ F hR V m) x

private lemma equiv_symm_trans_apply {B E G : Type*} (t : G ≃ E) (f : B ≃ G) (c : B ≃ E)
    (ht : t = f.symm.trans c) (z : B) : t.symm (c z) = f z := by
  subst ht
  simp

attribute [local irreducible] Equiv.trans Equiv.symm in
private lemma extSecEquiv_toEquiv (V : Opens Y) (m : ℕ) :
    (extSecEquiv (injRes_flasque F) (injη F) (injη_d F) (mono_injη F) (injη_exact F) (injRes_exact F)
        ((Opens.map σ).obj V) (m + 1)).toEquiv =
      (eX σ F V m).toEquiv.symm.trans (cohEquivSecH (injRes F).cocomplex ((Opens.map σ).obj V) (m + 2)).toEquiv :=
  rfl

/-- **The Leray shift is pullback along `σ` followed by a fixed class**:
`genShiftEquiv y = (σ^* y ∘ zPsi) ∘ e`, with `e` the class of `0 ⟶ F ⟶ I⁰ ⟶ Z¹_I ⟶ 0`. -/
theorem genShiftEquiv_eq_pull (hR : ∀ n, ExtLocVanish σ F (n + 1)) (V : Opens Y) (m : ℕ)
    (y : Ext.{0} (freeOpen V) (zOne (genP σ F)) (m + 1)) :
    genShiftEquiv σ F hR V m y =
      ((extPull σ V (zOne (genP σ F)) (m + 1) y).comp (Ext.mk₀ (zPsi σ F)) (add_zero _)).comp
        (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).extClass
        (show m + 1 + 1 = m + 2 from rfl) := by
  have hacycY : ∀ p q, ∀ x : Ext.{0} (freeOpen V) ((shiftCx (genP σ F)).X p) (q + 1), x = 0 :=
    fun p q x => by have := hflY σ F p; exact ext_succ_eq_zero_of_isFlasque V q _ x
  have hacycX : ∀ p q, ∀ x : Ext.{0} (freeOpen ((Opens.map σ).obj V)) ((injRes F).cocomplex.X p) (q + 1), x = 0 :=
    fun p q x => by have := injRes_flasque F p; exact ext_succ_eq_zero_of_isFlasque _ q _ x
  obtain ⟨x, rfl⟩ : ∃ x, eY σ F hR V m x = y := ⟨_, AddEquiv.apply_symm_apply (eY σ F hR V m) y⟩
  have h1 := cohEquivExtSucc_natural_exact_shift (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (oPull σ) (counitφ σ F) (counitφ_comm σ F) (zPsi σ F)
    (zPsi_ι σ F) (mono_zOneIncl _) (zOneIncl_exact _) (hexY σ F hR) (freeOpen V)
    (freeOpen ((Opens.map σ).obj V)) (freePullOpenIso σ V).inv hacycY (mono_injη F) (injη_exact F)
    (injRes_exact F) hacycX m x
  have hY : (cohEquivExtSucc (freeOpen V) (mono_zOneIncl _) (zOneIncl_exact _) (hexY σ F hR) hacycY m).toEquiv =
      (eY σ F hR V m).toEquiv := rfl
  have hYx : cohEquivExtSucc (freeOpen V) (mono_zOneIncl _) (zOneIncl_exact _) (hexY σ F hR) hacycY m x =
      eY σ F hR V m x := congrArg (fun e : _ ≃ _ => e x) hY
  have h3 : extPull σ V (zOne (genP σ F)) (m + 1) (eY σ F hR V m x) =
      tr (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
        (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (oPull σ) (freeOpen V)
        (freeOpen ((Opens.map σ).obj V)) (freePullOpenIso σ V).inv (eY σ F hR V m x) :=
    extPull_apply σ V (zOne (genP σ F)) (m + 1) (eY σ F hR V m x)
  have h4 := (congrArg (fun w => tr (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (oPull σ) (freeOpen V) (freeOpen ((Opens.map σ).obj V))
    (freePullOpenIso σ V).inv w) hYx).trans h3.symm
  have hX : (eX σ F V m).toEquiv = (cohEquivExtSucc (freeOpen ((Opens.map σ).obj V)) (mono_injη F) (injη_exact F)
      (injRes_exact F) hacycX (m + 1)).toEquiv := rfl
  have hZ := h1.trans (congrArg (fun t => (t.comp (Ext.mk₀ (zPsi σ F)) (add_zero _)).comp
    (ses_shortExact (mono_injη F) (injη_exact F) (injRes_exact F) 0).extClass
      (show m + 1 + 1 = m + 2 from rfl)) h4)
  exact (genShiftEquiv_eY σ F hR V m x).trans ((congrArg _ (cohEquivSecH_cohMapGS σ F V m x)).trans
    ((equiv_symm_trans_apply _ _ _ (extSecEquiv_toEquiv σ F V m) _).trans
      ((congrArg (fun e : _ ≃ _ => e _) hX).trans hZ)))

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
