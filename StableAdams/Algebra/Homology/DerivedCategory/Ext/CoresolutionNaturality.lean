/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import StableAdams.Topology.Sheaves.Cohomology.AcyclicCoresolution
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sheaves.Cohomology.CoresolutionSourceNaturality

@[expose] public section

/-!
# Naturality of the acyclic-coresolution comparison across an exact functor

Let `Φ : C ⥤ D` be an exact additive functor of abelian categories with `Ext`. In `C` let `F ⟶ R^•` be a coresolution
that is `Ext(A, -)`-acyclic; in `D` let `F' ⟶ R'^•` be one that is `Ext(B, -)`-acyclic. Let `ε : B ⟶ Φ A`, let
`φ n : Φ Rⁿ ⟶ R'ⁿ` commute with the differentials, and let `ψ : Φ F ⟶ F'` satisfy `ψ ≫ η' = Φ η ≫ φ 0`. The
identifications `cohEquivExtSucc : H^{n+1}(Hom(A, R^•)) ≃+ Ext^{n+1}(A, F)` then intertwine
`a ↦ ε ≫ Φ a ≫ φ` on cocycles with the transfer `x ↦ ε^* ψ_* Φ(x)` on `Ext`.

Coefficient naturality is the case `Φ = 𝟭`, `ε = 𝟙`. The case needed for sheaf cohomology across a
continuous map `g` is `Φ = g^*`, `ε = (g^* ℤ_U ≅ ℤ_{g⁻¹U})⁻¹`.

* `zmapF`, `zmapF_ι`, `π_zmapF`, `sesMapF`: induced maps of cosyzygies and of the cosyzygy short exact sequences;
* `trans`: the transfer `Ext^q(A, Z^k) ⟶ Ext^q(B, Z'^k)`;
* `shiftOne_natural_fun`, `extShift_natural_fun`, `cocycMapF`, `cohMapF`, `cohSuccEquivExtOne_natural_fun`;
* **`cohEquivExtSucc_natural_fun`**.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

namespace CoResFun

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {R : CochainComplex C ℕ} {R' : CochainComplex D ℕ} {F : C} {F' : D}
  {η : F ⟶ R.X 0} {wη : η ≫ R.d 0 1 = 0} {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}

/-- The hypotheses of a coresolution `F ⟶ R^•`: `η` mono and exactness everywhere. -/
structure CoResHyp {E : Type*} [Category E] [Abelian E] (R : CochainComplex E ℕ) {F : E} (η : F ⟶ R.X 0)
    (wη : η ≫ R.d 0 1 = 0) : Prop where
  mono : Mono η
  exact₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact
  exact : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2)) (HomologicalComplex.d_comp_d _ _ _ _)).Exact

/-- A map of coresolutions across `Φ`: `φ n : Φ Rⁿ ⟶ R'ⁿ` commuting with `d`, covering `ψ : Φ F ⟶ F'`. -/
structure FunMap (Φ : C ⥤ D) (R : CochainComplex C ℕ) (R' : CochainComplex D ℕ) {F : C} {F' : D}
    (η : F ⟶ R.X 0) (η' : F' ⟶ R'.X 0) where
  φ : (n : ℕ) → Φ.obj (R.X n) ⟶ R'.X n
  hφ : ∀ n, Φ.map (R.d n (n + 1)) ≫ φ (n + 1) = φ n ≫ R'.d n (n + 1)
  ψ : Φ.obj F ⟶ F'
  hψ : ψ ≫ η' = Φ.map η ≫ φ 0

variable {Φ} (M : FunMap Φ R R' η η') (hR : CoResHyp R η wη)

/-- **The induced maps of cosyzygies** `Φ Zⁿ ⟶ Z'ⁿ`, with their compatibility with the inclusions. -/
def zmapS : (n : ℕ) →
    {g : Φ.obj (Zs R η wη n) ⟶ Zs R' η' wη' n // g ≫ ιs R' η' wη' n = Φ.map (ιs R η wη n) ≫ M.φ n}
  | 0 => ⟨M.ψ, M.hψ⟩
  | n + 1 =>
    have hS := (ses_shortExact hR.mono hR.exact₀ hR.exact n).map_of_exact Φ
    have : Epi ((ses R η wη n).map Φ).g := hS.epi_g
    have : Epi (Φ.map (πs R η wη n)) := this
    ⟨(CokernelCofork.IsColimit.desc' hS.exact.gIsCokernel (M.φ n ≫ πs R' η' wη' n) (by
      change Φ.map (ιs R η wη n) ≫ M.φ n ≫ πs R' η' wη' n = 0
      rw [← Category.assoc, ← (zmapS n).2, Category.assoc, (ses R' η' wη' n).zero, comp_zero])).1, by
      have hfac := (CokernelCofork.IsColimit.desc' hS.exact.gIsCokernel (M.φ n ≫ πs R' η' wη' n) (by
        change Φ.map (ιs R η wη n) ≫ M.φ n ≫ πs R' η' wη' n = 0
        rw [← Category.assoc, ← (zmapS n).2, Category.assoc, (ses R' η' wη' n).zero, comp_zero])).2
      apply (cancel_epi (Φ.map (πs R η wη n))).1
      rw [← Category.assoc]
      change (((ses R η wη n).map Φ).g ≫ _) ≫ _ = _
      erw [hfac]
      rw [Category.assoc, π_ι, ← M.hφ, ← Category.assoc, ← Φ.map_comp, π_ι]⟩

/-- The induced map `Φ Zⁿ ⟶ Z'ⁿ`. -/
abbrev zmapF (n : ℕ) : Φ.obj (Zs R η wη n) ⟶ Zs R' η' wη' n := (zmapS M hR n).1

lemma zmapF_ι (n : ℕ) : zmapF M hR n ≫ ιs R' η' wη' n = Φ.map (ιs R η wη n) ≫ M.φ n :=
  (zmapS M hR n).2

lemma π_zmapF (n : ℕ) :
    Φ.map (πs R η wη n) ≫ zmapF M hR (n + 1) = M.φ n ≫ πs R' η' wη' n := by
  have hS := (ses_shortExact hR.mono hR.exact₀ hR.exact n).map_of_exact Φ
  have : Epi ((ses R η wη n).map Φ).g := hS.epi_g
  exact (CokernelCofork.IsColimit.desc' hS.exact.gIsCokernel (M.φ n ≫ πs R' η' wη' n) _).2

/-- The induced map of cosyzygy short exact sequences `Φ(ses n) ⟶ ses' n`. -/
def sesMapF (n : ℕ) : (ses R η wη n).map Φ ⟶ ses R' η' wη' n where
  τ₁ := zmapF M hR n
  τ₂ := M.φ n
  τ₃ := zmapF M hR (n + 1)
  comm₁₂ := zmapF_ι M hR n
  comm₂₃ := (π_zmapF M hR n).symm

variable [HasExt.{w} C] [HasExt.{w'} D] (A : C) (B : D) (ε : B ⟶ Φ.obj A)

/-- **The transfer** `y ↦ ε^* (zmap)_* Φ(y)`. -/
def trans {k q : ℕ} (y : Ext A (Zs R η wη k) q) : Ext B (Zs R' η' wη' k) q :=
  (Ext.mk₀ ε).comp ((y.mapExactFunctor Φ).comp (Ext.mk₀ (zmapF M hR k)) (add_zero q))
    (zero_add q)

variable (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0)
  (hR' : CoResHyp R' η' wη')
  (hacyc' : ∀ p q, ∀ x : Ext B (R'.X p) (q + 1), x = 0)

lemma trans_extClass (k q : ℕ) (y : Ext A (Zs R η wη (k + 1)) q) :
    (trans M hR A B ε y).comp (ses_shortExact hR'.mono hR'.exact₀ hR'.exact k).extClass rfl =
      trans M hR A B ε (y.comp (ses_shortExact hR.mono hR.exact₀ hR.exact k).extClass rfl) := by
  have hnat := ((ses_shortExact hR.mono hR.exact₀ hR.exact k).map_of_exact Φ).extClass_naturality
    (ses_shortExact hR'.mono hR'.exact₀ hR'.exact k) (sesMapF M hR k)
  unfold trans
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc (Ext.mk₀ ε) _ _ (zero_add _) rfl (by omega),
    Ext.comp_assoc (y.mapExactFunctor Φ) _ _ (add_zero _) (zero_add 1) (by omega)]
  change _ = (Ext.mk₀ ε).comp (((y.mapExactFunctor Φ).comp _ rfl).comp
    (Ext.mk₀ (sesMapF M hR k).τ₁) (add_zero _)) (zero_add _)
  rw [Ext.comp_assoc (y.mapExactFunctor Φ) _ _ rfl (add_zero 1) (by omega), hnat]
  rfl

lemma shiftOne_natural_fun (k q : ℕ) (y : Ext A (Zs R η wη (k + 1)) (q + 1)) :
    shiftOne B hR'.mono hR'.exact₀ hR'.exact hacyc' k q (trans M hR A B ε y) =
      trans M hR A B ε (shiftOne A hR.mono hR.exact₀ hR.exact hacyc k q y) :=
  trans_extClass M hR A B ε hR' k (q + 1) y

lemma shiftOne_symm_natural_fun (k q : ℕ) (y : Ext A (Zs R η wη k) (q + 2)) :
    (shiftOne B hR'.mono hR'.exact₀ hR'.exact hacyc' k q).symm (trans M hR A B ε y) =
      trans M hR A B ε ((shiftOne A hR.mono hR.exact₀ hR.exact hacyc k q).symm y) := by
  apply (shiftOne B hR'.mono hR'.exact₀ hR'.exact hacyc' k q).injective
  rw [AddEquiv.apply_symm_apply, shiftOne_natural_fun M hR A B ε hacyc hR' hacyc',
    AddEquiv.apply_symm_apply]

/-- Transport along an equality of cosyzygy indices commutes with the transfer. -/
lemma cast_natural_fun {m n : ℕ} (h : m = n) (y : Ext A (Zs R η wη m) 1)
    (E : Ext A (Zs R η wη m) 1 ≃+ Ext A (Zs R η wη n) 1)
    (E' : Ext B (Zs R' η' wη' m) 1 ≃+ Ext B (Zs R' η' wη' n) 1)
    (hE : HEq E (AddEquiv.refl (Ext A (Zs R η wη m) 1))) (hE' : HEq E' (AddEquiv.refl (Ext B (Zs R' η' wη' m) 1))) :
    E' (trans M hR A B ε y) = trans M hR A B ε (E y) := by
  subst h; cases hE; cases hE'; rfl

lemma extShift_natural_fun : ∀ (n k : ℕ) (y : Ext A (Zs R η wη k) (n + 1)),
    extShift B hR'.mono hR'.exact₀ hR'.exact hacyc' n k (trans M hR A B ε y) =
      trans M hR A B ε (extShift A hR.mono hR.exact₀ hR.exact hacyc n k y)
  | 0, _, _ => rfl
  | n + 1, k, y => by
    change (_ : _ ≃+ _) ((extShift B hR'.mono hR'.exact₀ hR'.exact hacyc' n (k + 1))
        ((shiftOne B hR'.mono hR'.exact₀ hR'.exact hacyc' k n).symm (trans M hR A B ε y))) =
      trans M hR A B ε
        ((_ : _ ≃+ _) ((extShift A hR.mono hR.exact₀ hR.exact hacyc n (k + 1)) ((shiftOne A hR.mono hR.exact₀ hR.exact hacyc k n).symm y)))
    rw [shiftOne_symm_natural_fun M hR A B ε hacyc hR' hacyc',
      extShift_natural_fun n (k + 1)]
    exact cast_natural_fun M hR A B ε (m := k + 1 + n) (n := k + (n + 1)) (by omega) _ _ _
      (by simp; exact refl_heq (by omega)) (by simp; exact refl_heq (by omega))

/-- **The map of cocycles** `a ↦ ε ≫ Φ a ≫ φ`. -/
def cocycMapF (m : ℕ) : cocyc R A m →+ cocyc R' B m where
  toFun a := ⟨ε ≫ Φ.map a.1 ≫ M.φ m, by
    change (ε ≫ Φ.map a.1 ≫ M.φ m) ≫ R'.d m (m + 1) = 0
    have ha : a.1 ≫ R.d m (m + 1) = 0 := a.2
    rw [Category.assoc, Category.assoc, ← M.hφ, ← Category.assoc (Φ.map a.1), ← Φ.map_comp, ha,
      Φ.map_zero, zero_comp, comp_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **The induced map on the cohomology of `Hom(-, -)`.** -/
def cohMapF : (n : ℕ) → cohH R A n →+ cohH R' B n
  | 0 => cocycMapF M A B ε 0
  | n + 1 => QuotientAddGroup.map _ _ (cocycMapF M A B ε (n + 1)) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨ε ≫ Φ.map b ≫ M.φ n, ?_⟩
      change (ε ≫ Φ.map b ≫ M.φ n) ≫ R'.d n (n + 1) = ε ≫ Φ.map a ≫ M.φ (n + 1)
      change b ≫ R.d n (n + 1) = a at hb
      rw [Category.assoc, Category.assoc, ← M.hφ, ← Category.assoc (Φ.map b), ← Φ.map_comp, hb])

lemma cohSuccEquivExtOne_natural_fun (n : ℕ) (x : cohH R A (n + 1)) :
    cohSuccEquivExtOne B hR'.mono hR'.exact₀ hR'.exact hacyc' n (cohMapF M A B ε (n + 1) x) =
      trans M hR A B ε (cohSuccEquivExtOne A hR.mono hR.exact₀ hR.exact hacyc n x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    let ψa := (cocycEquiv A hR.mono hR.exact₀ hR.exact (n + 1)).symm a
    have hψa : ψa ≫ ιs R η wη (n + 1) = a.1 :=
      (cocycEquiv_apply A hR.mono hR.exact₀ hR.exact (n + 1) ψa).symm.trans (congrArg Subtype.val (AddEquiv.apply_symm_apply _ a))
    have hψ' : (cocycEquiv B hR'.mono hR'.exact₀ hR'.exact (n + 1)).symm (cocycMapF M A B ε (n + 1) a) =
        ε ≫ Φ.map ψa ≫ zmapF M hR (n + 1) := by
      apply (cocycEquiv B hR'.mono hR'.exact₀ hR'.exact (n + 1)).injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [cocycEquiv_apply, Category.assoc, Category.assoc, zmapF_ι, ← Category.assoc (Φ.map ψa),
        ← Φ.map_comp, hψa]
      rfl
    change δ₀ B hR'.mono hR'.exact₀ hR'.exact n ((cocycEquiv B hR'.mono hR'.exact₀ hR'.exact (n + 1)).symm (cocycMapF M A B ε (n + 1) a)) =
      trans M hR A B ε (δ₀ A hR.mono hR.exact₀ hR.exact n ψa)
    rw [hψ']
    change (Ext.mk₀ (ε ≫ Φ.map ψa ≫ zmapF M hR (n + 1))).comp
        (ses_shortExact hR'.mono hR'.exact₀ hR'.exact n).extClass (show 0 + 1 = 1 by omega) =
      trans M hR A B ε
        ((Ext.mk₀ ψa).comp (ses_shortExact hR.mono hR.exact₀ hR.exact n).extClass (show 0 + 1 = 1 by omega))
    rw [← trans_extClass M hR A B ε hR' n 0 (Ext.mk₀ ψa)]
    unfold trans
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

/-- **Naturality of `cohEquivExtSucc` across an exact functor.** -/
theorem cohEquivExtSucc_natural_fun (n : ℕ) (x : cohH R A (n + 1)) :
    cohEquivExtSucc B hR'.mono hR'.exact₀ hR'.exact hacyc' n (cohMapF M A B ε (n + 1) x) =
      (Ext.mk₀ ε).comp (((cohEquivExtSucc A hR.mono hR.exact₀ hR.exact hacyc n x).mapExactFunctor Φ).comp (Ext.mk₀ M.ψ)
        (add_zero _)) (zero_add _) := by
  change (extShift B hR'.mono hR'.exact₀ hR'.exact hacyc' n 0).symm ((_ : _ ≃+ _) (cohSuccEquivExtOne B hR'.mono hR'.exact₀ hR'.exact hacyc' n
      (cohMapF M A B ε (n + 1) x))) =
    trans M hR A B ε ((extShift A hR.mono hR.exact₀ hR.exact hacyc n 0).symm
      ((_ : _ ≃+ _) (cohSuccEquivExtOne A hR.mono hR.exact₀ hR.exact hacyc n x)))
  apply (extShift B hR'.mono hR'.exact₀ hR'.exact hacyc' n 0).injective
  rw [AddEquiv.apply_symm_apply, extShift_natural_fun M hR A B ε hacyc hR' hacyc',
    AddEquiv.apply_symm_apply,
    cohSuccEquivExtOne_natural_fun M hR A B ε hacyc hR' hacyc']
  refine cast_natural_fun M hR A B ε (m := n) (n := 0 + n) (by omega) _ _ _ ?_ ?_
  · simp
  · simp

end CoResFun

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
