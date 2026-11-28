module

public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IntegralComparison
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bockstein: mod-`ℓ` acyclicity gives `ℓ`-bijectivity on integral homology

* `shortExact_coeffMap`: a short exact sequence of coefficients `0 → K₁ → K₂ → K₃ → 0` in
  `ModuleCat S` gives a short exact sequence of simplicial chain complexes
  `0 → C(X; K₁) → C(X; K₂) → C(X; K₃) → 0` (coproducts are exact in `ModuleCat`, AB4);
* `bijective_smul_homology_of_modl`: if `H_q(X; ℤ/ℓ) = 0` for `q = n, n + 1`, then `ℓ •` is
  bijective on `H_n(X; ℤ)` (coefficients `ULift ℤ`; the Bockstein sequence of
  `0 → ℤ →ℓ ℤ → ℤ/ℓ → 0`).
-/

open CategoryTheory Limits AlgebraicTopology Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

section Coproducts

variable {S : Type u} [Ring S] (J : Type u)

/-- The functor `K ↦ ∐_J K`, as `const ⋙ colim`. -/
abbrev sigmaFun : ModuleCat.{u} S ⥤ ModuleCat.{u} S :=
  Functor.const (Discrete J) ⋙ colim

instance : PreservesFiniteLimits (sigmaFun (S := S) J) := comp_preservesFiniteLimits _ _
instance : PreservesFiniteColimits (sigmaFun (S := S) J) := comp_preservesFiniteColimits _ _

/-- `colim (const K) ≅ ∐_J K`. -/
def sigmaFunIso (K : ModuleCat.{u} S) : (sigmaFun J).obj K ≅ ∐ fun _ : J => K :=
  HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)

@[reassoc (attr := simp)]
lemma ι_sigmaFunIso_hom (K : ModuleCat.{u} S) (j : J) :
    colimit.ι ((Functor.const (Discrete J)).obj K) ⟨j⟩ ≫ (sigmaFunIso J K).hom =
      Sigma.ι (fun _ : J => K) j := by
  rw [sigmaFunIso, HasColimit.isoOfNatIso_ι_hom]
  simp only [Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp]

lemma sigmaFunIso_naturality {K L : ModuleCat.{u} S} (φ : K ⟶ L) :
    (sigmaFun J).map φ ≫ (sigmaFunIso J L).hom =
      (sigmaFunIso J K).hom ≫ Limits.Sigma.map fun _ => φ := by
  apply colimit.hom_ext
  intro ⟨j⟩
  simp [sigmaFun]

variable {T : ShortComplex (ModuleCat.{u} S)}

/-- Coproducts of short exact sequences are short exact. -/
lemma shortExact_sigma (hT : T.ShortExact) :
    (ShortComplex.mk (Limits.Sigma.map fun _ : J => T.f) (Limits.Sigma.map fun _ : J => T.g)
      (by apply Limits.Sigma.hom_ext; intro j; simp)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (hT.map_of_exact (sigmaFun J))
  exact ShortComplex.isoMk (sigmaFunIso J _) (sigmaFunIso J _) (sigmaFunIso J _)
    (sigmaFunIso_naturality J _).symm (sigmaFunIso_naturality J _).symm

/-- Applying `C(X; -)` to a short exact sequence of coefficients. -/
lemma shortExact_coeffMap (hT : T.ShortExact) (X : SSet.{u}) :
    (ShortComplex.mk (IntegralCoeff.coeffMap T.f X) (IntegralCoeff.coeffMap T.g X)
      (by rw [IntegralCoeff.coeffMap, IntegralCoeff.coeffMap, ← NatTrans.comp_app,
        ← Functor.map_comp, T.zero, Functor.map_zero, NatTrans.app_zero])).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.shortExact_of_iso ?_ (shortExact_sigma (X _⦋n⦌) hT)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · apply SSet.chainComplex_hom_ext
    intro x
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    erw [IntegralCoeff.ι_coeffMap_f]
  · apply SSet.chainComplex_hom_ext
    intro x
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    erw [IntegralCoeff.ι_coeffMap_f]

end Coproducts

section Bockstein

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Integral coefficients `ULift ℤ` as a module over themselves. -/
abbrev Zl : ModuleCat.{u} (ULift.{u} ℤ) := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)

/-- Reduction `ULift ℤ → ULift (ZMod ℓ)`. -/
def redHom : ULift.{u} ℤ →+* ULift.{u} (ZMod ℓ) :=
  ULift.ringEquiv.symm.toRingHom.comp ((Int.castRingHom (ZMod ℓ)).comp ULift.ringEquiv.toRingHom)

@[simp] lemma redHom_down (k : ULift.{u} ℤ) : (redHom ℓ k).down = (k.down : ZMod ℓ) := rfl

/-- Restriction of scalars along the reduction. -/
abbrev resℓ : ModuleCat.{u} (ULift.{u} (ZMod ℓ)) ⥤ ModuleCat.{u} (ULift.{u} ℤ) :=
  ModuleCat.restrictScalars.{u} (redHom ℓ)

/-- The coefficient module `ℤ/ℓ` over `ULift ℤ`. -/
abbrev Fl : ModuleCat.{u} (ULift.{u} ℤ) := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} (ZMod ℓ))

lemma smul_Fl (r : ULift.{u} ℤ) (m : ULift.{u} (ZMod ℓ)) : r • m = ULift.up ((r.down : ZMod ℓ) * m.down) := by
  apply ULift.ext
  change r.down • m.down = _
  rw [zsmul_eq_mul]

/-- The restricted ring `ULift (ZMod ℓ)` is the coefficient module `ℤ/ℓ` (linear form). -/
def resEquiv : (resℓ.{u} ℓ).obj (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ))) ≃ₗ[ULift.{u} ℤ]
    Fl.{u} ℓ where
  toFun m := (m : ULift.{u} (ZMod ℓ))
  invFun m := m
  map_add' _ _ := rfl
  map_smul' r m := (smul_Fl ℓ r m).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restricted ring `ULift (ZMod ℓ)` is the coefficient module `ℤ/ℓ`. -/
def resIso : (resℓ.{u} ℓ).obj (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ))) ≅ Fl.{u} ℓ :=
  (resEquiv ℓ).toModuleIso

/-- The reduction map `ℤ → ℤ/ℓ` of coefficient modules. -/
def redMap : Zl.{u} ⟶ Fl.{u} ℓ :=
  ModuleCat.ofHom
    { toFun := fun k => ULift.up (k.down : ZMod ℓ)
      map_add' := fun a b => by apply ULift.ext; simp
      map_smul' := fun r k => by
        rw [smul_Fl]
        apply ULift.ext
        simp }

lemma redMap_apply (k : ULift.{u} ℤ) : (redMap ℓ).hom k = ULift.up (k.down : ZMod ℓ) := rfl

omit [Fact ℓ.Prime] in
lemma nsmul_id_apply (k : ULift.{u} ℤ) : (((ℓ : ℕ) • 𝟙 Zl.{u}) : Zl.{u} ⟶ Zl.{u}).hom k =
    ULift.up ((ℓ : ℤ) * k.down) := by
  apply ULift.ext
  simp

/-- The Bockstein coefficient sequence `0 → ℤ →ℓ ℤ → ℤ/ℓ → 0`. -/
def bockSC : ShortComplex (ModuleCat.{u} (ULift.{u} ℤ)) :=
  ShortComplex.mk ((ℓ : ℕ) • 𝟙 Zl.{u}) (redMap ℓ) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, nsmul_id_apply, redMap_apply]
    apply ULift.ext
    simp)

lemma bockSC_f_apply (k : ULift.{u} ℤ) : (bockSC.{u} ℓ).f.hom k = ULift.up ((ℓ : ℤ) * k.down) :=
  nsmul_id_apply ℓ k

lemma bockSC_g_apply (k : ULift.{u} ℤ) : (bockSC.{u} ℓ).g.hom k = ULift.up (k.down : ZMod ℓ) := rfl

lemma bockSC_shortExact : (bockSC.{u} ℓ).ShortExact := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro k hk
    have hk' : ((k.down : ℤ) : ZMod ℓ) = 0 := congrArg ULift.down hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk'
    obtain ⟨m, hm⟩ := hk'
    refine ⟨ULift.up m, ?_⟩
    rw [bockSC_f_apply]
    exact ULift.ext hm.symm
  · rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have hab' : (bockSC.{u} ℓ).f.hom a = (bockSC.{u} ℓ).f.hom b := hab
    erw [bockSC_f_apply, bockSC_f_apply] at hab'
    replace hab := hab' 
    exact ULift.ext (mul_left_cancel₀ hℓ (congrArg ULift.down hab))
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.down
    exact ⟨ULift.up k, ULift.ext hk⟩

/-- Restriction of scalars preserves vanishing homology. -/
lemma isZero_homology_res {K : ChainComplex (ModuleCat.{u} (ULift.{u} (ZMod ℓ))) ℕ} (n : ℕ)
    (h : IsZero (K.homology n)) :
    IsZero ((((resℓ.{u} ℓ).mapHomologicalComplex _).obj K).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  exact h.map (resℓ.{u} ℓ)

/-- The two adjacent mod-prime homology groups control injectivity and surjectivity separately. -/
theorem smul_homology_of_modl (X : SSet.{u}) (n : ℕ) :
    (IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology (n + 1)) → Function.Injective (fun x : (X.chainComplex Zl.{u}).homology n => (ℓ : ℕ) • x)) ∧
    (IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology n) → Function.Surjective (fun x : (X.chainComplex Zl.{u}).homology n => (ℓ : ℕ) • x)) := by
  have hS := shortExact_coeffMap (bockSC_shortExact.{u} ℓ) X
  have e : X.chainComplex (Fl.{u} ℓ) ≅ ((resℓ.{u} ℓ).mapHomologicalComplex _).obj
      (X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))) :=
    (IntegralCoeff.absIso (resℓ.{u} ℓ) (resIso.{u} ℓ) X).symm
  have z : ∀ m, IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology m) →
      IsZero ((X.chainComplex (Fl.{u} ℓ)).homology m) := fun m h =>
    (isZero_homology_res ℓ m h).of_iso ((HomologicalComplex.homologyFunctor _ _ m).mapIso e)
  have hf : HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) n =
      (ℓ : ℕ) • 𝟙 _ := by
    simp only [bockSC, IntegralCoeff.coeffMap, Functor.map_nsmul, CategoryTheory.Functor.map_id,
      NatTrans.app_nsmul, NatTrans.id_app]
    exact ((HomologicalComplex.homologyFunctor _ _ n).map_nsmul (f := 𝟙 _) (n := ℓ)).trans
      (by rw [CategoryTheory.Functor.map_id]; rfl)
  have hfun : ⇑(((ℓ : ℕ) • 𝟙 ((X.chainComplex Zl.{u}).homology n)) :
      (X.chainComplex Zl.{u}).homology n ⟶ _).hom = fun x => (ℓ : ℕ) • x := by
    ext x
    simp
  constructor
  · intro h1
    have hmono := (hS.homology_exact₁ (n + 1) n (by simp)).mono_g ((z _ h1).eq_of_src _ _)
    dsimp only at hmono
    rw [hf] at hmono
    rw [← hfun]
    exact (ModuleCat.mono_iff_injective _).1 hmono
  · intro h0
    have hepi := (hS.homology_exact₂ n).epi_f ((z _ h0).eq_of_tgt _ _)
    dsimp only at hepi
    rw [hf] at hepi
    rw [← hfun]
    exact (ModuleCat.epi_iff_surjective _).1 hepi

/-- **Bockstein.** If `H_n(X; ℤ/ℓ) = 0` and `H_{n+1}(X; ℤ/ℓ) = 0`, then `ℓ •` is bijective on
`H_n(X; ℤ)`. -/
theorem bijective_smul_homology_of_modl (X : SSet.{u}) (n : ℕ)
    (h0 : IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology n))
    (h1 : IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology
      (n + 1))) :
    Function.Bijective (fun x : (X.chainComplex Zl.{u}).homology n => (ℓ : ℕ) • x) :=
  ⟨(smul_homology_of_modl ℓ X n).1 h1, (smul_homology_of_modl ℓ X n).2 h0⟩

end Bockstein

end StableAdams.ArithmeticFractureSquare.SerreLocal
