module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductGenerators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.SmashFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerFreeSphere
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.FreeModuleGenerator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerGeneratorValue
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `λ_n ∧ F_aS⁰ ≅ λ_{n+a}` and the stable pushout-product axiom for `J`, `J_p`

* `freeTensor_module_ext`: module maps out of `𝕊 ⊙ (F_bB ⊙ F_cK)` are determined on the generator pair;
* `lam_whisker_step2`, **`lam_whisker`**: `λ_n ▷ F_aS⁰ ≫ (F_nS⁰ ∧ F_aS⁰ ≅ F_{n+a}S⁰) =
  (F_{n+1}C ∧ F_aS⁰ ≅ F_{n+a+1}C) ≫ λ_{n+a}`;
* **`cLamWhiskerIso`**: `c_n ∧ F_aS⁰ ≅ c_{n+a}` as arrows;
* **`pp_gen_IJc`**: `I □ (c_n □ (∂Δ[m]₊ → Δ[m]₊))` lifts against every `J`-injective map;
* **`pp_llp_genJ`, `pp_llp_genJp`** (and `_left`): a projective cofibration smashed with a `J`-
  (resp. `J_p`-)cofibration, on either side, is a `J`- (resp. `J_p`-)cofibration.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  ModLim RelSmash GCyl MonoidalCategory.Arrow
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

/-- **Module maps out of `𝕊 ⊙ (F_bB ⊙ F_cK)` are determined on the pair of free generators.** -/
theorem freeTensor_module_ext (b c : ℕ) (B K : PointedSSet.{0}) {M : SymmetricSpectrum}
    (f g : freeModule 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ⟶ M)
    (e : genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫ f.hom).natTrans.app (𝔪 b ⊗ 𝔪 c) =
      genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫ g.hom).natTrans.app (𝔪 b ⊗ 𝔪 c)) :
    f = g := by
  refine freeModule_ext _ _ ?_
  apply (freeTensorHomEquiv b c B K _).injective
  rw [freeTensorHomEquiv_apply', freeTensorHomEquiv_apply']
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)).trans
    (e.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  all_goals with_reducible rfl

private theorem freeTensor_module_ext' (b c : ℕ) (B K : PointedSSet.{0}) {M : SymmetricSpectrum}
    (f : freeModule 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ⟶ M)
    (g : (freeModuleFunctor 𝕊).obj (fX b B ⊗ fY c K) ⟶ M)
    (e : genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫ f.hom).natTrans.app (𝔪 b ⊗ 𝔪 c) =
      genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫ g.hom).natTrans.app (𝔪 b ⊗ 𝔪 c)) :
    f = g :=
  freeTensor_module_ext b c B K f g (e.trans (congrArg
    (fun ψ : (freeModule 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K)).X ⟶ M.X =>
      genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫ ψ).natTrans.app (𝔪 b ⊗ 𝔪 c))
    (rfl : g.hom = Mod.Hom.hom (M := freeModule 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K)) g)))

theorem lam_whisker_step2_gen (n a : ℕ) (h : n + 1 + a = n + a + 1)
    (l : (freeSpectrum (n + 1)).obj PointedSSet.circle ⟶ (freeSpectrum n).obj (𝟙_ PointedSSet.{0}))
    (l' : (freeSpectrum (n + a + 1)).obj PointedSSet.circle ⟶ (freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0}))
    (hl : fgen (n + 1) PointedSSet.circle ≫ l.hom.natTrans.app (𝔪 (n + 1)) =
      ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
        (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
            Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
          MixedGen.ηd 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 n)) ≫
        (𝕊 ⊗ (seqFree n).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast n))
    (hl' : fgen (n + a + 1) PointedSSet.circle ≫ l'.hom.natTrans.app (𝔪 (n + a + 1)) =
      ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
        (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
            Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
          MixedGen.ηd 𝕊 ((seqFree (n + a)).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 (n + a))) ≫
        (𝕊 ⊗ (seqFree (n + a)).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast (n + a))) :
    ((freeRtModIso 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).inv ≫
        rtModMap 𝕊 l (𝟙 ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≫
        (freeRtModIso 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom) ≫
      (freeModuleFunctor 𝕊).map (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
      (freeSpectrum (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom =
    (freeModuleFunctor 𝕊).map (freeTensorIso (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0})).hom ≫
      (freeSpectrum (n + 1 + a)).map (ρ_ PointedSSet.circle).hom ≫ (castFree h PointedSSet.circle).hom ≫
        l' :=
  freeTensor_module_ext' _ _ _ _ _ _
    ((lhs_value_gen n a h l hl).trans (rhs_value_gen n a h l' hl').symm)

/-- **Step 2 for `λ_n ∧ F_aS⁰`**: the free-module map induced by `λ_n ⊙ F_aS⁰` is `λ_{n+a}` after the
identifications `F_kB ⊙ F_aS⁰ ≅ F_{k+a}B` and the index cast. -/
theorem lam_whisker_step2 (n a : ℕ) (h : n + 1 + a = n + a + 1) :
    ((freeRtModIso 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).inv ≫
        rtModMap 𝕊 (lam n) (𝟙 ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≫
        (freeRtModIso 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom) ≫
      (freeModuleFunctor 𝕊).map (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
      (freeSpectrum (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom =
    (freeModuleFunctor 𝕊).map (freeTensorIso (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0})).hom ≫
      (freeSpectrum (n + 1 + a)).map (ρ_ PointedSSet.circle).hom ≫ (castFree h PointedSSet.circle).hom ≫
        lam (n + a) :=
  lam_whisker_step2_gen n a h (lam n) (lam (n + a)) (lam_gen n) (lam_gen (n + a))

/-- `F_nS⁰ ∧ F_aS⁰ ≅ F_{n+a}S⁰`, composed as in the module-level computation of `λ_n ∧ F_aS⁰`. -/
noncomputable def lamWB (n a : ℕ) :
    (freeSpectrum n).obj (𝟙_ PointedSSet.{0}) ⊗ Wa a ≅ (freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0}) :=
  (relFreeIso 𝕊 ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0})) ≪≫
      freeRtModIso 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≪≫
    ((freeModuleFunctor 𝕊).mapIso (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})) ≪≫
      (freeSpectrum (n + a)).mapIso (ρ_ (𝟙_ PointedSSet.{0})))

/-- `F_{n+1}C ∧ F_aS⁰ ≅ F_{n+1+a}C ≅ F_{n+a+1}C`. -/
noncomputable def lamWA (n a : ℕ) (h : n + 1 + a = n + a + 1) :
    (freeSpectrum (n + 1)).obj PointedSSet.circle ⊗ Wa a ≅
      (freeSpectrum (n + a + 1)).obj PointedSSet.circle :=
  (relFreeIso 𝕊 ((freeSpectrum (n + 1)).obj PointedSSet.circle) ((seqFree a).obj (𝟙_ PointedSSet.{0})) ≪≫
      freeRtModIso 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle) ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≪≫
    ((freeModuleFunctor 𝕊).mapIso (freeTensorIso (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0})) ≪≫
      ((freeSpectrum (n + 1 + a)).mapIso (ρ_ PointedSSet.circle) ≪≫ castFree h PointedSSet.circle))

/-- **`λ_n ∧ F_aS⁰ = λ_{n+a}`** through `F_kB ∧ F_aS⁰ ≅ F_{k+a}B` and the index cast. -/
theorem lam_whisker (n a : ℕ) (h : n + 1 + a = n + a + 1) :
    lam n ▷ Wa a ≫ (lamWB n a).hom = (lamWA n a h).hom ≫ lam (n + a) := by
  have s1 := lam_whisker_step1 n a
  have s2 := lam_whisker_step2 n a h
  have e := (congrArg (· ≫ ((freeModuleFunctor 𝕊).map
      (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
      (freeSpectrum (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom)) s1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) s2))
  refine (Category.assoc _ _ _).symm.trans (e.trans ?_)
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm

/-- **`c_n ∧ F_aS⁰ ≅ c_{n+a}`** as arrows: the cylinder of `λ_n`, smashed with `F_aS⁰`, is the
cylinder of `λ_{n+a}`. -/
noncomputable def cLamWhiskerIso (n a : ℕ) :
    CategoryTheory.Arrow.mk (c n ▷ Wa a) ≅ CategoryTheory.Arrow.mk (c (n + a)) :=
  arrowWhiskerIso (cylInclArrowIso (lam n)) _ ≪≫ gInclWhiskerIso _ _ ≪≫
    gInclArrowIso cylI (cylE 0) (cylE 1) _ _
      (lamWA n a (by omega)) (lamWB n a) (lam_whisker n a (by omega)) ≪≫
    (cylInclArrowIso (lam (n + a))).symm

/-- **`I □ J`-generators (cylinder part)**: `F_a(∂Δ[m']₊ → Δ[m']₊) □ (c_n □ (∂Δ[m]₊ → Δ[m]₊))`
lifts against every `J`-injective map. -/
theorem pp_gen_IJc (p₀ x : ℕ × ℕ) {X Y : SymmetricSpectrum} (q : X ⟶ Y) (hq : J.rlp q) :
    HasLiftingProperty ((pushoutProduct.obj (CategoryTheory.Arrow.mk (arrI p₀))).obj
      (CategoryTheory.Arrow.mk (arrJc x))).hom q := by
  have : Mono (bdryPlus p₀.2).right := (plus_right_mono_weak (SSet.boundary.{0} p₀.2).ι).1
  have : Mono (bdryPlus x.2).right := (plus_right_mono_weak (SSet.boundary.{0} x.2).ι).1
  have hI : arrI p₀ = (freeSpectrum p₀.1).map (bdryPlus p₀.2) := rfl
  have hJ : CategoryTheory.Arrow.mk (arrJc x) = CategoryTheory.Arrow.mk
      (Functor.PushoutObjObj.ofHasPushout spTensor (c x.1) (bdryPlus x.2)).ι := rfl
  rw [hJ, hI]
  have e := (pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum p₀.1).map (bdryPlus p₀.2)))).mapIso
    (spGenArrowIso (c x.1) x.2)
  exact hasLiftingProperty_of_arrowIso e q
    (lift_pp_free_of_whisker p₀.1 (bdryPlus p₀.2) (bdryPlus x.2) _ _
      (cLamWhiskerIso x.1 p₀.1) q (((rlp_genJ_iff q).1 hq).2 (x.1 + p₀.1)))

private lemma lift_of_arrow_eq {D : Type*} [Category D]
    (G : CategoryTheory.Arrow D ⥤ CategoryTheory.Arrow D ⥤ CategoryTheory.Arrow D)
    {A A' B B' : CategoryTheory.Arrow D} (hA : A = A') (hB : B = B') {X Y : D} (q : X ⟶ Y)
    (H : HasLiftingProperty ((G.obj A').obj B').hom q) :
    HasLiftingProperty ((G.obj A).obj B).hom q := by
  subst hA hB
  exact H

lemma rlp_genJ0_of_rlp_J {X Y : SymmetricSpectrum} {q : X ⟶ Y} (hq : J.rlp q) : genJ0.rlp q :=
  fun _ _ j hj => hq j (le_sup_left (a := genJ0) (b := ofHoms arrJc) _ hj)

lemma rlp_J_of_rlp_Jp (p : ℕ) {X Y : SymmetricSpectrum} {q : X ⟶ Y} (hq : (Jp p).rlp q) : J.rlp q :=
  fun _ _ j hj => hq j (le_sup_left (a := genJ) (b := ofHoms (arrJp p)) _ hj)

/-- **Stable pushout-product axiom for `J`**: a projective cofibration smashed with a
`J`-cofibration is a `J`-cofibration. -/
theorem pp_llp_genJ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L) (hf : genI.rlp.llp f)
    (hg : J.rlp.llp g) :
    J.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom := by
  refine pp_llp_of_gen f g hf hg fun f' g' hf' hg' => ?_
  obtain ⟨p⟩ := hf'
  rcases hg' with hg' | hg'
  · obtain ⟨r⟩ := hg'
    exact fun _ _ q hq => pp_gen_IJ p r q (rlp_genJ0_of_rlp_J hq)
  · obtain ⟨x⟩ := hg'
    exact fun _ _ q hq => lift_of_arrow_eq pushoutProduct (by with_reducible rfl)
      (by with_reducible rfl) q (pp_gen_IJc p x q hq)

/-- **Stable pushout-product axiom for `J_p`**: a projective cofibration smashed with a
`J_p`-cofibration is a `J_p`-cofibration. -/
theorem pp_llp_genJp (p : ℕ) {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L)
    (hf : genI.rlp.llp f) (hg : (Jp p).rlp.llp g) :
    (Jp p).rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom := by
  refine pp_llp_of_gen f g hf hg fun f' g' hf' hg' => ?_
  obtain ⟨p₀⟩ := hf'
  rcases hg' with (hg' | hg') | hg'
  · obtain ⟨r⟩ := hg'
    exact fun _ _ q hq => pp_gen_IJ p₀ r q (rlp_genJ0_of_rlp_J (rlp_J_of_rlp_Jp p hq))
  · obtain ⟨x⟩ := hg'
    exact fun _ _ q hq => lift_of_arrow_eq pushoutProduct (by with_reducible rfl)
      (by with_reducible rfl) q (pp_gen_IJc p₀ x q (rlp_J_of_rlp_Jp p hq))
  · obtain ⟨x⟩ := hg'
    exact fun _ _ q hq => lift_of_arrow_eq pushoutProduct (by with_reducible rfl)
      (by with_reducible rfl) q (pp_gen_IJp p p₀ x q hq)

/-- The pushout product is symmetric up to arrow isomorphism, so the axioms hold on either side. -/
theorem pp_llp_genJ_left {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L)
    (hf : J.rlp.llp f) (hg : genI.rlp.llp g) :
    J.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom :=
  (MorphismProperty.arrow_mk_iso_iff (J.rlp.llp)
    (PushoutProduct.braiding (CategoryTheory.Arrow.mk g) (CategoryTheory.Arrow.mk f))).1
    (pp_llp_genJ g f hg hf)

theorem pp_llp_genJp_left (p : ℕ) {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L)
    (hf : (Jp p).rlp.llp f) (hg : genI.rlp.llp g) :
    (Jp p).rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom :=
  (MorphismProperty.arrow_mk_iso_iff ((Jp p).rlp.llp)
    (PushoutProduct.braiding (CategoryTheory.Arrow.mk g) (CategoryTheory.Arrow.mk f))).1
    (pp_llp_genJp p g f hg hf)

end StableAdams.ConnectiveComplexKTheory.SymStab
