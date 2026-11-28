module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.SmashFree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.PushoutProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable pushout products: the generator reduction and the `I □ J_p` generators

For the relative smash product `∧ = ⊗_𝕊` of symmetric spectra and `W_a = F_aS⁰`:

* `freeWLArrowIso`: `F_{a+0} v ≅ W_a ◁ F₀ v` as arrows (via `freeFreeIso a 0` and `λ`);
* `innerPPIso`: `F₀v' □ (i □ F₀b) ≅ i □ F₀(v' □ b)` (associator, braiding, `ppFreeFreeIso 0 0`);
* `outer1`–`outer3`, `whiskPPIso`: `F_a v' □ X ≅ W_a ◁ (F₀v' □ X)` and
  `W_a ◁ (i □ F₀w) ≅ i' □ F₀w` given `i ▷ W_a ≅ i'`;
* **`lift_pp_free_of_whisker`**: if `i ∧ F_aS⁰ ≅ i'` as arrows and the corner map `Map(i', q)` is a
  trivial fibration, then `F_a v' □ (i □ F₀b)` lifts against `q` (pointed monomorphisms `v'`, `b`);
* **`pp_gen_IJp`**: every generator `F_a(∂Δ[m']₊ → Δ[m']₊) □ (c(F_n d_s) □ (∂Δ[m]₊ → Δ[m]₊))` of
  `I □ J_p` lifts against every `J_p`-injective map (via `cylFreeWhiskerIso`).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  GCyl MonoidalCategory.Arrow

/-- `F_aS⁰ ∧ F₀K ≅ F_{a+0}(S⁰ ∧ K) ≅ F_{a+0}K`, natural in `K`. -/
noncomputable def freeWLIso (a : ℕ) (K : PointedSSet.{0}) :
    (freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ⊗ (freeSpectrum 0).obj K ≅
      (freeSpectrum (a + 0)).obj K :=
  freeFreeIso a 0 (𝟙_ PointedSSet.{0}) K ≪≫ (freeSpectrum (a + 0)).mapIso (λ_ K)

lemma freeWLIso_natural (a : ℕ) {K L : PointedSSet.{0}} (v : K ⟶ L) :
    (freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ◁ (freeSpectrum 0).map v ≫ (freeWLIso a L).hom =
      (freeWLIso a K).hom ≫ (freeSpectrum (a + 0)).map v := by
  have h := freeFreeIso_natural a 0 (𝟙 (𝟙_ PointedSSet.{0})) v
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  simp only [freeWLIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% h, ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp, Category.assoc]

/-- `F_{a+0} v ≅ F_aS⁰ ◁ F₀ v` as arrows. -/
noncomputable def freeWLArrowIso (a : ℕ) {K L : PointedSSet.{0}} (v : K ⟶ L) :
    CategoryTheory.Arrow.mk ((freeSpectrum (a + 0)).map v) ≅
      CategoryTheory.Arrow.mk ((freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ◁ (freeSpectrum 0).map v) :=
  (CategoryTheory.Arrow.isoMk
    (f := CategoryTheory.Arrow.mk ((freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ◁ (freeSpectrum 0).map v))
    (g := CategoryTheory.Arrow.mk ((freeSpectrum (a + 0)).map v))
    (freeWLIso a K) (freeWLIso a L) (freeWLIso_natural a v).symm).symm

noncomputable abbrev Wa (a : ℕ) : SymmetricSpectrum := (freeSpectrum a).obj (𝟙_ PointedSSet.{0})

/-- `F₀v' □ (i □ F₀b) ≅ i □ F₀(v' □ b)`. -/
noncomputable def innerPPIso {A A' : SymmetricSpectrum} (i : A ⟶ A') {K' L' K L : PointedSSet.{0}}
    (v' : K' ⟶ L') (b : K ⟶ L) :
    (pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum 0).map v'))).obj
        ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
          (CategoryTheory.Arrow.mk ((freeSpectrum 0).map b))) ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map (ptPP v' b))) :=
  (assocPP _ _ _).symm ≪≫ (pushoutProduct.mapIso (PushoutProduct.braiding _ _)).app _ ≪≫
    assocPP _ _ _ ≪≫ (pushoutProduct.obj (CategoryTheory.Arrow.mk i)).mapIso (ppFreeFreeIso 0 0 v' b)

noncomputable def outer1 (a : ℕ) {K' L' : PointedSSet.{0}} (v' : K' ⟶ L')
    (X : CategoryTheory.Arrow SymmetricSpectrum) :
    (pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum a).map v'))).obj X ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum (a + 0)).map v'))).obj X :=
  Iso.refl _

noncomputable def outer2 (a : ℕ) {K' L' : PointedSSet.{0}} (v' : K' ⟶ L')
    (X : CategoryTheory.Arrow SymmetricSpectrum) :
    (pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum (a + 0)).map v'))).obj X ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk (Wa a ◁ (freeSpectrum 0).map v'))).obj X :=
  (pushoutProduct.mapIso (freeWLArrowIso a v')).app X

noncomputable def outer3 (a : ℕ) {K' L' : PointedSSet.{0}} (v' : K' ⟶ L')
    (X : CategoryTheory.Arrow SymmetricSpectrum) :
    (pushoutProduct.obj (CategoryTheory.Arrow.mk (Wa a ◁ (freeSpectrum 0).map v'))).obj X ≅
      CategoryTheory.Arrow.mk (Wa a ◁
        ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum 0).map v'))).obj X).hom) := by
  haveI := (ihom.adjunction (Wa a)).leftAdjoint_preservesColimits
  exact (PushoutProduct.whiskerLeftIso (CategoryTheory.Arrow.mk ((freeSpectrum 0).map v')) X).symm

/-- `W_a ◁ (i □ F₀w) ≅ i' □ F₀w` given `i ▷ W_a ≅ i'`. -/
noncomputable def whiskPPIso (a : ℕ) {A A' A₁ A₁' : SymmetricSpectrum} (i : A ⟶ A') (i' : A₁ ⟶ A₁')
    (e : CategoryTheory.Arrow.mk (i ▷ Wa a) ≅ CategoryTheory.Arrow.mk i') {K L : PointedSSet.{0}}
    (w : K ⟶ L) :
    CategoryTheory.Arrow.mk (Wa a ◁ ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map w))).hom) ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk i')).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map w)) := by
  haveI := (ihom.adjunction (Wa a)).leftAdjoint_preservesColimits
  exact PushoutProduct.whiskerLeftIso _ _ ≪≫
    (pushoutProduct.mapIso (braidArrowIso i (Wa a) ≪≫ e)).app _

/-- **Generator lifting for the stable pushout-product axiom.**  If `i ∧ F_aS⁰ ≅ i'` as arrows and
`Map(i', q)` is a trivial fibration, then `F_a v' □ (i □ F₀b)` lifts against `q` for pointed
monomorphisms `v'`, `b`. -/
theorem lift_pp_free_of_whisker (a : ℕ) {K' L' K L : PointedSSet.{0}} (v' : K' ⟶ L')
    [hv : Mono v'.right] (b : K ⟶ L) [hb : Mono b.right] {A A' A₁ A₁' : SymmetricSpectrum}
    (i : A ⟶ A') (i' : A₁ ⟶ A₁') (e : CategoryTheory.Arrow.mk (i ▷ Wa a) ≅ CategoryTheory.Arrow.mk i')
    {E B : SymmetricSpectrum} (q : E ⟶ B) (h : SSet.modelCategoryQuillen.I.rlp (cornerMap i' q)) :
    HasLiftingProperty ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum a).map v'))).obj
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map b)))).hom q := by
  have : Mono (ptPP v' b).right := (ptPP_mono_weak v' b hv hb).1
  have e1 := outer1 a v' ((pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
    (CategoryTheory.Arrow.mk ((freeSpectrum 0).map b))) ≪≫ outer2 a v' _ ≪≫ outer3 a v' _
  have e2 := arrowWhiskerLeftIso (innerPPIso i v' b) (Wa a)
  have e3 := whiskPPIso a i i' e (ptPP v' b)
  have e4 := (ppSqArrowIso i' (ptPP v' b)).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4) q).2
    (lift_ppSq_of_corner i' q h _)

/-- The `spTensor` generator corner as a monoidal pushout product. -/
noncomputable def spGenArrowIso {A A' : SymmetricSpectrum} (i : A ⟶ A') (m : ℕ) :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι ≅
      (pushoutProduct.obj (CategoryTheory.Arrow.mk i)).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum 0).map (bdryPlus m))) :=
  spPPIso i m ≪≫ ppSqArrowIso i (bdryPlus m)

/-- **`I □ J_p`-generators**: `F_a(∂Δ[m']₊ → Δ[m']₊) □ (c(F_n d_s) □ (∂Δ[m]₊ → Δ[m]₊))` lifts
against every `J_p`-injective map. -/
theorem pp_gen_IJp (p : ℕ) (p₀ : ℕ × ℕ) (x : JpIdx p) {X Y : SymmetricSpectrum} (q : X ⟶ Y)
    (hq : (Jp p).rlp q) :
    HasLiftingProperty ((pushoutProduct.obj (CategoryTheory.Arrow.mk (arrI p₀))).obj
      (CategoryTheory.Arrow.mk (arrJp p x))).hom q := by
  have : Mono (bdryPlus p₀.2).right := (plus_right_mono_weak (SSet.boundary.{0} p₀.2).ι).1
  have : Mono (bdryPlus x.2.1).right := (plus_right_mono_weak (SSet.boundary.{0} x.2.1).ι).1
  have e := (pushoutProduct.obj (CategoryTheory.Arrow.mk (arrI p₀))).mapIso
    (spGenArrowIso (cylIncl ((freeSpectrum x.1).map (dPoly x.2.2.1 x.2.2.2.1))) x.2.1)
  exact hasLiftingProperty_of_arrowIso e q
    (lift_pp_free_of_whisker p₀.1 (bdryPlus p₀.2) (bdryPlus x.2.1) _ _
      (cylFreeWhiskerIso x.1 p₀.1 (dPoly x.2.2.1 x.2.2.2.1)) q
      (((rlp_genJp_iff p q).1 hq).2 (x.1 + p₀.1) x.2.2))

end StableAdams.ConnectiveComplexKTheory.SymStab
