module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `λ` smashed with a cofibrant spectrum, and the stable shift `F_{m+1}(S¹ ∧ K) ≃ F_m K`

* `isInitial_bdry0`, `isInitial_F0bdry0`: `∂Δ[0]` and `F₀(∂Δ[0]₊)` are initial.
* `whiskerRightArrowIso` (generic): `f ▷ W ≅ f` as arrows for `W ≅ 𝟙`.
* **`c_llp_genJ`**: `c_n` is a `J`-cofibration (`arrJc (n, 0) ≅ c_n □ (∅ ⟶ F₀S⁰) ≅ c_n ▷ F₀S⁰ ≅ c_n`).
* `whiskerRight_llp_genJ0`, `cylRetr_whiskerRight_levelW`: for cofibrant `A`, `X`, `cylRetr f ▷ X` is level
  weak (its section `cylTop f ▷ X` is a `J₀`-cofibration).
* **`lamWhiskerCof_WOmega`**: `λ_n ▷ X` is a stable equivalence for every projectively cofibrant
  `X`.
* **`lamK`, `lamK_WOmega`** (stable shift `m − n`): for every pointed simplicial set `K`, the
  map `F_{m+1}(S¹ ∧ K) ⟶ F_m K` induced by `λ_m` is a stable equivalence.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty MonoidalCategory.Arrow Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `∂Δ[0]` is initial. -/
noncomputable def isInitial_bdry0 : IsInitial (∂Δ[0] : SSet.{0}) :=
  IsInitial.ofUniqueHom
    (fun X => eqToHom (congrArg SSet.Subcomplex.toSSet SSet.boundary_zero) ≫ SSet.Subcomplex.isInitialBot.to X)
    (fun _ _ => SSet.boundary.hom_ext₀)

/-- `F₀(∂Δ[0]₊)` is initial. -/
noncomputable def isInitial_F0bdry0 : IsInitial ((freeSpectrum 0).obj (plus.obj (∂Δ[0] : SSet.{0}))) := by
  haveI := (freeSpectrumAdj 0).leftAdjoint_preservesColimits
  haveI := StableAdams.SectionedFibrationClassification.SymSp.Inj.plusAdj.leftAdjoint_preservesColimits
  exact (isInitial_bdry0.isInitialObj plus _).isInitialObj (freeSpectrum 0) _

/-- `f ▷ W ≅ f` as arrows for `W ≅ 𝟙` (generic). -/
noncomputable def whiskerRightArrowIso {C : Type*} [Category C] [MonoidalCategory C] {X Y W : C}
    (f : X ⟶ Y) (e : W ≅ 𝟙_ C) : CategoryTheory.Arrow.mk (f ▷ W) ≅ CategoryTheory.Arrow.mk f :=
  CategoryTheory.Arrow.isoMk (whiskerLeftIso X e ≪≫ ρ_ X) (whiskerLeftIso Y e ≪≫ ρ_ Y) (by
    change (X ◁ e.hom ≫ (ρ_ X).hom) ≫ f = (f ▷ W) ≫ (Y ◁ e.hom ≫ (ρ_ Y).hom)
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc])

/-- `F₀S⁰ ≅ 𝕊`. -/
noncomputable def F0S0Iso : (freeSpectrum 0).obj (plus.obj Δ[0]) ≅ 𝟙_ SymmetricSpectrum :=
  (freeSpectrum 0).mapIso uPlusIso.symm ≪≫ freeZeroUnitIso

lemma F0bdry0_eq : CategoryTheory.Arrow.mk ((freeSpectrum 0).map (bdryPlus 0)) =
    CategoryTheory.Arrow.mk (isInitial_F0bdry0.to ((freeSpectrum 0).obj (plus.obj Δ[0]))) :=
  congrArg CategoryTheory.Arrow.mk (isInitial_F0bdry0.hom_ext _ _)

/-- **`c_n` is a `J`-cofibration.** -/
theorem c_llp_genJ (n : ℕ) : J.rlp.llp (c n) := by
  have hJ : J.rlp.llp (arrJc (n, 0)) :=
    MorphismProperty.le_llp_rlp _ _ (Or.inr (MorphismProperty.ofHoms.mk (n, 0)))
  have e : CategoryTheory.Arrow.mk (arrJc (n, 0)) ≅ CategoryTheory.Arrow.mk (c n) :=
    arrJcIso n 0 ≪≫ eqToIso (congrArg (pushoutProduct.obj (CategoryTheory.Arrow.mk (c n))).obj
      F0bdry0_eq) ≪≫ ppInitIso (CategoryTheory.Arrow.mk (c n)) isInitial_F0bdry0 ≪≫
      whiskerRightArrowIso (c n) F0S0Iso
  exact (MorphismProperty.arrow_mk_iso_iff (J.rlp.llp) e).1 hJ

/-- `g ▷ X` is a `J₀`-cofibration for a `J₀`-cofibration `g` and cofibrant `X`. -/
theorem whiskerRight_llp_genJ0 {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))
    {K L : SymmetricSpectrum} (g : K ⟶ L) (hg : genJ0.rlp.llp g) : genJ0.rlp.llp (g ▷ X) := by
  have h := pp_llp_genJ0_left g (initialIsInitial.to X) hg hX
  exact (MorphismProperty.arrow_mk_iso_iff (genJ0.rlp.llp)
    (ppInitIso (CategoryTheory.Arrow.mk g) initialIsInitial (W := X))).1 h

/-- `cylRetr f ▷ X` is level weak for cofibrant `A` and `X`. -/
theorem cylRetr_whiskerRight_levelW {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    levelW (cylRetr f ▷ X) := by
  have h1 : levelW (cylTop f ▷ X) :=
    genJ0_cof_levelW _ (whiskerRight_llp_genJ0 hX _ (cylTop_trivCof f hA))
  have e : cylTop f ▷ X ≫ cylRetr f ▷ X = 𝟙 _ := by
    rw [← comp_whiskerRight, cylTop_cylRetr, id_whiskerRight]
  refine levelW_of_comp_right h1 ?_
  rw [e]; exact levelW_iso (Iso.refl _)

/-- **`λ_n ▷ X` is a stable equivalence** for every projectively cofibrant `X`. -/
theorem lamWhiskerCof_WOmega (n : ℕ) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    WOmega (lam n ▷ X) := by
  rw [← c_r, comp_whiskerRight]
  exact WOmega.comp_mem _ _ (whiskerRight_WOmega hX (c n) (c_llp_genJ n))
    (levelW_le_WOmega _ (cylRetr_whiskerRight_levelW (lam n)
      (free_cof_initial (n + 1) PointedSSet.circle) hX))

/-- The stable shift map `F_{m+1}(S¹ ∧ K) ⟶ F_m K` induced by `λ_m`. -/
noncomputable def lamK (m : ℕ) (K : PointedSSet.{0}) :
    (freeSpectrum (m + 1)).obj (PointedSSet.circle ⊗ K) ⟶ (freeSpectrum m).obj K :=
  (freeFreeIso (m + 1) 0 PointedSSet.circle K).inv ≫ lam m ▷ (freeSpectrum 0).obj K ≫
    (freeFreeIso m 0 (𝟙_ PointedSSet.{0}) K).hom ≫ (freeSpectrum m).map (λ_ K).hom

/-- **Stable shift `m − n`**: `F_{m+1}(S¹ ∧ K) ⟶ F_m K` is a stable equivalence for every pointed `K`. -/
theorem lamK_WOmega (m : ℕ) (K : PointedSSet.{0}) : WOmega (lamK m K) :=
  WOmega.comp_mem _ _ (WOmega.of_iso (freeFreeIso (m + 1) 0 PointedSSet.circle K).symm)
    (WOmega.comp_mem _ _ (lamWhiskerCof_WOmega m (free_cof_initial 0 K))
      (WOmega.comp_mem _ _ (WOmega.of_iso (freeFreeIso m 0 (𝟙_ PointedSSet.{0}) K))
        (WOmega.of_iso ((freeSpectrum m).mapIso (λ_ K)))))

end StableAdams.ConnectiveComplexKTheory.SymStab
