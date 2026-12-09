module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.DerivedReflection
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialModel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The explicit stable and central models of symmetric spectra: localizations and reflection units

* **Cotensor binding** (generic, `trCot_comp`, `trCotEquiv_eq_tensorCotAdj`): for an adjunction
  `P ⋙ L₀ ⊣ F`, the transported cotensor `trCot (P ⋙ L₀)` is `P.op ⋙ ParamAdj.cotR L₀`, and the
  transported cotensor equivalence `trCotEquiv` is the inverse of `ParamAdj.tensorCotAdj₂ L₀`
  followed by the braiding and the transported tensor adjunction `trAdj₂`.
* **Identity left localizations** (`identity_left_localizations`): the projective level, stable and central models
  have the same cofibrations `genI.rlp.llp`, the same trivial fibrations `genI.rlp` (= level trivial fibrations),
  nested weak classes `levelW ≤ W_Ω ≤ W_{J_p}` and fibrations `(J_p).rlp ≤ J.rlp ≤ levelF`; hence trivial cofibrations
  are nested and the identities projective → stable → central are left Quillen.
* **Reflection units** (`centralUnit`, `stableUnit`): the units of the retained functorial `(trivial cofibration,
  fibration)` small-object factorizations of `centralSMD p` / `stableSMD`. By
  `central_unit_reflection` and `stable_unit_reflection`, each is a trivial cofibration and a weak
  map to a fibrant (local) object, and precomposition by it is a trivial Kan fibration into every
  fibrant (local) target, for arbitrary source.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra Opposite Simplicial
  BraidedCategory

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

/-! ### The cotensor binding -/

section GenCotBind

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] (F : C ⥤ W) [F.LaxMonoidal]
  (e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v))
  (h : ∀ (v : C) (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f)
  {V : Type u₃} [Category.{v₃} V] (P : W ⥤ V) (L₀ : V ⥤ C) (adj : P ⋙ L₀ ⊣ F)

omit [MonoidalCategory W] in
lemma trCot_comp : trCot (P ⋙ L₀) = P.op ⋙ ParamAdj.cotR L₀ := rfl

lemma trCotEquiv_eq_tensorCotAdj (A B : C) (K : W) (f : A ⟶ ((ParamAdj.cotR L₀).obj (op (P.obj K))).obj B) :
    trCotEquiv F e h adj A B K f =
      (trAdj₂ F e h adj).homEquiv (X₁ := A) (X₂ := K) (X₃ := B)
        ((β_ A ((P ⋙ L₀).obj K)).hom ≫
          ((ParamAdj.tensorCotAdj₂ L₀).homEquiv (X₁ := P.obj K) (X₂ := A) (X₃ := B)).symm f) := rfl

end GenCotBind

attribute [local instance] symSimplicial

/-! ### The identity left localizations projective → stable → central -/

open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymStab StableAdams.SectionedFibrationClassification.SymSp.ProjLevel in
/-- **Identity left localizations.** The projective level, stable and central models share the cofibrations
`genI.rlp.llp` and the trivial fibrations `genI.rlp` (the level trivial fibrations), have nested weak classes
`levelW ≤ W_Ω ≤ W_{J_p}` and nested fibrations `(J_p).rlp ≤ J.rlp ≤ levelF`, and nested trivial cofibrations
`J₀`-cell ≤ `J`-cell ≤ `J_p`-cell; so the identities projective → stable, projective → central and stable → central
preserve cofibrations and trivial cofibrations (left Quillen) and only enlarge the weak class. -/
theorem identity_left_localizations (p : ℕ) :
    ((letI := projLevelModel; cofibrations SymmetricSpectrum) = genI.rlp.llp ∧
      (letI := stableModelStructure; cofibrations SymmetricSpectrum) = genI.rlp.llp ∧
      (letI := centralModelStructure p; cofibrations SymmetricSpectrum) = genI.rlp.llp) ∧
    ((letI := projLevelModel; weakEquivalences SymmetricSpectrum) = levelW ∧
      (letI := stableModelStructure; weakEquivalences SymmetricSpectrum) = WOmega ∧
      (letI := centralModelStructure p; weakEquivalences SymmetricSpectrum) = WJp p ∧
      levelW ≤ WOmega ∧ WOmega ≤ WJp p ∧ levelW ≤ WJp p) ∧
    ((letI := projLevelModel; fibrations SymmetricSpectrum) = levelF ∧
      (letI := stableModelStructure; fibrations SymmetricSpectrum) = J.rlp ∧
      (letI := centralModelStructure p; fibrations SymmetricSpectrum) = (Jp p).rlp ∧
      (Jp p).rlp ≤ J.rlp ∧ J.rlp ≤ levelF) ∧
    ((letI := projLevelModel; trivialFibrations SymmetricSpectrum) = genI.rlp ∧
      (letI := stableModelStructure; trivialFibrations SymmetricSpectrum) = genI.rlp ∧
      (letI := centralModelStructure p; trivialFibrations SymmetricSpectrum) = genI.rlp ∧
      genI.rlp = levelT) ∧
    ((letI := projLevelModel; trivialCofibrations SymmetricSpectrum) = genJ0.rlp.llp ∧
      (letI := stableModelStructure; trivialCofibrations SymmetricSpectrum) = J.rlp.llp ∧
      (letI := centralModelStructure p; trivialCofibrations SymmetricSpectrum) = (Jp p).rlp.llp ∧
      genJ0.rlp.llp ≤ J.rlp.llp ∧ J.rlp.llp ≤ (Jp p).rlp.llp) := by
  have hJ0 : genJ0 ≤ J := le_sup_left
  have hJp : (Jp p).rlp ≤ J.rlp := MorphismProperty.antitone_rlp (J_le_Jp' p)
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, levelW_le_WOmega, WOmega_le_WJp p, levelW_le_WJp p⟩,
    ⟨rfl, rfl, rfl, hJp, fun _ _ q hq => ((rlp_genJ_iff q).1 hq).1⟩,
    ⟨?_, rlp_genJ_inf_WOmega_eq', rlp_genJp_inf_WJp_eq' p, ?_⟩,
    ⟨?_, llp_rlp_genJ_eq'.symm, (llp_rlp_genJp_eq' p).symm, ?_, ?_⟩⟩
  · letI := projLevelModel
    ext _ _ q
    exact trivFib_iff q
  · ext _ _ q
    exact rlp_genI_iff q
  · letI := projLevelModel
    exact trivCof_eq
  · intro _ _ f hf _ _ q hq
    exact hf q (MorphismProperty.antitone_rlp hJ0 q hq)
  · intro _ _ f hf _ _ q hq
    exact hf q (hJp q hq)

/-! ### The small-object reflection units -/

open StableAdams.ConnectiveComplexKTheory.SymStab

/-- **The central `p`-local reflection** `L_p E`: the middle object of the retained functorial
`(trivial cofibration, fibration)` small-object factorization of `E ⟶ *` in `centralModelStructure p`. -/
abbrev Lc (p : ℕ) (E : SymmetricSpectrum) : SymmetricSpectrum :=
  @refl SymmetricSpectrum _ (centralModelStructure p) symSimplicial (centralSMD p) E

/-- **The central small-object unit** `E ⟶ L_p E`. -/
abbrev centralUnit (p : ℕ) (E : SymmetricSpectrum) : E ⟶ Lc p E :=
  @reflUnit SymmetricSpectrum _ (centralModelStructure p) symSimplicial (centralSMD p) E

/-- The central unit is the retained original `J_p` small-object factorization used by `centralModel`. -/
lemma centralUnit_eq (p : ℕ) (E : SymmetricSpectrum) :
    centralUnit p E = ((functorialFactorizationData (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp.llp
      (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp).ofLE (llp_rlp_genJp_le_cof_inf_WJp p) le_rfl).i.app
        (Arrow.mk (terminal.from E)) := rfl

/-- **The stable reflection** `L E` (`J` small-object factorization of `E ⟶ *` in `stableModelStructure`). -/
abbrev Ls (E : SymmetricSpectrum) : SymmetricSpectrum :=
  @refl SymmetricSpectrum _ stableModelStructure symSimplicial stableSMD E

/-- **The stable small-object unit** `E ⟶ L E`. -/
abbrev stableUnit (E : SymmetricSpectrum) : E ⟶ Ls E :=
  @reflUnit SymmetricSpectrum _ stableModelStructure symSimplicial stableSMD E

/-- The stable unit is the retained original `J` small-object factorization used by `stableModel`. -/
lemma stableUnit_eq (E : SymmetricSpectrum) :
    stableUnit E = ((functorialFactorizationData StableAdams.SectionedFibrationClassification.SymStab.J.rlp.llp StableAdams.SectionedFibrationClassification.SymStab.J.rlp).ofLE
      llp_rlp_genJ_le_cof_inf_WOmega le_rfl).i.app (Arrow.mk (terminal.from E)) := rfl

/-- **The central unit is a local weak map to a local fibrant object, and precomposition by it is a trivial Kan
fibration into every `J_p`-fibrant (local) `Z`**, for arbitrary `E`. -/
theorem central_unit_reflection (p : ℕ) (E : SymmetricSpectrum) :
    (letI := centralModelStructure p; trivialCofibrations SymmetricSpectrum (centralUnit p E)) ∧
      WJp p (centralUnit p E) ∧ (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp (terminal.from (Lc p E)) ∧
      ∀ Z : SymmetricSpectrum, (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp (terminal.from Z) →
        StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.IsKanFibration
            (((SimplicialCategory.sHomFunctor SymmetricSpectrum).map (centralUnit p E).op).app Z) ∧
          StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
            (((SimplicialCategory.sHomFunctor SymmetricSpectrum).map (centralUnit p E).op).app Z) := by
  letI := centralModelStructure p
  have ht := reflUnit_trivCof (centralSMD p) E
  have hf := (isFibrant_iff _).1 (refl_fibrant (centralSMD p) E)
  obtain ⟨_, hw⟩ := (mem_trivialCofibrations_iff _).1 ht
  refine ⟨ht, (weakEquivalence_iff (centralUnit p E)).1 hw, (fibration_iff _).1 hf, fun Z hZ => ?_⟩
  haveI : IsFibrant Z := (isFibrant_iff Z).2 ((fibration_iff _).2 hZ)
  exact precomp_trivFib (centralSMD p) (centralUnit p E) Z

/-- **The stable unit** is a stable weak map to a `J`-fibrant (level-Kan `Ω`-) spectrum, and precomposition by it is a
trivial Kan fibration into every `J`-fibrant `Z`, for arbitrary `E`. -/
theorem stable_unit_reflection (E : SymmetricSpectrum) :
    (letI := stableModelStructure; trivialCofibrations SymmetricSpectrum (stableUnit E)) ∧
      StableAdams.SectionedFibrationClassification.SymStab.WOmega (stableUnit E) ∧ StableAdams.SectionedFibrationClassification.SymStab.J.rlp (terminal.from (Ls E)) ∧
      ∀ Z : SymmetricSpectrum, StableAdams.SectionedFibrationClassification.SymStab.J.rlp (terminal.from Z) →
        StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.IsKanFibration
            (((SimplicialCategory.sHomFunctor SymmetricSpectrum).map (stableUnit E).op).app Z) ∧
          StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
            (((SimplicialCategory.sHomFunctor SymmetricSpectrum).map (stableUnit E).op).app Z) := by
  letI := stableModelStructure
  have ht := reflUnit_trivCof stableSMD E
  have hf := (isFibrant_iff _).1 (refl_fibrant stableSMD E)
  obtain ⟨_, hw⟩ := (mem_trivialCofibrations_iff _).1 ht
  refine ⟨ht, (weakEquivalence_iff (stableUnit E)).1 hw, (fibration_iff _).1 hf, fun Z hZ => ?_⟩
  haveI : IsFibrant Z := (isFibrant_iff Z).2 ((fibration_iff _).2 hZ)
  exact precomp_trivFib stableSMD (stableUnit E) Z

end StableAdams.SmashingLocalization
