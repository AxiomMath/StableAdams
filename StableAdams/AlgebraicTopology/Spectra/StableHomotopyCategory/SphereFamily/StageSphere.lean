module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.SphereHomEquivNaturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroupNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of the stage spheres are the true stable groups, in every degree

For `q : ℤ`, `n₀ = stableN0 q`, `m₀ = stableS0 q + 2` (so `m₀ - n₀ = q`), the stage sphere
`sph q = F_{n₀} S^{m₀}` (projectively cofibrant):

* `stageEquiv`: for an `Ω`-spectrum, `π_{m₀} |Z_{n₀}|` is the sequential `π_q` (stage `0` of the stable diagram,
  `bijective_colimit_ι_of_isOmegaSpectrum`); `stageEquiv_natural`;
* **`sphRep q E`**: `(LS (sph q) ⟶ LS E) ≃ π_q^{true} E` for every symmetric spectrum `E`, generalizing the
  degree-zero `sphereHomEquivTrue0` (through `hoMapEquiv`, `derivedSphereHGEquiv`, `omegaRep`);
* **`sphRep_comp_map`** (strict naturality) and **`sphRep_comp`**: for every derived map `ψ : LS E ⟶ LS E'`,
  `sphRep q E' (φ ≫ ψ) = (trueGroupsLoc q).map ψ (sphRep q E φ)`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableN0 stableS0)

attribute [local instance] stableModelStructure

/-- The stage sphere `F_{n₀(q)} S^{s₀(q)+2}` of degree `q`. -/
abbrev sph (q : ℤ) : SymmetricSpectrum :=
  (freeSpectrum (stableN0 q)).obj (sphK (stableS0 q + 2) (𝟙_ PointedSSet.{0}))

/-- For an `Ω`-spectrum, stage `0` of the degree-`q` stable diagram is the sequential `π_q`. -/
def stageEquiv (q : ℤ) {Z : SymmetricSpectrum} (hΩ : IsOmegaSpectrum Z) :
    HomotopyGroup (Fin (stableS0 q + 2)) (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E (stableN0 q))).X
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E (stableN0 q))).pt ≃
      ((forgetSeq.obj Z).stableHomotopyGroup q : Type) :=
  Additive.ofMul.trans (Equiv.ofBijective _ (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hΩ q 0))

theorem stageEquiv_natural (q : ℤ) {Z Z' : SymmetricSpectrum} (hΩ : IsOmegaSpectrum Z) (hΩ' : IsOmegaSpectrum Z')
    (g : Z ⟶ Z')
    (x : HomotopyGroup (Fin (stableS0 q + 2)) (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E (stableN0 q))).X
      (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E (stableN0 q))).pt) :
    stageEquiv q hΩ' (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f (stableN0 q))).f
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f (stableN0 q))).map_pt x) =
      StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map g) q (stageEquiv q hΩ x) :=
  (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.stableHomotopyGroupMap_ιS q (forgetSeq.map g) 0 x).symm

/-- **Maps out of the stage sphere are the true `π_q`.** -/
def sphRep (q : ℤ) (E : SymmetricSpectrum) :
    (LS.obj (sph q) ⟶ LS.obj E) ≃ ((trueGroups q).obj E : Type) :=
  haveI : IsIso (LS.map (omegaRepη.app E)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E)
  ((LS.mapIso (eUnit (sph q))).symm.homCongr (asIso (LS.map (omegaRepη.app E)))).trans
    ((hoMapEquiv (free_cof_initial _ _) (omegaRep_rlp E)).symm.trans
      ((derivedSphereHGEquiv _ _ (omegaRep_levelKan E)).trans (stageEquiv q (omegaRep_omega E))))

/-- **Strict naturality of `sphRep`.** -/
theorem sphRep_comp_map (q : ℤ) {E E' : SymmetricSpectrum} (g : E ⟶ E') (φ : LS.obj (sph q) ⟶ LS.obj E) :
    sphRep q E' (φ ≫ LS.map g) = (trueGroups q).map g (sphRep q E φ) := by
  have hη : LS.map g ≫ LS.map (omegaRepη.app E') = LS.map (omegaRepη.app E) ≫ LS.map (omegaRep.map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, omegaRepη_natural]
  have hA := free_cof_initial (stableN0 q) (sphK (stableS0 q + 2) (𝟙_ PointedSSet.{0}))
  have : IsIso (LS.map (omegaRepη.app E)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E)
  have : IsIso (LS.map (omegaRepη.app E')) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E')
  let α := LS.mapIso (eUnit (sph q))
  let χ := α.hom ≫ φ ≫ LS.map (omegaRepη.app E)
  have key : (hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')) =
      SSet.mapπ₀ ((MapG.obj (op (sph q))).map (omegaRep.map g)).right ((hoMapEquiv hA (omegaRep_rlp E)).symm χ) := by
    rw [Equiv.symm_apply_eq, hoMapEquiv_post hA (omegaRep_rlp E) (omegaRep_rlp E'), Equiv.apply_symm_apply]
    simp only [χ, Category.assoc, hη]
  let T' : Type := ((trueGroups q).obj E' : Type)
  let x0 := (hoMapEquiv hA (omegaRep_rlp E)).symm χ
  have s1 : (sphRep q E' (φ ≫ LS.map g) : T') =
      stageEquiv q (omegaRep_omega E') (derivedSphereHGEquiv _ _ (omegaRep_levelKan E')
        ((hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')))) := rfl
  have s2 : (stageEquiv q (omegaRep_omega E') (derivedSphereHGEquiv _ _ (omegaRep_levelKan E')
        ((hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')))) : T') =
      stageEquiv q (omegaRep_omega E') (derivedSphereHGEquiv _ _ (omegaRep_levelKan E')
        (SSet.mapπ₀ ((MapG.obj (op (sph q))).map (omegaRep.map g)).right x0)) :=
    congrArg (fun y => stageEquiv q (omegaRep_omega E') (derivedSphereHGEquiv _ _ (omegaRep_levelKan E') y)) key
  have s3 : (stageEquiv q (omegaRep_omega E') (derivedSphereHGEquiv _ _ (omegaRep_levelKan E')
        (SSet.mapπ₀ ((MapG.obj (op (sph q))).map (omegaRep.map g)).right x0)) : T') =
      stageEquiv q (omegaRep_omega E') (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map (omegaRep.map g)).f (stableN0 q))).f
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map (omegaRep.map g)).f (stableN0 q))).map_pt
        (derivedSphereHGEquiv _ _ (omegaRep_levelKan E) x0)) :=
    congrArg (stageEquiv q (omegaRep_omega E'))
      (derivedSphereHGEquiv_natural _ _ (omegaRep_levelKan E) (omegaRep_levelKan E') _ _)
  have s4 := stageEquiv_natural q (omegaRep_omega E) (omegaRep_omega E') (omegaRep.map g)
    (derivedSphereHGEquiv _ _ (omegaRep_levelKan E) x0)
  exact s1.trans (s2.trans (s3.trans s4))

/-- **Naturality of `sphRep` for every derived map.** -/
theorem sphRep_comp (q : ℤ) {E E' : SymmetricSpectrum} (φ : LS.obj (sph q) ⟶ LS.obj E) (ψ : LS.obj E ⟶ LS.obj E') :
    sphRep q E' (φ ≫ ψ) = (trueGroupsLoc q).map ψ (sphRep q E φ) := by
  have : IsFibrant (omegaRep.obj E') := (isFibrant_iff _).2 ((fibration_iff _).2 (omegaRep_rlp E'))
  have : IsIso (LS.map (omegaRepη.app E')) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E')
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization LS (cofRep.obj E) (omegaRep.obj E')
    (LS.map (cofRepπ.app E) ≫ ψ ≫ LS.map (omegaRepη.app E'))
  let φ1 := φ ≫ inv (LS.map (cofRepπ.app E))
  have h1 : sphRep q E φ = (trueGroups q).map (cofRepπ.app E) (sphRep q _ φ1) := by
    rw [← sphRep_comp_map]
    simp [φ1]
  have h2 := sphRep_comp_map q (omegaRepη.app E') (φ ≫ ψ)
  have h3 : (φ ≫ ψ) ≫ LS.map (omegaRepη.app E') = φ1 ≫ LS.map f := by
    rw [hf]; simp [φ1]
  have h4 := sphRep_comp_map q f φ1
  have hinj : Function.Injective ((trueGroups q).map (omegaRepη.app E')) := by
    have : IsIso ((trueGroups q).map (omegaRepη.app E')) :=
      (WOmega_iff_piSeq_omegaRep _).1 (omegaRepη_WOmega E') q
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).1
  have h5 : (trueGroupsLoc q).map (LS.map f) = (trueGroupsLoc q).map (LS.map (cofRepπ.app E)) ≫
      (trueGroupsLoc q).map ψ ≫ (trueGroupsLoc q).map (LS.map (omegaRepη.app E')) := by
    rw [hf, Functor.map_comp, Functor.map_comp]
  have key : ∀ x, (trueGroups q).map f x = (trueGroups q).map (omegaRepη.app E')
      ((trueGroupsLoc q).map ψ ((trueGroups q).map (cofRepπ.app E) x)) := by
    intro x
    have := congrArg (fun F : (trueGroupsLoc q).obj (LS.obj (cofRep.obj E)) ⟶
      (trueGroupsLoc q).obj (LS.obj (omegaRep.obj E')) => F x) h5
    simp only [trueGroupsLoc_map_Q] at this
    exact this
  apply hinj
  exact (h2.symm.trans ((congrArg _ h3).trans (h4.trans (key _)))).trans
    (congrArg (fun y => (trueGroups q).map (omegaRepη.app E') ((trueGroupsLoc q).map ψ y)) h1.symm)

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
