module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereHom
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroupNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the sphere/`π₀` identification

* `trueGroupsLoc q`: the true groups `π_q(ωRep -)` on the stable homotopy category (`trueGroupsLoc_map_Q`);

* `hoMapEquiv_post`, `zeroStageEquiv_natural`, **`sphereHomEquivTrue0_comp_map`**: the identification
  `sphereHomEquivTrue0` is natural for strict maps, and **`sphereHomEquivTrue0_comp`**: for every derived map
  `ψ : LS E ⟶ LS E'`, `sphereHomEquivTrue0 E' (φ ≫ ψ) = (trueGroupsLoc 0).map ψ (sphereHomEquivTrue0 E φ)`
  (`ψ` factored through the cofibrant replacement of `E` and the `Ω`-replacement of `E'`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.CWedge

attribute [local instance] stableModelStructure

theorem trueGroups_inverts (q : ℤ) : (weakEquivalences SymmetricSpectrum).IsInvertedBy (trueGroups q) :=
  fun _ _ f hf => (WOmega_iff_piSeq_omegaRep f).1 hf q

/-- The true groups on the stable homotopy category. -/
def trueGroupsLoc (q : ℤ) : (weakEquivalences SymmetricSpectrum).Localization ⥤ AddCommGrpCat.{0} :=
  Localization.Construction.lift (trueGroups q) (trueGroups_inverts q)

theorem trueGroupsLoc_map_Q (q : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    (trueGroupsLoc q).map (LS.map f) = (trueGroups q).map f := by
  change 𝟙 _ ≫ (trueGroups q).map f = _
  exact Category.id_comp _

/-- **`hoMapEquiv` is natural in the target.** -/
theorem hoMapEquiv_post {A Z Z' : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hZ : J.rlp (terminal.from Z)) (hZ' : J.rlp (terminal.from Z')) (p : Z ⟶ Z')
    (y : SSet.π₀ ((MapG.obj (op A)).obj Z).right) :
    hoMapEquiv hA hZ' (SSet.mapπ₀ ((MapG.obj (op A)).map p).right y) = hoMapEquiv hA hZ y ≫ LS.map p := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective y
  rw [SSet.mapπ₀_mk, hoMapEquiv_mk, hoMapEquiv_mk, ← Functor.map_comp, ← rep_post]

/-- **`zeroStageEquiv` is natural.** -/
theorem zeroStageEquiv_natural {Z Z' : SymmetricSpectrum} (hΩ : IsOmegaSpectrum Z) (hΩ' : IsOmegaSpectrum Z')
    (g : Z ⟶ Z')
    (x : HomotopyGroup (Fin 2) (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E 2)).X
      (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E 2)).pt) :
    zeroStageEquiv hΩ' (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f 2)).f
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f 2)).map_pt x) =
      StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map g) 0 (zeroStageEquiv hΩ x) :=
  (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.stableHomotopyGroupMap_ιS 0 (forgetSeq.map g) 0 x).symm

/-- **Strict naturality of the sphere/`π₀` identification.** -/
theorem sphereHomEquivTrue0_comp_map {E E' : SymmetricSpectrum} (g : E ⟶ E')
    (φ : LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj E) :
    sphereHomEquivTrue0 E' (φ ≫ LS.map g) = (trueGroups 0).map g (sphereHomEquivTrue0 E φ) := by
  have hη : LS.map g ≫ LS.map (omegaRepη.app E') = LS.map (omegaRepη.app E) ≫ LS.map (omegaRep.map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, omegaRepη_natural]
  have hA := free_cof_initial 2 (sphK 2 (𝟙_ PointedSSet.{0}))
  have : IsIso (LS.map sphereW) := Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ sphereW_WOmega
  have : IsIso (LS.map (omegaRepη.app E)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E)
  have : IsIso (LS.map (omegaRepη.app E')) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E')
  let α := (LS.mapIso (eUnit sphereA) ≪≫ asIso (LS.map sphereW))
  let χ := α.hom ≫ φ ≫ LS.map (omegaRepη.app E)
  have key : (hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')) =
      SSet.mapπ₀ ((MapG.obj (op sphereA)).map (omegaRep.map g)).right ((hoMapEquiv hA (omegaRep_rlp E)).symm χ) := by
    rw [Equiv.symm_apply_eq, hoMapEquiv_post hA (omegaRep_rlp E) (omegaRep_rlp E'), Equiv.apply_symm_apply]
    simp only [χ, Category.assoc, hη]
  let T' : Type := ((trueGroups 0).obj E' : Type)
  let x0 := (hoMapEquiv hA (omegaRep_rlp E)).symm χ
  have s1 : (sphereHomEquivTrue0 E' (φ ≫ LS.map g) : T') =
      zeroStageEquiv (omegaRep_omega E') (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E')
        ((hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')))) := rfl
  have s2 : (zeroStageEquiv (omegaRep_omega E') (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E')
        ((hoMapEquiv hA (omegaRep_rlp E')).symm (α.hom ≫ (φ ≫ LS.map g) ≫ LS.map (omegaRepη.app E')))) : T') =
      zeroStageEquiv (omegaRep_omega E') (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E')
        (SSet.mapπ₀ ((MapG.obj (op sphereA)).map (omegaRep.map g)).right x0)) :=
    congrArg (fun y => zeroStageEquiv (omegaRep_omega E') (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E') y)) key
  have s3 : (zeroStageEquiv (omegaRep_omega E') (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E')
        (SSet.mapπ₀ ((MapG.obj (op sphereA)).map (omegaRep.map g)).right x0)) : T') =
      zeroStageEquiv (omegaRep_omega E') (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map (omegaRep.map g)).f 2)).f
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map (omegaRep.map g)).f 2)).map_pt
        (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E) x0)) :=
    congrArg (zeroStageEquiv (omegaRep_omega E'))
      (derivedSphereHGEquiv_natural 2 2 (omegaRep_levelKan E) (omegaRep_levelKan E') _ _)
  have s4 := zeroStageEquiv_natural (omegaRep_omega E) (omegaRep_omega E') (omegaRep.map g)
    (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E) x0)
  exact s1.trans (s2.trans (s3.trans s4))

/-- **Naturality of the sphere/`π₀` identification for every derived map.** -/
theorem sphereHomEquivTrue0_comp {E E' : SymmetricSpectrum} (φ : LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj E)
    (ψ : LS.obj E ⟶ LS.obj E') :
    sphereHomEquivTrue0 E' (φ ≫ ψ) = (trueGroupsLoc 0).map ψ (sphereHomEquivTrue0 E φ) := by
  have : IsFibrant (omegaRep.obj E') := (isFibrant_iff _).2 ((fibration_iff _).2 (omegaRep_rlp E'))
  have : IsIso (LS.map (omegaRepη.app E')) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E')
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization LS (cofRep.obj E) (omegaRep.obj E')
    (LS.map (cofRepπ.app E) ≫ ψ ≫ LS.map (omegaRepη.app E'))
  let φ1 := φ ≫ inv (LS.map (cofRepπ.app E))
  have h1 : sphereHomEquivTrue0 E φ = (trueGroups 0).map (cofRepπ.app E) (sphereHomEquivTrue0 _ φ1) := by
    rw [← sphereHomEquivTrue0_comp_map]
    simp [φ1]
  have h2 := sphereHomEquivTrue0_comp_map (omegaRepη.app E') (φ ≫ ψ)
  have h3 : (φ ≫ ψ) ≫ LS.map (omegaRepη.app E') = φ1 ≫ LS.map f := by
    rw [hf]; simp [φ1]
  have h4 := sphereHomEquivTrue0_comp_map f φ1
  have hinj : Function.Injective ((trueGroups 0).map (omegaRepη.app E')) := by
    have : IsIso ((trueGroups 0).map (omegaRepη.app E')) :=
      (WOmega_iff_piSeq_omegaRep _).1 (omegaRepη_WOmega E') 0
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).1
  have h5 : (trueGroupsLoc 0).map (LS.map f) = (trueGroupsLoc 0).map (LS.map (cofRepπ.app E)) ≫
      (trueGroupsLoc 0).map ψ ≫ (trueGroupsLoc 0).map (LS.map (omegaRepη.app E')) := by
    rw [hf, Functor.map_comp, Functor.map_comp]
  have key : ∀ x, (trueGroups 0).map f x = (trueGroups 0).map (omegaRepη.app E')
      ((trueGroupsLoc 0).map ψ ((trueGroups 0).map (cofRepπ.app E) x)) := by
    intro x
    have := congrArg (fun F : (trueGroupsLoc 0).obj (LS.obj (cofRep.obj E)) ⟶ (trueGroupsLoc 0).obj (LS.obj (omegaRep.obj E')) => F x) h5
    simp only [trueGroupsLoc_map_Q] at this
    exact this
  apply hinj
  exact (h2.symm.trans ((congrArg _ h3).trans (h4.trans (key _)))).trans
    (congrArg (fun y => (trueGroups 0).map (omegaRepη.app E') ((trueGroupsLoc 0).map ψ y)) h1.symm)

end StableAdams.ConnectiveComplexKTheory.ModStab
