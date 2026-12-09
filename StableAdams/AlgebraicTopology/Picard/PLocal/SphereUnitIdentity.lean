module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZeroEquiv
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.SphereUnitClass
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitRepresentative
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The identity of the `p`-local sphere represents the unit class

For the monoidal `p`-local homotopy category `HP p`, let
`eQ p := εP p ≪≫ ((qCofIsoP p).app (𝟙_ CofSp)).symm : 𝟙_ (HP p) ≅ obP p (QcF.obj 𝟙)`.

* `hUnitEquiv_unit`: in the stable homotopy category, the unit `ε : 𝟙 ≅ [𝟙]` is the true `π₀` class
  `π₀(η_Ω)(ι)` of the level-zero nonbase vertex class `ι = sphereZeroClass` of the symmetric sphere;
* **`unitEquivP_eQ`**: `unitEquivP p 𝟙 (eQ p).hom = π₀(centralUnit p 𝟙) ((symSphereStableIso 0).hom sphereClass)`;
* **`localSpherePiZeroEquiv_eQ`**: `localSpherePiZeroEquiv p` sends this class to `1`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport.SphereUnit

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.CWedge StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.EilenbergMacLanePiZero StableAdams.SegalSphereSpectrum.SphereCells StableAdams.ConnectiveComplexKTheory.HZ.Classify StableAdams.MonoidalStableHomotopyCategory

/-- The sphere class of the symmetric sphere is the transported Segal sphere class. -/
theorem sphereZeroClass_eq : sphereZeroClass = (symSphereStableIso 0).hom sphereClass :=
  segal_sphereClass.symm

/-- The identity of the sphere in the stable homotopy category is `π₀(η_Ω)` of the sphere class. -/
theorem sphereHomEquivTrue0_id :
    sphereHomEquivTrue0 (𝟙_ SymmetricSpectrum) (𝟙 (LS.obj (𝟙_ SymmetricSpectrum))) =
      (piSeq 0).map (omegaRepη.app (𝟙_ SymmetricSpectrum)) sphereZeroClass := by
  have h := sphereHom_strict (𝟙_ SymmetricSpectrum) (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at h
  rw [h, Category.id_comp]
  exact sphere_stable_class (omegaRep.obj (𝟙_ SymmetricSpectrum)) (omegaRep_levelKan _)
    (omegaRep_omega _) (omegaRepη.app _)

/-- **The unit of `H` is the sphere class**: `hUnitEquiv 𝟙 ε = π₀(η_Ω) ι`. -/
theorem hUnitEquiv_unit :
    hUnitEquiv (𝟙_ CofSp) (εH).hom =
      (piSeq 0).map (omegaRepη.app (𝟙_ SymmetricSpectrum)) sphereZeroClass := by
  have e1 := repM0_eq (ob (𝟙_ CofSp)) (εH).hom
  have e2 : (facIso (𝟙_ CofSp)).inv ≫ G.map ((Functor.Monoidal.εIso cofibrantToMonoidalHo).inv ≫ (εH).hom) =
      (facIso (𝟙_ CofSp)).inv := by simp
  rw [e2] at e1
  have e3 := sphereHomEquivTrue0_comp (E' := 𝟙_ SymmetricSpectrum) (facIso (𝟙_ CofSp)).inv (facIso (𝟙_ CofSp)).hom
  rw [Iso.inv_hom_id] at e3
  change ((trueGroupsLoc 0).map (facIso (𝟙_ CofSp)).hom) (repM 0 (ob (𝟙_ CofSp)) (εH).hom) = _
  rw [e1]
  exact e3.symm.trans sphereHomEquivTrue0_id

/-- The replacement `Q𝟙 ⟶ 𝟙` is invertible in `H`. -/
instance isIso_qCof_unit : IsIso (cofibrantToMonoidalHo.map (qCof.app (𝟙_ CofSp))) :=
  isIso_of_hom _ (q_W WOmega (𝟙_ SymmetricSpectrum))

/-- The class in `H` of the replaced unit. -/
abbrev psiQ : 𝟙_ H ⟶ ob (QcF.obj (𝟙_ SymmetricSpectrum)) :=
  (εH).hom ≫ inv (cofibrantToMonoidalHo.map (qCof.app (𝟙_ CofSp)))

variable (p : ℕ)

/-- `eQ p : 𝟙_ (HP p) ≅ obP p (QcF.obj 𝟙)`. -/
def eQ : 𝟙_ (HP p) ≅ obP p (QcF.obj (𝟙_ SymmetricSpectrum)) :=
  εP p ≪≫ ((qCofIsoP p).app (𝟙_ CofSp)).symm

theorem qCofIsoP_app_hom (X : CofSp) : ((qCofIsoP p).app X).hom = (obPF p).map (qCof.app X) := rfl

/-- In `HP p`, the replacement inverse `[Q𝟙]_p ⟵ [𝟙]_p` is the image of the inverse in `H`. -/
theorem toPHom_inv_qCof :
    toPHom p (inv (cofibrantToMonoidalHo.map (qCof.app (𝟙_ CofSp)))) =
      ((qCofIsoP p).app (𝟙_ CofSp)).inv := by
  symm
  refine Iso.inv_ext ?_
  rw [qCofIsoP_app_hom, ← toPHom_map, ← toPHom_comp, IsIso.hom_inv_id]
  simpa using toPHom_map p (𝟙 ((ObjectProperty.ι IsCof ⋙ QcF).obj (𝟙_ CofSp)))

/-- The `toPU` preimage of `(eQ p).hom ≫ [η_Q]_p`. -/
theorem toPU_psiQ :
    toPU p (psiQ ≫ cofibrantToMonoidalHo.map (etaQ p (𝟙_ SymmetricSpectrum))) =
      (eQ p).hom ≫ (obPF p).map (etaQ p (𝟙_ SymmetricSpectrum)) := by
  unfold toPU
  rw [← Category.assoc ((εH).inv), Iso.inv_hom_id_assoc, toPHom_comp, toPHom_map, toPHom_inv_qCof]
  simp only [eQ, Iso.trans_hom, Iso.symm_hom, Category.assoc]

theorem trueGroups_map_qCof_injective :
    Function.Injective ((trueGroups 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum))) := by
  have : IsIso ((trueGroups 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum))) :=
    trueGroups_inverts 0 _ (q_W WOmega (𝟙_ SymmetricSpectrum))
  exact (ConcreteCategory.bijective_of_isIso _).1

/-- The true `π₀` class of the replaced unit. -/
theorem hUnitEquiv_psiQ :
    hUnitEquiv (QcF.obj (𝟙_ SymmetricSpectrum)) psiQ =
      (piSeq 0).map (omegaRepη.app (cofRep.obj (𝟙_ SymmetricSpectrum)))
        (inv ((piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum))) sphereZeroClass) := by
  apply trueGroups_map_qCof_injective
  have h1 := hUnitEquiv_natural psiQ (qCof.app (𝟙_ CofSp))
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h1
  change hUnitEquiv (𝟙_ CofSp) (εH).hom = _ at h1
  rw [hUnitEquiv_unit] at h1
  refine h1.symm.trans ?_
  set z := inv ((piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum))) sphereZeroClass
  have hz : (piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum)) z = sphereZeroClass := by
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  have h2 := ConcreteCategory.congr_hom (trueGroups_naturality (cofRepπ.app (𝟙_ SymmetricSpectrum)) 0) z
  exact (congrArg (fun w => (piSeq 0).map (omegaRepη.app (𝟙_ SymmetricSpectrum)) w) hz.symm).trans h2

/-- **The identity of the `p`-local sphere represents the `p`-local unit class.** -/
theorem unitEquivP_eQ :
    unitEquivP p (𝟙_ SymmetricSpectrum) (eQ p).hom =
      (piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum)) ((symSphereStableIso 0).hom sphereClass) := by
  rw [unitEquivP_apply, ← toPU_psiQ, ← sphereZeroClass_eq]
  change (tauIso (Lc_J p _)).hom (hUnitEquiv (KL p _)
    ((toPUEquiv p (KL_local p _)).symm (toPUEquiv p (KL_local p _) _))) = _
  rw [Equiv.symm_apply_apply, hUnitEquiv_natural, hUnitEquiv_psiQ]
  set z := inv ((piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum))) sphereZeroClass
  have hz : (piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum)) z = sphereZeroClass := by
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  have h2 := ConcreteCategory.congr_hom
    (trueGroups_naturality (cofRep.map (centralUnit p (𝟙_ SymmetricSpectrum))) 0) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  change (tauIso (Lc_J p _)).hom ((trueGroups 0).map (cofRep.map (centralUnit p _))
    ((piSeq 0).map (omegaRepη.app _) z)) = _
  change _ = ((trueGroups 0).map (cofRep.map (centralUnit p _))) _ at h2
  refine (congrArg (fun w => (tauIso (Lc_J p (𝟙_ SymmetricSpectrum))).hom w) h2.symm).trans ?_
  have hI := isIso_piSeq_omegaRepη_cofRep (Lc_J p (𝟙_ SymmetricSpectrum))
  have ht : (tauIso (Lc_J p (𝟙_ SymmetricSpectrum))).hom =
      inv ((piSeq 0).map (omegaRepη.app (cofRep.obj (Lc p (𝟙_ SymmetricSpectrum))))) ≫
        (piSeq 0).map (cofRepπ.app (Lc p (𝟙_ SymmetricSpectrum))) := rfl
  rw [ht, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _ (inv _), IsIso.hom_inv_id]
  erw [ConcreteCategory.id_apply]
  have key : (piSeq 0).map (cofRep.map (centralUnit p (𝟙_ SymmetricSpectrum))) ≫
      (piSeq 0).map (cofRepπ.app (Lc p (𝟙_ SymmetricSpectrum))) =
      (piSeq 0).map (cofRepπ.app (𝟙_ SymmetricSpectrum)) ≫
        (piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, cofRepπ.naturality]
    rfl
  exact (ConcreteCategory.congr_hom key z).trans
    (congrArg (fun w => (piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum)) w) hz)

variable [Fact p.Prime]

/-- **The normalized `π₀` sends the identity class to `1`.** -/
theorem localSpherePiZeroEquiv_eQ :
    StableAdams.EtaleHomotopyType.LocalSphere.localSpherePiZeroEquiv p
      (unitEquivP p (𝟙_ SymmetricSpectrum) (eQ p).hom) = 1 := by
  rw [unitEquivP_eQ, ← sphereZeroClass_eq]
  refine (StableAdams.EtaleHomotopyType.LocalSphere.localSpherePiZeroEquiv_unit p sphereZeroClass).trans ?_
  rw [sphereZeroClass_normalized, map_one]

end StableAdams.ConnectiveComplexKTheory.CWTransport.SphereUnit
