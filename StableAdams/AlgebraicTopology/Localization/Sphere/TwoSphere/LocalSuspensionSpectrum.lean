module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.DoubleSuspensionUnit
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWH
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.UniformSpace.Uniformizable
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationUnit
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.HomotopyInvarianceCGWH
public import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
public import StableAdams.Topology.CWComplex.Attachment.DiskAttachment
public import StableAdams.Topology.CWComplex.CellularApproximation.Telescope
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology
open StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.CWCat RelCWComplex

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

abbrev localizedSphere (prime : ℕ) [Fact prime.Prime] : PtCGWH.{0} :=
  lsCGWH (Spos prime) originalSphere

set_option maxHeartbeats 800000 in
open StableAdams.ArithmeticFractureSquare.CWHEP (diskBase diskCell diskCell_of_norm_eq_one) in
theorem originalSphere_hasPointedCWType : HasPointedCWType originalSphere originalSphere.pt := by
  letI : CWComplex (Set.univ : Set PUnit.{1}) := CWComplex.ofDiscreteTopology
  let attaching : PUnit.{1} → C(Metric.sphere (0 : Fin 2 → ℝ) 1, PUnit.{1}) :=
    fun _ => ContinuousMap.const _ PUnit.unit
  have zeroCell : PUnit.unit ∈ (skeletonLT (Set.univ : Set PUnit.{1}) 2 : Set PUnit.{1}) := by
    apply CWComplex.mem_skeletonLT_iff.mpr
    refine ⟨0, by norm_num, ⟨PUnit.unit, Set.mem_univ _⟩, ![], ?_, rfl⟩
    rw [← eq_nil_of_fin_zero 0]
    exact Metric.mem_ball_self zero_lt_one
  have cellular : ∀ index, Set.range (attaching index) ⊆
      (skeletonLT (Set.univ : Set PUnit.{1}) (2 : ℕ∞) : Set PUnit.{1}) := by
    rintro index _ ⟨point, rfl⟩
    exact zeroCell
  let homeo := cubeSphereHomeomorphDiskAttach 2
  have atBase : homeo (sphereBase 2) = diskBase (n := fun _ => 2) attaching PUnit.unit := by
    change diskCell (n := fun _ => 2) attaching PUnit.unit (ballPt 2 (cubeCorner 2)) = _
    exact diskCell_of_norm_eq_one (n := fun _ => 2) attaching PUnit.unit _
      (norm_toBall_eq_one 2 (cubeCorner_mem 2))
  exact hasPointedCWType_of_homeomorph
    (hasPointedCWType_of_cw (diskAttachCW (n := fun _ => 2) attaching cellular)
      (diskBase (n := fun _ => 2) attaching PUnit.unit))
    homeo.symm ((congrArg homeo.symm atBase).symm.trans (homeo.symm_apply_apply _))

def originalEtaIso (prime : ℕ) [Fact prime.Prime] :
    (sigmaP prime).obj originalSphere ≅ (sigmaP prime).obj (localizedSphere prime) := by
  letI := StableAdams.PLocalPicardGroup.EtaAssembly.sigmaP_etaCGWH_isIso prime (Spos prime) le_rfl originalSphere
  exact asIso ((sigmaP prime).map (etaCGWH (Spos prime) originalSphere))

theorem originalEtaIso_hom (prime : ℕ) [Fact prime.Prime] :
    (originalEtaIso prime).hom = (sigmaP prime).map (etaCGWH (Spos prime) originalSphere) := rfl

def basedForward {Source Target : PtCGWH.{0}}
    (model : BasedHomotopyEquiv Source Target Source.pt Target.pt) : Source ⟶ Target :=
  ⟨model.toFun, model.map_base⟩

def basedInverse {Source Target : PtCGWH.{0}}
    (model : BasedHomotopyEquiv Source Target Source.pt Target.pt) : Target ⟶ Source :=
  ⟨model.invFun, model.inv_map_base⟩

def derivedModelIso (prime : ℕ) {Source Target : PtCGWH.{0}}
    (model : BasedHomotopyEquiv Source Target Source.pt Target.pt) :
    (sigmaP prime).obj Source ≅ (sigmaP prime).obj Target where
  hom := (sigmaP prime).map (basedForward model)
  inv := (sigmaP prime).map (basedInverse model)
  hom_inv_id := by
    let derived := sigmaP prime
    change derived.map (basedForward model) ≫ derived.map (basedInverse model) = _
    rw [← derived.map_comp, ← derived.map_id Source]
    exact sigmaP_map_eq_of_rel prime (forward := basedForward model ≫ basedInverse model)
      (backward := 𝟙 Source) model.left
  inv_hom_id := by
    let derived := sigmaP prime
    change derived.map (basedInverse model) ≫ derived.map (basedForward model) = _
    rw [← derived.map_comp, ← derived.map_id Target]
    exact sigmaP_map_eq_of_rel prime (forward := basedInverse model ≫ basedForward model)
      (backward := 𝟙 Target) model.right

def specifiedComparison (prime : ℕ) [Fact prime.Prime] {Source : PtCGWH.{0}}
    (model : BasedHomotopyEquiv Source (localizedSphere prime) Source.pt (localizedSphere prime).pt) :
    (sigmaP prime).obj Source ≅ obP prime (SA (SA (𝟙_ CofSp))) :=
  derivedModelIso prime model ≪≫ (originalEtaIso prime).symm ≪≫ theta2 prime

theorem specifiedComparison_hom (prime : ℕ) [Fact prime.Prime] {Source : PtCGWH.{0}}
    (model : BasedHomotopyEquiv Source (localizedSphere prime) Source.pt (localizedSphere prime).pt) :
    (specifiedComparison prime model).hom = (sigmaP prime).map (basedForward model) ≫
      (originalEtaIso prime).inv ≫ (theta2 prime).hom := by
  simp only [specifiedComparison, derivedModelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
