module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.GradingFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CospanHomotopyPullback
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of localized GL grading fibres

The literal arithmetic localization has simply connected one-factor sections.
Zero grade uses its inhabited levelwise singleton section; positive grades use
the actual GL simple-connectivity and finite-type localization theorem.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Every actual one-factor localized GL section has simply connected realization. -/
theorem localizedGL_one_section_simplyConnected (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) (S : RS 1) :
    SimplyConnectedSpace
      (SSet.toTop.obj (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj S)) := by
  by_cases hI : I = zv (FinPt.of 1)
  · let v : (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 I).obj S) _⦋0⦌ :=
      ((((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 I).map
        (StableAdams.SectionedFibrationClassification.RigidSubset.incl (zeroRS_le 1 S))).app (op ⦋0⦌))
          (topGL_zero_vertex eT I)
    obtain ⟨hsub, hv⟩ := lsub_componentwisePLocalization_sec p _ I S (lsub_glDiskRigidSections_zero eT I hI S) v
    let Z := ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj S
    let _ : Subsingleton (SSet.toTop.obj Z) :=
      StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub Z hsub hv.some
    let _ : Nonempty (SSet.toTop.obj Z) :=
      ⟨StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.realPt Z hsub hv.some⟩
    exact inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj Z))
  · exact (StableAdams.ArithmeticFractureSquare.SerreLocal.good_componentwisePLocalization_sec p eT hI S).2.1

/-- The literal localized zero grading fibre is simply connected, at every one-factor grade. -/
theorem localizedGL_zero_fiber_simplyConnected (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    SimplyConnectedSpace
      (SSet.toTop.obj ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber 1 I)) := by
  let _ := localizedGL_one_section_simplyConnected p eT I (zeroRS 1)
  exact StableAdams.ArithmeticFractureSquare.ModP.Et.simplyConnected_of_weakHE
    (SSetW.isWeakEquivalence_of_isIso
      (zeroSectionFiberIso (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X 1 I).inv)

/-- The first homotopy group of an actual localized zero grading fibre is trivial at any basepoint. -/
theorem localizedGL_zero_fiber_piOne_subsingleton (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1)
    (x : SSet.toTop.obj ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber 1 I)) :
    Subsingleton (HomotopyGroup (Fin 1)
      (SSet.toTop.obj ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber 1 I)) x) := by
  let _ := localizedGL_zero_fiber_simplyConnected p eT I
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected x

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
