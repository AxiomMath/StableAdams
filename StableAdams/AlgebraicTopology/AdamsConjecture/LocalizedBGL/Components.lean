module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.GradingFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.OneFactorComponents
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the literal localized GL zero Γ-space

Positive-grade sections use the realized GL simple-connectivity and finite-type
lemmas. At zero grade the actual collapsed section stays levelwise a point.
The resulting component grading is bijective without changing the localization.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Every one-factor section of the literal localized GL row is connected. -/
theorem localizedGL_one_section_connected (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) (S : RS 1) :
    (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj S).IsConnected := by
  by_cases hI : I = zv (FinPt.of 1)
  · let v : (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 I).obj S) _⦋0⦌ :=
      ((((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 I).map
        (StableAdams.SectionedFibrationClassification.RigidSubset.incl (zeroRS_le 1 S))).app (op ⦋0⦌))
          (topGL_zero_vertex eT I)
    obtain ⟨hsub, hv⟩ := lsub_componentwisePLocalization_sec p _ I S (lsub_glDiskRigidSections_zero eT I hI S) v
    let _ := hsub (op ⦋0⦌)
    let _ : SSet.Nonempty (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj S) := hv
    exact { toSubsingleton := piZero_subsingleton_of_vertices _ inferInstance }
  · exact (StableAdams.ArithmeticFractureSquare.SerreLocal.good_componentwisePLocalization_sec p eT hI S).1

/-- The literal localized GL zero-support section has at most one component. -/
theorem localizedGL_zero_piZero (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    Subsingleton (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj (zeroRS 1)).π₀ := by
  let _ := localizedGL_one_section_connected p eT I (zeroRS 1)
  exact inferInstance

/-- An actual vertex of every localized one-factor zero-support section. -/
def localizedGL_zero_vertex (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 I).obj (zeroRS 1)) _⦋0⦌ := by
  let _ := localizedGL_one_section_connected p eT I (zeroRS 1)
  exact Classical.arbitrary _

/-- The literal zeroGraded fibre of the localized GL row has at most one component. -/
theorem localizedGL_zero_fiber_piZero (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    Subsingleton ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber 1 I).π₀ := by
  let _ := localizedGL_zero_piZero p eT I
  exact (SSetW.isWeakEquivalence_of_isIso
    (zeroSectionFiberIso (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X 1 I).hom).bijective_mapπ₀.2.subsingleton

/-- The actual localized section vertex in its literal zeroGraded fibre. -/
def localizedGL_zero_fiber_vertex (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber 1 I) _⦋0⦌ :=
  (zeroSectionFiberIso (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X 1 I).hom.app (op ⦋0⦌)
    (localizedGL_zero_vertex p eT I)

/-- The actual localized zero Γ-space components are exactly their one-factor grades. -/
theorem localizedGL_zero_gradingComponent_bijective (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    Function.Bijective (gradingComponent (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded 1) :=
  gradingComponent_bijective _ 1 (localizedGL_zero_fiber_piZero p eT) (localizedGL_zero_fiber_vertex p eT)

/-- The literal localized zero Γ-space has exactly one component per natural-number rank. -/
theorem localizedGL_zero_componentRank_bijective (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    Function.Bijective (fun a => (gradingComponent
      (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded 1 a).val 1) :=
  vecOne_rank_bijective.comp (localizedGL_zero_gradingComponent_bijective p eT)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
