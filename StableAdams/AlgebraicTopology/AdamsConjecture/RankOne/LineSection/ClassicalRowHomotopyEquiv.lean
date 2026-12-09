module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.Topology.CWComplex.Whitehead.MappingCylinderDeformation
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CWType
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.ZeroSectionSpectrumIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private abbrev secReal (A : RigSObj.{1}) (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.obj ((A.X.sec n J).obj S)

private def weakSectionEquiv {A B : RigSObj.{1}} (f : A ⟶ B) (hf : RigSObj.IsEquiv f)
    (n : ℕ) (J : Vec n) (S : RS n) : ContinuousMap.HomotopyEquiv (secReal A n J S) (secReal B n J S) :=
  (BasedHomotopyInvariance.whitehead_cwType (RealizationCWType.hasCWType_toTop _) (RealizationCWType.hasCWType_toTop _) _
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map (f.φ n J S) (hf n J S))).choose

theorem IsZeroSectionZigzag.sectionReal_nonempty_equiv {A B : RigSObj.{1}} {e} (he : IsZeroSectionZigzag A B e)
    (n : ℕ) (J : Vec n) (S : RS n) :
    Nonempty (ContinuousMap.HomotopyEquiv (secReal A n J S) (secReal B n J S)) := by
  induction he with
  | rel f hf => exact ⟨weakSectionEquiv f hf n J S⟩
  | refl => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
private abbrev frac := arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev classicalGL := PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

/-- A chosen equivalence of the section spaces. The source and target are the
literal marked fibrant fracture and the classical localized GL row. -/
def placMarkedRFSection_classicalRealEquiv (n : ℕ) (J : Vec n) (S : RS n) :
    ContinuousMap.HomotopyEquiv (secReal (RF.obj (frac p q)) n J S) (secReal (classicalGL p) n J S) :=
  (weakSectionEquiv (ηR.app (frac p q)) (isEquiv_ηR _) n J S).symm.trans
    ((paperRFZeroLadderIso_zigzag p q hpq).sectionReal_nonempty_equiv n J S).some

end StableAdams.PLocalStableAdamsConjecture
