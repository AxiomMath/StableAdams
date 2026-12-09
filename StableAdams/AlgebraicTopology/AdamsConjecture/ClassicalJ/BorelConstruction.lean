module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.RowComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.BorelFactor
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FracQ StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.UnaryRigidBorel

variable (index : Vec 1)

private abbrev chart (support : RS 1) : (rigF (Iv index)).obj support ≅
    (fGL (Iv index 0) (decide (0 ∈ svF support.carrier))).actionCat.singNerve :=
  asIso (toFactor (Iv index) (svF support.carrier))

def borelDiagram : RS 1 ⥤ SSet.{0} where
  obj support := (fGL (Iv index 0) (decide (0 ∈ svF support.carrier))).actionCat.singNerve
  map {source target} arrow :=
    (chart index source).inv ≫ (rigF (Iv index)).map arrow ≫ (chart index target).hom
  map_id support := by
    rw [(rigF (Iv index)).map_id support, Category.id_comp]
    exact (chart index support).inv_hom_id
  map_comp := by intros; simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

def borelChart : rigF (Iv index) ≅ borelDiagram index :=
  NatIso.ofComponents (chart index) (by intros; simp only [borelDiagram, Iso.hom_inv_id_assoc])

theorem unary_row_borel_span (mark : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (positive : index ≠ zv (FinPt.of 1)) :
    ∃ (row : glMayF index ⟶ (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) mark).X.sec 1 index)
      (bundle : glMayF index ⟶ borelDiagram index ⋙ SSet.uliftFunctor.{1, 0}),
      ∀ support, SSetW.IsWeakEquivalence (row.app support) ∧
        SSetW.IsWeakEquivalence (bundle.app support) := by
  refine ⟨glMayToGUNat mark index positive,
    mayRigNat index ≫ Functor.whiskerRight (borelChart index).hom _, fun support => ⟨weq_glMayToGU _ _, ?_⟩⟩
  exact (weq_mayRigNat index support).comp (SSetW.isWeakEquivalence_of_isIso
    (f := SSet.uliftFunctor.{1, 0}.map ((borelChart index).app support).hom))

end StableAdams.PLocalStableAdamsConjecture.UnaryRigidBorel
