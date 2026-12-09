module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.IntegralRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.GradedComparison
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

private abbrev Q := RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q
private abbrev rowZero (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) : GradedGamma.{1} :=
  (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e)).X.zeroGraded

private def derivedZeroRank (G : GradedGamma.{1}) :=
  Q.map (zeroSpectrumIntegralRank G)

private def derivedZeroIso {G H : GradedGamma.{1}} (g : GradedHom G H)
    (hw : GammaSpace.IsLevelWeakEquivalence g.f.hom) :
    Q.obj G.E.nabla ≅ Q.obj H.E.nabla :=
  Localization.isoOfHom Q RelativeCategoryHammocks.stableWeakEquivalences (GammaSpace.nablaMap g.f)
    (RelativeCategoryHammocks.levelWeak_le_stableWeak (zeroSpectrumLeg_weak g hw))

private theorem derivedZeroIso_rank {G H : GradedGamma.{1}} (g : GradedHom G H)
    (hw : GammaSpace.IsLevelWeakEquivalence g.f.hom) :
    (derivedZeroIso g hw).hom ≫ derivedZeroRank H = derivedZeroRank G := by
  change Q.map (GammaSpace.nablaMap g.f) ≫ Q.map (zeroSpectrumIntegralRank H) =
    Q.map (zeroSpectrumIntegralRank G)
  rw [← Q.map_comp, zeroSpectrumIntegralRank_natural]

private theorem derivedZeroIso_inv_rank {G H : GradedGamma.{1}} (g : GradedHom G H)
    (hw : GammaSpace.IsLevelWeakEquivalence g.f.hom) :
    (derivedZeroIso g hw).inv ≫ derivedZeroRank G = derivedZeroRank H := by
  rw [Iso.inv_comp_eq, derivedZeroIso_rank]

def derivedRowZeroToBLoc (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    Q.obj (rowZero p e).E.nabla ≅ Q.obj (liftedBLocGraded p).E.nabla :=
  (derivedZeroIso (localizedZTWeakRowZero p e) (localizedZTWeakRowZero_levelWeak p e)).symm ≪≫
    derivedZeroIso (localizedZTWeakBGLNatZero p) (localizedZTWeakBGLNatZero_levelWeak p) ≪≫
    (derivedZeroIso (liftedBLocToZero p) (liftedBLocToZero_levelWeak p)).symm

theorem derivedRowZeroToBLoc_rank (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    (derivedRowZeroToBLoc p e).hom ≫ Q.map (zeroSpectrumIntegralRank (liftedBLocGraded p)) =
      Q.map (zeroSpectrumIntegralRank (rowZero p e)) := by
  change (derivedRowZeroToBLoc p e).hom ≫ derivedZeroRank (liftedBLocGraded p) =
    derivedZeroRank (rowZero p e)
  simp only [derivedRowZeroToBLoc, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    derivedZeroIso_inv_rank, derivedZeroIso_rank]

end StableAdams.ArithmeticFractureSquare.Coherent
