module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.FreeSummandSquares
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

theorem tau_triangle (K : PointedSSet.{0}) :
    tau ▷ K ≫ (α_ (Sph 1) (𝟙_ PointedSSet.{0}) K).hom ≫
      Sph 1 ◁ (λ_ K).hom = t1 ▷ K := by
  rw [tau, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange,
    ← Category.assoc, triangle_assoc_comp_right_inv]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

theorem lamK_formula (n : ℕ) (K : PointedSSet.{0}) :
    lamK n K = (freeSpectrum (n + 1)).map (t1 ▷ K) ≫ VEnr.shP n K := by
  change (freeSmashIso (n + 1) PointedSSet.circle K).inv ≫
    lam n ▷ (freeSpectrum 0).obj K ≫
    (freeSmashIso n (𝟙_ PointedSSet.{0}) K).hom ≫
    (freeSpectrum n).map (λ_ K).hom = _
  rw [← Category.assoc (lam n ▷ _), lam_freeSmash, Category.assoc,
    Iso.inv_hom_id_assoc, Category.assoc, VEnr.shP_natural,
    ← Functor.map_comp_assoc, Category.assoc, tau_triangle]

theorem lamK_adjunct (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum n).obj K ⟶ E) :
    (freeSpectrumAdj (n + 1)).homEquiv _ E (lamK n K ≫ f) =
      PointedSSet.circle ◁ ((freeSpectrumAdj n).homEquiv K E f) ≫ circStruct E n := by
  rw [lamK_formula, Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, VEnr.homEquiv_shP]
  change t1 ▷ K ≫ (Sph 1 ◁ (freeSpectrumAdj n).unit.app K ≫
    sStr ((freeSpectrum n).obj K) n) ≫ (evSpectrum (n + 1)).map f = _
  have hn : sStr ((freeSpectrum n).obj K) n ≫ (evSpectrum (n + 1)).map f =
      Sph 1 ◁ (evSpectrum n).map f ≫ sStr E n := seqStructure_natural f n
  simp only [Category.assoc]
  rw [hn,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Adjunction.homEquiv_unit,
    ← whisker_exchange_assoc]
  rfl

end StableAdams.EilenbergMacLanePiZero
