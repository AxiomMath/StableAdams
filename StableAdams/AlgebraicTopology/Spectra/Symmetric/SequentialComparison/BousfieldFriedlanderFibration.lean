module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.ArbitraryTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential Bousfield–Friedlander fibration interface

For a map `g : E ⟶ F` of retained sequential spectra:

* `seqAdj_comm`: the curried structure maps `E_n ⟶ M(C, E_{n+1})` are natural;
* `seqAdjSquareHC g n`: the adjoint structure square of `g` in level `n` is homotopy cartesian;
* `seqBFFib`: level fibrations all of whose adjoint structure squares are homotopy cartesian (the
  Bousfield–Friedlander stable fibrations of sequential spectra).

For an actual map `q` of symmetric spectra:

* **`isAdjSquareHC_iff_seq`**: the symmetric adjoint square of `q` (the circle of `PointedSSet`) is homotopy cartesian
  iff the sequential one of `U q` is, transported along the `theta` comparison;
* **`rlp_genJ_iff_seqBFFib`**: `q` is `J`-injective iff `U q` is a sequential BF fibration (any
  target; no semistability or connectivity hypothesis).
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)

lemma seqAdj_comm {E F : Spectrum.{0}} (g : E ⟶ F) (n : ℕ) :
    PtSSet.curryEquiv (E.σ n) ≫ PtSSet.mapObjMap (g.f (n + 1)) =
      g.f n ≫ PtSSet.curryEquiv (F.σ n) := by
  rw [← PtSSet.curry_comp, g.comm, PtSSet.curry_smashMap_comp]

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- The sequential adjoint structure square of `g` in level `n` is homotopy cartesian. -/
def seqAdjSquareHC {E F : Spectrum.{0}} (g : E ⟶ F) (n : ℕ) : Prop :=
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
    (PtSSet.toSSet.map (PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle) (g.f (n + 1))))
    (PtSSet.toSSet.map (PtSSet.curryEquiv (F.σ n)))
    (PtSSet.toSSet.map (PtSSet.curryEquiv (E.σ n))) (PtSSet.toSSet.map (g.f n))
    (by rw [← Functor.map_comp, ← Functor.map_comp, seqAdj_comm])

/-- Sequential Bousfield–Friedlander stable fibrations. -/
def seqBFFib : MorphismProperty Spectrum.{0} := fun _ _ g =>
  Spectrum.IsLevelFibration g ∧ ∀ n, seqAdjSquareHC g n

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **The symmetric and sequential adjoint squares agree.** -/
theorem isAdjSquareHC_iff_seq {E B : SymmetricSpectrum} (q : E ⟶ B) (n : ℕ) :
    IsAdjSquareHC q n ↔ seqAdjSquareHC (forgetSeq.map q) n :=
  hc_congr_iso _ _ _ _ _ _ _ _ _ _
    (theta ((evSpectrum (n + 1)).obj E)) (𝟙 _) (theta ((evSpectrum (n + 1)).obj B)) (𝟙 _)
    (theta_natural ((evSpectrum (n + 1)).map q))
    ((adjStruct_theta B n).trans (Category.id_comp _).symm)
    ((adjStruct_theta E n).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (@StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _ _ _ (isIso_theta _))
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (@StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _ _ _ (isIso_theta _))
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)

/-- **`J`-fibrations are exactly the maps whose underlying sequential map is a BF fibration.** -/
theorem rlp_genJ_iff_seqBFFib {E B : SymmetricSpectrum} (q : E ⟶ B) :
    J.rlp q ↔ seqBFFib (forgetSeq.map q) := by
  rw [rlp_genJ_iff_hc]
  exact and_congr (levelF_iff_forgetSeq q) (forall_congr' fun n => isAdjSquareHC_iff_seq q n)

end StableAdams.ConnectiveComplexKTheory.SymStab
