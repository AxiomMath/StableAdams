module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.BousfieldFriedlanderFibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V ⊣ U` against the stable model structure

With the sequential classes cofibrations `seqLevelT.llp`, Bousfield–Friedlander fibrations `seqBFFib`
and level trivial fibrations `seqLevelT`, and the stable symmetric classes of `stableModel`:

* `U_stableFib`: `U` sends stable fibrations (`J.rlp`) to BF fibrations (unconditional,
  `rlp_genJ_iff_seqBFFib`);
* `V_stableCof`: `V` sends sequential cofibrations to projective cofibrations.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory (Spectrum)

theorem U_stableFib {E B : SymmetricSpectrum} {q : E ⟶ B} (hq : J.rlp q) :
    seqBFFib (forgetSeq.map q) := (rlp_genJ_iff_seqBFFib q).1 hq

theorem V_stableCof {X Y : Spectrum.{0}} (i : X ⟶ Y) (hi : seqLevelT.llp i) :
    genI.rlp.llp (forgetSeqLeft.map i) := V_cof i hi

end StableAdams.ConnectiveComplexKTheory.SymStab
