module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V ⊣ U` between sequential and symmetric spectra: the level Quillen pair

`U = forgetSeq` is the identity on levels, so it identifies the projective level classes of a
symmetric map `q` with the sequential level classes of `U q` (`levelT_iff_forgetSeq`,
`levelF_iff_forgetSeq`, `levelW_iff_forgetSeq`).  Through the lifting correspondence of
`forgetSeqAdj : V ⊣ U`:

* `V_cof`: `V` sends maps with the left lifting property against sequential level trivial
  fibrations to projective cofibrations `genI.rlp.llp`;
* `U_rlp_genI`: `U` sends level trivial fibrations to sequential level trivial fibrations.

No assertion that `U` preserves stable weak maps of arbitrary symmetric spectra is made.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)

/-- Sequential level trivial fibrations: every level is an underlying `I`-injective map. -/
def seqLevelT : MorphismProperty Spectrum.{0} := fun _ _ f =>
  ∀ n, SSet.modelCategoryQuillen.I.rlp (PtSSet.toSSet.map (f.f n))

/-- Sequential level fibrations (`Spectrum.IsLevelFibration`). -/
def seqLevelF : MorphismProperty Spectrum.{0} := fun _ _ f => Spectrum.IsLevelFibration f

theorem levelT_iff_forgetSeq {E F : SymmetricSpectrum} (q : E ⟶ F) :
    levelT q ↔ seqLevelT (forgetSeq.map q) := Iff.rfl

theorem levelF_iff_forgetSeq {E F : SymmetricSpectrum} (q : E ⟶ F) :
    levelF q ↔ seqLevelF (forgetSeq.map q) := Iff.rfl

theorem U_rlp_genI {E F : SymmetricSpectrum} {q : E ⟶ F} (hq : genI.rlp q) :
    seqLevelT (forgetSeq.map q) :=
  (levelT_iff_forgetSeq q).1 ((rlp_genI_iff q).1 hq)

/-- **`V` preserves cofibrations** (projective level structures). -/
theorem V_cof {X Y : Spectrum.{0}} (i : X ⟶ Y) (hi : seqLevelT.llp i) :
    genI.rlp.llp (forgetSeqLeft.map i) := fun _ _ q hq =>
  (forgetSeqAdj.hasLiftingProperty_iff i q).2 (hi _ (U_rlp_genI hq))

end StableAdams.ConnectiveComplexKTheory.SymStab
