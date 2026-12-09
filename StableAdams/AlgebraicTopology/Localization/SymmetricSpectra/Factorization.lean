module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.PushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The central (`J_p`) projectivity and factorization

* `rlp_I_cornerMap_of_levelT`: for a level trivial fibration `q`, every projective-cofibration corner
  `Map(i, q)` is trivial (projective SM7).
* `rlp_genJp_of_levelT`: level trivial fibrations are `J_p`-injective (`rlp_genJp_iff`).
* `llp_rlp_genJp_le_llp_rlp_genI`: `J_p`-cofibrations are projective cofibrations.
* `exists_Jp_factorization`: the actual small-object factorization for `J_p`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Level trivial fibrations are level fibrations and level weak. -/
lemma levelF_levelW_of_levelT {E B : SymmetricSpectrum} {q : E ⟶ B} (hq : levelT q) :
    levelF q ∧ levelW q :=
  ⟨fun n => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_rlp_J _ (hq n),
    fun n => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hq n)⟩

/-- For a level trivial fibration `q`, every projective-cofibration corner `Map(i, q)` is trivial
(projective SM7). -/
lemma rlp_I_cornerMap_of_levelT {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (hi : genI.rlp.llp i)
    (q : E ⟶ B) (hq : levelT q) : SSet.modelCategoryQuillen.I.rlp (cornerMap i q) := by
  obtain ⟨hF, hW⟩ := levelF_levelW_of_levelT hq
  exact (sm7 i hi q hF (Functor.PullbackObjObj.ofHasPullback MapG i q)).2.2 hW

/-- **Level trivial fibrations are `J_p`-injective.** -/
theorem rlp_genJp_of_levelT (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : levelT q) :
    (Jp p).rlp q := by
  refine (rlp_genJp_iff p q).2 ⟨((rlp_genJ_iff q).1 (rlp_genJ_of_levelT q hq)), fun n s => ?_⟩
  exact rlp_I_cornerMap_of_levelT _ (cylIncl_cof _ (free_cof_initial n _) (free_cof_initial n _)) q hq

/-- **Every `J_p`-cofibration is a projective cofibration.** -/
theorem llp_rlp_genJp_le_llp_rlp_genI (p : ℕ) : (Jp p).rlp.llp ≤ genI.rlp.llp :=
  MorphismProperty.antitone_llp fun _ _ q hq => rlp_genJp_of_levelT p q ((rlp_genI_iff q).1 hq)

/-- **The central small-object factorization**: every map factors as a projective
`J_p`-cofibration, weak in the `J_p`-fibrant mapping class, followed by a `J_p`-injective map. -/
theorem exists_Jp_factorization (p : ℕ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    ∃ (Z : SymmetricSpectrum) (i : X ⟶ Z) (q : Z ⟶ Y), i ≫ q = f ∧ (Jp p).rlp.llp i ∧
      genI.rlp.llp i ∧
      (∀ W : SymmetricSpectrum, (Jp p).rlp (terminal.from W) →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre i W).right) ∧ (Jp p).rlp q := by
  let h := factorizationData ((genJp p).rlp.llp) ((genJp p).rlp) f
  exact ⟨h.Z, h.i, h.p, h.fac, h.hi, llp_rlp_genJp_le_llp_rlp_genI p _ h.hi,
    fun W hW => weak_mapPre_of_llp_rlp_genJp p h.i h.hi W hW, h.hp⟩

end StableAdams.ConnectiveComplexKTheory.SymStab
