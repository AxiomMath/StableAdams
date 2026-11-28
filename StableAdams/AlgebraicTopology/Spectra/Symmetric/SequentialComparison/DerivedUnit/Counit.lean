module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableQuillenAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived counit of `V ⊣ U` from the derived unit

For a `J`-fibrant symmetric spectrum `E`, a sequential cofibrant replacement `q : X ⟶ U E` (a sequential
level trivial fibration), and a stable fibrant replacement `j : V X ⟶ L` (`j ∈ W_Ω`, `L` `J`-fibrant):

* `counit_extension_exists`: when `j` is a `J`-cofibration, the actual derived counit
  `ε = (homEquiv).symm q : V X ⟶ E` extends along `j` to some `ε' : L ⟶ E`;
* **`derivedCounit_WOmega_of_unit`**: if the derived unit `X ⟶ U V X ⟶ U L` at `X` is a
  Bousfield–Friedlander stable weak equivalence, then the derived counit `ε` lies in `W_Ω`. The proof uses
  the triangle identity `η_X ≫ U ε = q`, `q` level weak, two-out-of-three for sequential stable weak
  maps, detection by `U` between fibrant symmetric spectra (`WOmega_iff_U_stable_of_fibrant`) and
  `ε = j ≫ ε'`.

This is the counit half of the Quillen-equivalence argument reduced to the unit; the derived unit itself is
not proved here.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- A sequential level trivial fibration is a level weak equivalence. -/
lemma isLevelWeak_of_seqLevelT {X Y : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} {q : X ⟶ Y} (hq : seqLevelT q) :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelWeakEquivalence q :=
  fun n => StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.weak_of_rlp_I (hq n)

/-- The derived counit extends along a stable trivial cofibration into a fibrant target. -/
theorem counit_extension_exists {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E))
    {X : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (q : X ⟶ forgetSeq.obj E) {L : SymmetricSpectrum}
    (j : forgetSeqLeft.obj X ⟶ L) (hj : J.rlp.llp j) :
    ∃ ε' : L ⟶ E, j ≫ ε' = (forgetSeqAdj.homEquiv _ _).symm q := by
  have := hj _ hE
  have sq : CommSq ((forgetSeqAdj.homEquiv _ _).symm q) j (terminal.from E) (terminal.from L) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **The derived counit is a stable equivalence once the derived unit is.** -/
theorem derivedCounit_WOmega_of_unit {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E))
    {X : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (q : X ⟶ forgetSeq.obj E) (hq : seqLevelT q)
    {L : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (j : forgetSeqLeft.obj X ⟶ L)
    (hj : WOmega j) (ε' : L ⟶ E) (hε : j ≫ ε' = (forgetSeqAdj.homEquiv _ _).symm q)
    (hunit : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence
      (forgetSeqAdj.unit.app X ≫ forgetSeq.map j)) :
    WOmega ((forgetSeqAdj.homEquiv _ _).symm q) := by
  have htri : (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) ≫ forgetSeq.map ε' = q := by
    rw [Category.assoc, ← Functor.map_comp, hε]
    exact ((forgetSeqAdj.homEquiv_unit X E _).symm).trans (Equiv.apply_symm_apply _ q)
  have hqs : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence q :=
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence (isLevelWeak_of_seqLevelT hq)
  have hε' : WOmega ε' := (WOmega_iff_U_stable_of_fibrant ε' hL hE).2
    (StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence.of_comp_right hunit (htri ▸ hqs))
  rw [← hε]
  exact WOmega.comp_mem _ _ hj hε'

end

end StableAdams.ConnectiveComplexKTheory.SymStab
