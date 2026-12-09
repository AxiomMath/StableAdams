module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SuspensionStability
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.ConeInclusionCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FiveLemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual sequential-to-symmetric `V ⊣ U` derived unit and counit, unconditionally

* `vZeroTerminal`: `V 0` is terminal (it is initial, and initial symmetric spectra are terminal);
* `coneIncl_levelMono`: `V(coneIncl Y)` is a level monomorphism for strictly cofibrant `Y`
  (`coneIncl_cof`, `V` left Quillen);
* **`suspStab`**: `DesuspAssembly.SuspStab` holds — for every strictly cofibrant `Y` the literal fibre
  map `UnitDesusp.kAc Y` lies in `W_Ω`: the `V`-image of the actual suspension cofibre square maps to the
  fibre/cofibre square of the `J`-fibration `(fac Y).p` by `(kAc, fac.i, kQc)`, with `fac.i` a `J`-cofibration
  and `kQc ≫ cofiberComparison = jD` (cofiber comparison), and `WOmega_of_cofiberMap`;

* **`derivedUnit_cofibrant`**: the actual derived unit at every strictly cofibrant sequential spectrum;
* **`derivedCounit`**: the actual derived counit `(forgetSeqAdj.homEquiv _ _).symm q` at every `J`-fibrant
  symmetric spectrum and strictly cofibrant level-trivial replacement `q` lies in `W_Ω`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.VUEquiv

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp
open StableAdams.ConnectiveComplexKTheory.SymStab.UnitDesusp

attribute [-instance] CategoryTheory.catToReflQuiver

/-- `V 0` is terminal. -/
def vZeroTerminal : IsTerminal (forgetSeqLeft.obj (Spectrum.zero : Spectrum.{0})) :=
  (freeZero_isTerminal (K := ⊥_ PointedSSet.{0}) initialIsInitial).ofIso
    ((freeZero_isInitial (K := ⊥_ PointedSSet.{0}) initialIsInitial).uniqueUpToIso vZeroInitial)

theorem coneIncl_levelMono (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) :
    levelMono (forgetSeqLeft.map (coneIncl Y)) :=
  genI_cof_levelMono _ (V_cof _ (seqLevelT_llp_of_isStrictCofibration _ (ConeCof.coneIncl_cof Y hY)))

/-- **Symmetric suspension stability for the literal fibre map `kAc`.** -/
theorem suspStab : DesuspAssembly.SuspStab := fun Y hY => by
  have hb : WOmega (fac Y).i := llp_rlp_genJ_le_WOmega _ (fac Y).hi
  have hjD : WOmega (jD Y) := llp_rlp_genJ_le_WOmega _ (jRepη_llp _)
  have hcc : WOmega (cofiberComparison (fac Y).p) := cofiberComparisonInput (fac Y).p (fac Y).hp
  have hd : WOmega (kQc Y) := WOmega.of_postcomp (kQc Y) (cofiberComparison (fac Y).p) hcc
    (by rw [kQc_comp]; exact hjD)
  exact SymFive.WOmega_of_cofiberMap (coneIncl_levelMono Y hY) (fst_levelMono _) (hPV Y).flip
    (IsPushout.of_hasPushout _ _) vZeroTerminal terminalIsTerminal (kAc Y) (fac Y).i (kQc Y)
    (kAc_fst Y).symm (kQc_inr Y).symm hb hd

/-- **The derived unit at every strictly cofibrant sequential spectrum.** -/
theorem derivedUnit_cofibrant {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) :
    UnitAsm.DerivedUnit X :=
  DesuspAssembly.derivedUnit_cofibrant_of_stab suspStab hX

/-- **The derived counit at every `J`-fibrant symmetric spectrum.** -/
theorem derivedCounit {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E)) {X : Spectrum.{0}}
    (q : X ⟶ forgetSeq.obj E) (hX : Spectrum.IsStrictCofibration (initial.to X)) (hq : seqLevelT q) :
    WOmega ((forgetSeqAdj.homEquiv _ _).symm q) :=
  DesuspAssembly.derivedCounit_of_stab suspStab hE q hX hq

end StableAdams.ConnectiveComplexKTheory.SymStab.VUEquiv
