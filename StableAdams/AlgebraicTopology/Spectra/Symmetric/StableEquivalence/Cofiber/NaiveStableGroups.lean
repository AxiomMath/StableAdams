module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.OfTrivialCofiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.PiZeroCriterion
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naive stable groups of cofibres and the reduction of the raw `π^{seq}`-criterion

Let `i : P ⟶ E` be a level monomorphism of symmetric spectra, `T` terminal and
`C = E ⊔_P T` its cofibre.

* `forgetSeq_isPushout_level`, `forgetSeq_mono_level`: `U = forgetSeq` sends a pushout square of
  symmetric spectra to a levelwise pushout square of retained pointed simplicial sets, and a level
  monomorphism to a levelwise monomorphism.
* `isZero_forgetSeq_terminal`: `U T` is a zero spectrum (`U` is a right adjoint).
* **`subsingleton_piSeq_cofiber`**: if `i` induces isomorphisms on every `π_q^{seq} U(-)`, then
  every `π_q^{seq} U C` is trivial (Mayer–Vietoris exactness
  `seq_exact₁`, `seq_exact₂`, `seq_exact₃` with the original maps; no Kan or connectivity hypothesis).
* `PiSeqBridge`: for every level-Kan `C` with all `π_q^{seq} U C` trivial, `R^∞ C` is level
  contractible. **`WOmega_of_piSeq_of_bridge`**: given `PiSeqBridge`, every map of symmetric spectra
  inducing isomorphisms on all `π_q^{seq}` lies in `W_Ω` (injective-model factorization `f = p ∘ m`,
  the cofibre of `m`, `WOmega_of_RInf_levelW`, `WOmega_of_cofiber_trivial`). Only the
  implication is claimed; the converse is false.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

variable {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C} {c : T ⟶ C}

/-- `U` sends pushout squares to levelwise pushout squares. -/
theorem forgetSeq_isPushout_level {W X Y Z : SymmetricSpectrum} {a : W ⟶ X} {b : W ⟶ Y}
    {u : X ⟶ Z} {v : Y ⟶ Z} (h : IsPushout a b u v) (n : ℕ) :
    IsPushout ((forgetSeq.map a).f n) ((forgetSeq.map b).f n) ((forgetSeq.map u).f n)
      ((forgetSeq.map v).f n) :=
  (h.map (evSpectrum n)).map PointedSSet.toSimplicialPointed

/-- `U` sends level monomorphisms to levelwise monomorphisms. -/
theorem forgetSeq_mono_level {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : levelMono f) (n : ℕ) :
    Mono (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map ((forgetSeq.map f).f n)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  have h := (NatTrans.mono_iff_mono_app _).1 (hf n) k
  rw [mono_iff_injective] at h
  exact fun a b hab => h hab

/-- `U` of a terminal spectrum is a zero spectrum. -/
theorem isZero_forgetSeq_terminal (hT : IsTerminal T) : IsZero (forgetSeq.obj T) := by
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hU : IsTerminal (forgetSeq.obj T) := hT.isTerminalObj forgetSeq T
  exact StableAdams.GammaSpaceHomotopyTheory.Spectrum.isZero_zero.of_iso (hU.uniqueUpToIso StableAdams.GammaSpaceHomotopyTheory.Spectrum.isTerminalZero)

/-- **The cofibre of a `π^{seq}`-isomorphic level monomorphism has trivial naive groups.** -/
theorem subsingleton_piSeq_cofiber (hi : levelMono i) (h : IsPushout i t j c) (hT : IsTerminal T)
    (hiso : ∀ q : ℤ, IsIso ((piSeq q).map i)) (q : ℤ) :
    Subsingleton (ToType ((piSeq q).obj C)) := by
  have hpo := forgetSeq_isPushout_level h.flip
  have hw : forgetSeq.map i ≫ forgetSeq.map j = forgetSeq.map t ≫ forgetSeq.map c := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  haveI := forgetSeq_mono_level hi
  have hZ := isZero_forgetSeq_terminal hT
  have hTs : ∀ r, Subsingleton (ToType ((forgetSeq.obj T).stableHomotopyGroup r)) :=
    fun r => StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.subsingleton_stableHomotopyGroup_of_isZero hZ r
  have hinj : ∀ r, Function.Injective (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map i) r).hom :=
    fun r => ((ConcreteCategory.isIso_iff_bijective _).1 (hiso r)).1
  have hsurj : ∀ r, Function.Surjective (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map i) r).hom :=
    fun r => ((ConcreteCategory.isIso_iff_bijective _).1 (hiso r)).2
  refine ⟨fun d d' => ?_⟩
  suffices hz : ∀ d : ToType ((forgetSeq.obj C).stableHomotopyGroup q), d = 0 from
    (hz d).trans (hz d').symm
  intro d
  have e1 := StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.seq_exact₁ (forgetSeq.map i) (forgetSeq.map t) (forgetSeq.map c)
    (forgetSeq.map j) hpo hw q
  have e2 := StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.seq_exact₂ (forgetSeq.map i) (forgetSeq.map t) (forgetSeq.map c)
    (forgetSeq.map j) hpo hw q
  have e3 := StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.seq_exact₃ (forgetSeq.map i) (forgetSeq.map t) (forgetSeq.map c)
    (forgetSeq.map j) hpo hw q
  -- the connecting image of `d` vanishes
  have hδ : StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.deltaSeq (forgetSeq.map i) (forgetSeq.map t) (forgetSeq.map c)
      (forgetSeq.map j) hpo hw q d = 0 := by
    have h3 := (e3 (StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.deltaSeq (forgetSeq.map i) (forgetSeq.map t)
      (forgetSeq.map c) (forgetSeq.map j) hpo hw q d)).2 ⟨d, rfl⟩
    have h31 := congrArg Prod.fst h3
    apply hinj (q - 1)
    rw [map_zero]
    exact h31
  obtain ⟨⟨b, c'⟩, hbc⟩ := (e2 d).1 hδ
  obtain ⟨a, rfl⟩ := hsurj q b
  have h1 := (e1 (StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.phiSeq (forgetSeq.map i) (forgetSeq.map t) q a)).2 ⟨a, rfl⟩
  rw [← hbc]
  change (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map j) q).hom
      ((StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map i) q).hom a) +
    (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map c) q).hom c' = 0
  change (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map j) q).hom
      ((StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map i) q).hom a) +
    (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map c) q).hom
      (-(StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map t) q).hom a) = 0 at h1
  rw [Subsingleton.elim c' (-(StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (forgetSeq.map t) q).hom a)]
  exact h1

/-- The remaining comparison: naive stable triviality forces level contractibility of `R^∞`. -/
def PiSeqBridge : Prop :=
  ∀ C : SymmetricSpectrum, IsLevelKan C → (∀ q : ℤ, Subsingleton (ToType ((piSeq q).obj C))) →
    levelW (terminal.from (RInf C))

/-- **Reduction of the raw criterion.** Given `PiSeqBridge`, every `π^{seq}`-isomorphism of
symmetric spectra is a stable equivalence. -/
theorem WOmega_of_piSeq_of_bridge (hB : PiSeqBridge) {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hf : ∀ q : ℤ, IsIso ((piSeq q).map f)) : WOmega f := by
  letI := injLevelModel
  let F := MorphismProperty.factorizationData (cofibrations SymmetricSpectrum)
    (trivialFibrations SymmetricSpectrum) f
  have hm : levelMono F.i := (HomotopicalAlgebra.cofibration_iff F.i).1 ⟨F.hi⟩
  have hp : levelW F.p := (HomotopicalAlgebra.weakEquivalence_iff F.p).1 ⟨F.hp.2⟩
  have hmiso : ∀ q : ℤ, IsIso ((piSeq q).map F.i) := fun q => by
    have := isIso_piSeq_of_levelW hp q
    have h2 : IsIso ((piSeq q).map F.i ≫ (piSeq q).map F.p) := by
      rw [← Functor.map_comp, F.fac]; exact hf q
    exact IsIso.of_isIso_comp_right _ ((piSeq q).map F.p)
  -- the cofibre of `m`
  let t := terminal.from X
  let C := pushout F.i t
  have hpo : IsPushout F.i t (pushout.inl F.i t) (pushout.inr F.i t) := IsPushout.of_hasPushout _ _
  have hC := subsingleton_piSeq_cofiber hm hpo terminalIsTerminal hmiso
  obtain ⟨C', e, -, he, hC'⟩ := injLevel_replacement C
  have hC'K : IsLevelKan C' := IsInjectiveFibrant.isLevelKan hC'
  have hC's : ∀ q : ℤ, Subsingleton (ToType ((piSeq q).obj C')) := fun q => by
    have := isIso_piSeq_of_levelW he q
    have hb := (ConcreteCategory.isIso_iff_bijective ((piSeq q).map e)).1 this
    exact ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hb.2 a
      obtain ⟨b', rfl⟩ := hb.2 b
      rw [Subsingleton.elim (h := hC q) a' b']⟩
  have hR := hB C' hC'K hC's
  have hC'T : WOmega (terminal.from C') := WOmega_of_RInf_levelW _ terminalIsTerminal hR
  have hCT : WOmega (terminal.from C) := by
    rw [show terminal.from C = e ≫ terminal.from C' from terminal.hom_ext _ _]
    exact WOmega.comp_mem _ _ (levelW_le_WOmega _ he) hC'T
  have : IsIso (terminal.from (⊤_ SymmetricSpectrum)) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  have hc : WOmega (pushout.inr F.i t) := WOmega.of_postcomp _ (terminal.from C) hCT
    (by rw [show pushout.inr F.i t ≫ terminal.from C = terminal.from _ from terminal.hom_ext _ _]
        exact WOmega.of_iso (asIso (terminal.from (⊤_ SymmetricSpectrum))))
  have hmw : WOmega F.i := WOmega_of_cofiber_trivial hm hpo terminalIsTerminal hc
  rw [← F.fac]
  exact WOmega.comp_mem _ _ hmw (levelW_le_WOmega _ hp)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
