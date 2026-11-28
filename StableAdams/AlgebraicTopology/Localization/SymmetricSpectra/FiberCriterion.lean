module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.FiberDetection
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.PushoutProduct
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Factorization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The central (`J_p`) mapping class: cofibrations, factorization and fiber reduction

* `llp_rlp_genJp_le_WJp`: every `J_p`-cofibration lies in `W_{J_p}`.
* `exists_Jp_factorization_WJp`: every map is a projective `J_p`-cofibration in `W_{J_p}` followed by
  a `J_p`-injective map.
* `levelT_of_rlp_genJp_of_fiber_WJp`: a `J_p`-injective map (arbitrary target) whose fiber over a
  point lies in `W_{J_p}` is a level trivial fibration (central detection reduced to the fiber).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

theorem llp_rlp_genJp_le_WJp (p : ℕ) : (Jp p).rlp.llp ≤ WJp p := fun _ _ f hf Z _ hZp =>
  weak_mapPre_of_llp_rlp_genJp p f hf Z hZp

theorem exists_Jp_factorization_WJp (p : ℕ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    ∃ (Z : SymmetricSpectrum) (i : X ⟶ Z) (q : Z ⟶ Y), i ≫ q = f ∧ (Jp p).rlp.llp i ∧
      genI.rlp.llp i ∧ WJp p i ∧ (Jp p).rlp q := by
  obtain ⟨Z, i, q, h1, h2, h3, -, h5⟩ := exists_Jp_factorization p f
  exact ⟨Z, i, q, h1, h2, h3, llp_rlp_genJp_le_WJp p _ h2, h5⟩

/-- **Central detection reduces to the fiber**: a `J_p`-injective map whose fiber over a point
lies in `W_{J_p}` is a level trivial fibration. -/
theorem levelT_of_rlp_genJp_of_fiber_WJp (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : (Jp p).rlp q)
    {T P : SymmetricSpectrum} (hT : IsTerminal T) (b : T ⟶ B) (i : P ⟶ E) (t : P ⟶ T)
    (h : IsPullback i t q b) (hw : WJp p t) : levelT q := by
  have ht : (Jp p).rlp t := (Jp p).rlp.of_isPullback h hq
  have hTf : (Jp p).rlp (terminal.from T) := by
    have : IsIso (terminal.from T) := isIso_of_isTerminal hT terminalIsTerminal _
    exact MorphismProperty.rlp_of_isIso _ _
  have hlt : levelT t := levelT_of_rlp_genJp_of_WJp_of_rlp_terminal p t ht hw hTf
  refine levelT_of_rlp_genJ_of_fiber q (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hq) fun n => ?_
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := StableAdams.SectionedFibrationClassification.SymSp.Inj.plusAdj.rightAdjoint_preservesLimits
  have hTn : IsTerminal ((evSpectrum n).obj T).right :=
    IsTerminal.isTerminalObj (evSpectrum n ⋙ CategoryTheory.Under.forget (Δ[0] : SSet.{0})) T hT
  have hPn : IsPullback (lev n i) (lev n t) (lev n q) (lev n b) := h.map (levF n)
  let e0 : ((evSpectrum n).obj T).right ≅ (Δ[0] : SSet.{0}) :=
    hTn.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hb : e0.hom ≫ ((evSpectrum n).obj B).hom = ((evSpectrum n).map b).right := by
    have h0 : e0.hom ≫ ((evSpectrum n).obj T).hom = 𝟙 _ := hTn.hom_ext _ _
    rw [← Under.w ((evSpectrum n).map b), ← Category.assoc, h0, Category.id_comp]
  have hP' : IsPullback (lev n i) (lev n t ≫ e0.hom)
      ((evSpectrum n).map q).right ((evSpectrum n).obj B).hom := by
    refine IsPullback.of_iso hPn (Iso.refl _) (Iso.refl _) e0 (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simpa using hb.symm
  have e := hP'.flip.isoPullback
  have hwt : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lev n t) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hlt n)
  have h1 : terminal.from (pullback ((evSpectrum n).obj B).hom ((evSpectrum n).map q).right) =
      e.symm.hom ≫ lev n t ≫ terminal.from _ := terminal.hom_ext _ _
  rw [h1]
  haveI : IsIso (terminal.from ((levF n).obj T)) :=
    isIso_of_isTerminal hTn terminalIsTerminal _
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso e.symm.hom).comp
    (hwt.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.ConnectiveComplexKTheory.SymStab
