module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.OfCofiberComparison
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Delooping
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FiberCriterion
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Factorization
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Retracts
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The central (`J_p`-local) cofiber criterion, `R3_p` and the central model structure

The degree-zero delooping and the positive-degree cofiber argument are generic in the test object,
so the stable (`W_Ω`) arguments transfer to `W_{J_p}` once the delooping target
is shown to be `J_p`-fibrant (`deloopTarget_rlp_Jp`, from `rlp_Jp_ihom_of_cof` and level invariance of
`J_p`-fibrancy):

* **`WJp_of_cofiber`**, **`WJp_fibre_of_cofiber_comparison`**,
  **`levelT_of_rlp_genJp_of_cofiberComparison`**;
* `CofiberComparisonInputP p`: the central residual input (cofiber comparisons of `J_p`-injective maps
  lie in `W_{J_p}`), a named proposition, not assumed;
* **`rlp_genJp_inf_WJp_eq`**, **`llp_rlp_genJp_eq`**, **`centralModel`** (cofibrations
  `genI.rlp.llp`, fibrations `(Jp p).rlp`, weak equivalences `W_{J_p}`).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

noncomputable section

/-- The delooping target of a `J_p`-fibrant `Z`, and its `[F₀∂Δ[1], -]`, are `J_p`-fibrant. -/
theorem deloopTarget_rlp_Jp (p : ℕ) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) (hZp : (Jp p).rlp (terminal.from Z)) (D : DeloopData Z) :
    (Jp p).rlp (terminal.from D.Yt) ∧ (Jp p).rlp (terminal.from ((Gc.obj (op bd)).obj D.Yt)) := by
  have hY := (rlp_genJ_terminal_iff_omega _).1 (shift_rlp hK hΩ)
  have hYt : IsInjectiveFibrant D.Yt := D.fib
  have hYp : (Jp p).rlp (terminal.from ((ihom F1S0).obj Z)) :=
    rlp_Jp_ihom_of_cof p (free_cof_initial 1 _) hZp
  have h1 := (rlp_genJp_terminal_iff_of_levelW p D.ι D.weak hY.1 hYt.isLevelKan).1 hYp
  have hW := cot_isInjectiveFibrant bd hYt
  exact ⟨h1, (rlp_genJp_terminal_iff_of_levelW p (cotBdIso D.Yt).hom (levelW_iso _)
    hW.isLevelKan hYt.isLevelKan).2 h1⟩

/-- **Central cofiber criterion.** -/
theorem WJp_of_cofiber (p : ℕ) {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C}
    {c : T ⟶ C} (hi : levelMono i) (hpo : IsPushout i t j c) (hT : IsTerminal T)
    (hj : WJp p j) : WJp p t := by
  intro Z hZ hZp
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega Z).1
    (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hZp)
  have : KanComplex ((MapG.obj (op P)).obj Z).right := (injLevel_mapping_complex_kan P Z hZ).2
  have : KanComplex ((MapG.obj (op T)).obj Z).right := (injLevel_mapping_complex_kan T Z hZ).2
  have hpos := fun n => CofRed.pi_succ_mapPre_trivial hi hpo hT Z hZ (hj Z hZ hZp) n
  obtain ⟨D⟩ := nonempty_deloopData Z
  obtain ⟨hYi, -, hYΩ⟩ := deloopTarget_valid hK hΩ D
  obtain ⟨hWi, -, -⟩ := cotBd_valid hYi hYΩ
  have hWp := (deloopTarget_rlp_Jp p hK hΩ hZp D).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hWi).2
  have h1 := CofRed.pi_succ_mapPre_trivial hi hpo hT _ hWi (hj _ hWi hWp) 0
  have h0 := subsingleton_π₀_mapG_of_pi_one P hZ hK hΩ D h1
  have hMT : IsTerminal ((MapG.obj (op T)).obj Z).right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal hT) Z
  have hrlp : I.rlp (stdSimplex.isTerminalObj₀.from ((MapG.obj (op T)).obj Z).right) := by
    have := isIso_of_isTerminal hMT stdSimplex.isTerminalObj₀
      (stdSimplex.isTerminalObj₀.from ((MapG.obj (op T)).obj Z).right)
    exact MorphismProperty.rlp_of_isIso _ _
  let f := ((MapG.map t.op).app Z).right
  have hkw : KanW f := by
    refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
    · exact (Milnor.subsingleton_π₀_of_rlp_I hrlp).elim a b
    · obtain ⟨v⟩ : Nonempty (((MapG.obj (op T)).obj Z).right _⦋0⦌) :=
        ⟨SSet.yonedaEquiv (hMT.from _)⟩
      exact ⟨π₀.mk v, Subsingleton.elim _ _⟩
    · exact (Milnor.subsingleton_π_of_rlp_I hrlp (n + 1) x).elim a b
    · have hx : f.app _ x = CofRed.bp ((MapG.obj (op P)).obj Z) :=
        (congrArg (f.app _) (vertex_eq_of_isTerminal hMT x (CofRed.bp _))).trans
          (CofRed.bp_map ((MapG.map t.op).app Z))
      have hsub : ∀ y : KanCx.π ((MapG.obj (op P)).obj Z).right (n + 1) (f.app _ x), y = 1 := by
        rw [hx]; exact hpos n
      exact ⟨1, (hsub _).trans (hsub b).symm⟩
  show SSetW.IsWeakEquivalence f
  exact (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hkw)

/-- **Central reduction of `R3_p` to the cofiber comparison.** -/
theorem WJp_fibre_of_cofiber_comparison (p : ℕ) {E B T P C : SymmetricSpectrum} (q : E ⟶ B)
    (hq : WJp p q) (b : T ⟶ B) (hT : IsTerminal T) (i : P ⟶ E) (t : P ⟶ T)
    (h : IsPullback i t q b) (j : E ⟶ C) (c : T ⟶ C) (hpo : IsPushout i t j c) (qbar : C ⟶ B)
    (hfac : j ≫ qbar = q) (hFC : WJp p qbar) : WJp p t :=
  WJp_of_cofiber p (levelMono_of_isPullback_terminal hT h) hpo hT
    ((WJp p).of_postcomp j qbar hFC (by rw [hfac]; exact hq))

/-- **`R3_p` modulo the central cofiber comparison.** -/
theorem levelT_of_rlp_genJp_of_cofiberComparison (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B)
    (hq : (Jp p).rlp q) (hw : WJp p q) (hFC : WJp p (cofiberComparison q)) : levelT q :=
  levelT_of_rlp_genJp_of_fiber_WJp p q hq terminalIsTerminal (spBasePt B) (pullback.fst _ _)
    (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (WJp_fibre_of_cofiber_comparison p q hw (spBasePt B) terminalIsTerminal _ _
      (IsPullback.of_hasPullback _ _) _ _ (IsPushout.of_hasPushout _ _) (cofiberComparison q)
      (pushout.inl_desc _ _ _) hFC)

/-- The central residual input. -/
def CofiberComparisonInputP (p : ℕ) : Prop :=
  ∀ {E B : SymmetricSpectrum} (q : E ⟶ B), (Jp p).rlp q → WJp p (cofiberComparison q)

theorem rlp_genI_le_rlp_genJp_inf_WJp (p : ℕ) : genI.rlp ≤ (Jp p).rlp ⊓ WJp p := fun _ _ q hq =>
  ⟨rlp_genJp_of_levelT p q ((rlp_genI_iff q).1 hq),
    levelW_le_WJp p _ ((levelF_levelW_iff q).2 ((rlp_genI_iff q).1 hq)).2⟩

theorem llp_rlp_genJp_le_cof_inf_WJp (p : ℕ) : (Jp p).rlp.llp ≤ genI.rlp.llp ⊓ WJp p :=
  fun _ _ f hf => ⟨llp_rlp_genJp_le_llp_rlp_genI p f hf, llp_rlp_genJp_le_WJp p f hf⟩

/-- **`R3_p`** given the central input. -/
theorem rlp_genJp_inf_WJp_eq (p : ℕ) (hFC : CofiberComparisonInputP p) :
    (Jp p).rlp ⊓ WJp p = genI.rlp :=
  le_antisymm (fun _ _ q ⟨hq, hw⟩ =>
    (rlp_genI_iff q).2 (levelT_of_rlp_genJp_of_cofiberComparison p q hq hw (hFC q hq)))
    (rlp_genI_le_rlp_genJp_inf_WJp p)

theorem llp_rlp_genJp_eq (p : ℕ) (hFC : CofiberComparisonInputP p) :
    (Jp p).rlp.llp = genI.rlp.llp ⊓ WJp p := by
  refine le_antisymm (llp_rlp_genJp_le_cof_inf_WJp p) ?_
  intro X Y f ⟨hc, hw⟩
  obtain ⟨Z, i, q, hfac, hiJ, -, hiW, hq⟩ := exists_Jp_factorization_WJp p f
  have hqW : WJp p q := (WJp p).of_precomp i q hiW (by rw [hfac]; exact hw)
  have hqI : genI.rlp q := (rlp_genJp_inf_WJp_eq p hFC).le _ ⟨hq, hqW⟩
  have := hc _ hqI
  exact (Jp p).rlp.llp.of_retract (RetractArrow.ofLeftLiftingProperty hfac) hiJ

/-- Central weak equivalences (local instance for `centralModel`). -/
@[instance_reducible]
def ctW (p : ℕ) : CategoryWithWeakEquivalences SymmetricSpectrum := ⟨WJp p⟩

/-- `J_p`-fibrations (local instance for `centralModel`). -/
@[instance_reducible]
def ctF (p : ℕ) : CategoryWithFibrations SymmetricSpectrum := ⟨(Jp p).rlp⟩

/-- **The central (`p`-local) model structure**, from the central cofiber comparison input. -/
@[instance_reducible]
noncomputable def centralModel (p : ℕ) (hFC : CofiberComparisonInputP p) :
    ModelCategory SymmetricSpectrum :=
  letI := ctW p
  letI := ctF p
  letI := stC
  haveI : HasFunctorialFactorization (cofibrations SymmetricSpectrum)
      (trivialFibrations SymmetricSpectrum) :=
    ⟨⟨(functorialFactorizationData genI.rlp.llp genI.rlp).ofLE le_rfl
      (rlp_genI_le_rlp_genJp_inf_WJp p)⟩⟩
  haveI : HasFunctorialFactorization (trivialCofibrations SymmetricSpectrum)
      (fibrations SymmetricSpectrum) :=
    ⟨⟨(functorialFactorizationData (Jp p).rlp.llp (Jp p).rlp).ofLE
      (llp_rlp_genJp_le_cof_inf_WJp p) le_rfl⟩⟩
  { categoryWithFibrations := ctF p
    categoryWithCofibrations := stC
    categoryWithWeakEquivalences := ctW p
    cm2 := inferInstanceAs (WJp p).HasTwoOutOfThreeProperty
    cm3a := inferInstanceAs (WJp p).IsStableUnderRetracts
    cm3b := inferInstanceAs ((Jp p).rlp).IsStableUnderRetracts
    cm3c := inferInstanceAs (genI.rlp.llp).IsStableUnderRetracts
    cm4a := fun i q _ _ hq => by
      have e : trivialCofibrations SymmetricSpectrum = (Jp p).rlp.llp := (llp_rlp_genJp_eq p hFC).symm
      have hi : (Jp p).rlp.llp i := e ▸ ⟨Cofibration.mem, WeakEquivalence.mem⟩
      exact hi _ hq.mem
    cm4b := fun i q hi _ _ => by
      have e : trivialFibrations SymmetricSpectrum = genI.rlp := rlp_genJp_inf_WJp_eq p hFC
      have hq : genI.rlp q := e ▸ ⟨Fibration.mem, WeakEquivalence.mem⟩
      exact hi.mem _ hq }

end

end StableAdams.ConnectiveComplexKTheory.SymStab
