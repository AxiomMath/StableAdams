module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Delooping
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A cofiber sequence whose cofiber map is a stable equivalence has stably trivial source

* **`WOmega_of_cofiber`**: let `i : P ⟶ E` be a level monomorphism, `T` a terminal (zero) spectrum and
  `j : E ⟶ C = E ⊔_P T` the cofiber. If `j ∈ W_Ω` then `P ⟶ T ∈ W_Ω`. For every injective-fibrant
  level-Kan `Ω`-spectrum `Z`, all positive groups of `Map(P, Z)` at the base point vanish
  (`CofRed.pi_succ_mapPre_trivial`) and so does `π₀ Map(P, Z)` (delooping `Z` through
  `[F₀∂Δ[1], Ỹ]`, `Deloop.subsingleton_π₀_mapG_of_pi_one`); hence `Map(T, Z) = * ⟶ Map(P, Z)` is a
  weak equivalence.
* **`WOmega_fibre_of_cofiber_comparison`**: for any
  `q : E ⟶ B` in `W_Ω` with fibre `P = E ×_B T` over a point `b : T ⟶ B` of a terminal `T`, if the
  cofiber comparison `q̄ : E ⊔_P T ⟶ B` (with `j ≫ q̄ = q`) lies in `W_Ω`, then `P ⟶ T ∈ W_Ω`.

No `J`-fibrancy, right properness or semistability is used; the single stable input
is that the cofiber comparison `q̄` lies in `W_Ω`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

noncomputable section

/-- Two vertices of a terminal simplicial set agree. -/
lemma vertex_eq_of_isTerminal {X : SSet.{0}} (hX : IsTerminal X) (x y : X _⦋0⦌) : x = y :=
  SSet.yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- **Stable cofiber criterion.** -/
theorem WOmega_of_cofiber {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C}
    {c : T ⟶ C} (hi : levelMono i) (hpo : IsPushout i t j c) (hT : IsTerminal T)
    (hj : WOmega j) : WOmega t := by
  intro Z hZ hK hΩ
  have : KanComplex ((MapG.obj (op P)).obj Z).right := (injLevel_mapping_complex_kan P Z hZ).2
  have : KanComplex ((MapG.obj (op T)).obj Z).right := (injLevel_mapping_complex_kan T Z hZ).2
  have hpos := fun n => CofRed.pi_succ_mapPre_trivial hi hpo hT Z hZ (hj Z hZ hK hΩ) n
  obtain ⟨D⟩ := nonempty_deloopData Z
  obtain ⟨hYi, -, hYΩ⟩ := deloopTarget_valid hK hΩ D
  obtain ⟨hWi, hWk, hWΩ⟩ := cotBd_valid hYi hYΩ
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hWi).2
  have h1 := CofRed.pi_succ_mapPre_trivial hi hpo hT _ hWi (hj _ hWi hWk hWΩ) 0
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

/-- The fibre inclusion over a point of a terminal spectrum is a level monomorphism. -/
theorem levelMono_of_isPullback_terminal {E B T P : SymmetricSpectrum} {q : E ⟶ B} {b : T ⟶ B}
    (hT : IsTerminal T) {i : P ⟶ E} {t : P ⟶ T} (h : IsPullback i t q b) : levelMono i := fun n => by
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := StableAdams.SectionedFibrationClassification.SymSp.Inj.plusAdj.rightAdjoint_preservesLimits
  have hPn : IsPullback (lev n i) (lev n t) (lev n q) (lev n b) := h.map (levF n)
  have : IsSplitMono (lev n b) :=
    ⟨⟨{ retraction := lev n (hT.from B)
        id := by
          rw [← CategoryTheory.Functor.map_comp, hT.hom_ext (b ≫ hT.from B) (𝟙 _),
            CategoryTheory.Functor.map_id] }⟩⟩
  exact hPn.mono_fst_of_mono

/-- **Reduction of `R3` to the stable cofiber comparison.** For `q ∈ W_Ω` with fibre `t : P ⟶ T`
over a point of a terminal `T`, if the comparison `q̄ : E ⊔_P T ⟶ B` lies in `W_Ω`, so does `t`. -/
theorem WOmega_fibre_of_cofiber_comparison {E B T P C : SymmetricSpectrum} (q : E ⟶ B)
    (hq : WOmega q) (b : T ⟶ B) (hT : IsTerminal T) (i : P ⟶ E) (t : P ⟶ T)
    (h : IsPullback i t q b) (j : E ⟶ C) (c : T ⟶ C) (hpo : IsPushout i t j c) (qbar : C ⟶ B)
    (hfac : j ≫ qbar = q) (hFC : WOmega qbar) : WOmega t :=
  WOmega_of_cofiber (levelMono_of_isPullback_terminal hT h) hpo hT
    (WOmega.of_postcomp j qbar hFC (by rw [hfac]; exact hq))

/-- The base point `* ⟶ B` (the terminal spectrum is a zero object). -/
def spBasePt (B : SymmetricSpectrum) : ⊤_ SymmetricSpectrum ⟶ B :=
  (CofRed.isInitial_of_isTerminal terminalIsTerminal).to B

/-- The stable cofiber comparison `E ⊔_{E ×_B *} * ⟶ B` of `q`. -/
def cofiberComparison {E B : SymmetricSpectrum} (q : E ⟶ B) :
    pushout (pullback.fst q (spBasePt B)) (pullback.snd q (spBasePt B)) ⟶ B :=
  pushout.desc q (spBasePt B) pullback.condition

/-- **`R3` modulo the stable cofiber comparison.** A `J`-injective map `q ∈ W_Ω` (arbitrary target)
whose cofiber comparison lies in `W_Ω` is a level trivial fibration. -/
theorem levelT_of_rlp_genJ_of_cofiberComparison {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q)
    (hw : WOmega q) (hFC : WOmega (cofiberComparison q)) : levelT q :=
  levelT_of_rlp_genJ_of_fiber_WOmega q hq terminalIsTerminal (spBasePt B) (pullback.fst _ _)
    (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    (WOmega_fibre_of_cofiber_comparison q hw (spBasePt B) terminalIsTerminal _ _
      (IsPullback.of_hasPullback _ _) _ _ (IsPushout.of_hasPushout _ _) (cofiberComparison q)
      (pushout.inl_desc _ _ _) hFC)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
