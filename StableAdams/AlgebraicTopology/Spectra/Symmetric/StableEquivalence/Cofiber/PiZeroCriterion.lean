module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.MappingSpacePathFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.PiZeroTrivial
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.SuspensionInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₀`-triviality against all admissible test objects is stable triviality

* `Deloop.pi_succ_trivial_of_cotCircle`: if `π_n(Map(P, [F₀S¹, Y]), *)` is trivial then so is
  `π_{n+1}(Map(P, [F₀∂Δ[1], Y]), *)` (connecting map of the based path fibration
  `Map(P, [F₀Δ[1], Y]) ⟶ Map(P, [F₀∂Δ[1], Y])`, `connecting_bijective`, `connecting_one`).
* `pi_trivial_of_subsingleton_π₀`: if `π₀ Map(C, Z)` is trivial for every injective-fibrant
  level-Kan `Ω`-spectrum `Z`, then every `π_n(Map(C, Z), *)` is trivial (induction on `n`, with
  `[F₀S¹, Z]` again admissible, `cot_valid`, and `[F₀∂Δ[1], Z] ≅ Z`).
* **`WOmega_of_subsingleton_π₀`**: under the same hypothesis, `C ⟶ T ∈ W_Ω` for terminal `T`.
* **`WOmega_of_RInf_levelW`**: if `R^∞ C ⟶ *` is a level weak equivalence then `C ⟶ T ∈ W_Ω`
  (with `subsingleton_π₀_of_RInf`). No semistability is used.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

noncomputable section

namespace Deloop

/-- **Delooping of positive homotopy.** -/
theorem pi_succ_trivial_of_cotCircle (P : SymmetricSpectrum) {Y : SymmetricSpectrum}
    (hY : IsInjectiveFibrant Y)
    [KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right]
    [KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj Y)).right] (n : ℕ)
    (h : ∀ y : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj Y)).right n
      (CofRed.bp _), y = 1) :
    ∀ x : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right (n + 1) (CofRed.bp _),
      x = 1 := by
  have hpb := isPullback_map_cot_circle P Y
  have hT := map_cotPt_terminal P Y
  have := fibration_map_cot P hY
  have hcI := rlp_I_map_cot_interval P hY
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y)).right :=
    Milnor.kanComplex_of_rlp_I hcI
  let g := ((MapG.obj (op P)).map (cot Y bdι)).right
  let e := CofRed.bp ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y))
  have hge : g.app _ e = CofRed.bp _ := CofRed.bp_map _
  have hτ : ((MapG.obj (op P)).map (cot Y bdc)).right.app _ (CofRed.bp _) = g.app _ e :=
    (CofRed.bp_map _).trans hge.symm
  have hiso := isIso_toFibre hpb hT e _ hτ
  have hcontr : ∀ n, Subsingleton (KanCx.π ((MapG.obj (op P)).obj
      ((Gc.obj (op PointedSSet.interval)).obj Y)).right n e) :=
    fun n => Milnor.subsingleton_π_of_rlp_I hcI n e
  have hb := connecting_bijective (p := g) (e := e) hcontr n
  have hbase : (toFibre hpb hT e _ hτ).app _ (CofRed.bp _) = fibreBase g e := by
    apply Subtype.ext
    change ((toFibre hpb hT e _ hτ) ≫ (fibre g (g.app _ e)).ι).app _ (CofRed.bp _) = e
    rw [toFibre, liftFibre_ι]
    exact CofRed.bp_map _
  have hF : ∀ y : KanCx.π (fibre g (g.app _ e) : SSet.{0}) n (fibreBase g e), y = 1 := by
    intro y
    let φ := asIso (toFibre hpb hT e _ hτ)
    have hbase' : φ.hom.app _ (CofRed.bp _) = fibreBase g e := hbase
    obtain ⟨z, rfl⟩ := (Milnor.bijective_mapπ_of_iso φ hbase').2 y
    rw [h z]
    exact KanCx.mapπ_one _ _
  have hx : ∀ x : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right (n + 1)
      (g.app _ e), x = 1 := fun x =>
    hb.1 ((hF _).trans ((hF _).symm.trans (connecting_one (p := g) (e := e)).symm))
  rw [hge] at hx
  exact hx

end Deloop

/-- Admissibility of the loop cotensor `[F₀S¹, Z]`. -/
theorem cotCircle_valid {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) :
    IsInjectiveFibrant ((Gc.obj (op PointedSSet.circle)).obj Z) ∧
      IsLevelKan ((Gc.obj (op PointedSSet.circle)).obj Z) ∧
      IsOmegaSpectrum ((Gc.obj (op PointedSSet.circle)).obj Z) :=
  cot_valid PointedSSet.circle hZ hK hΩ

/-- **All based homotopy of `Map(C, Z)` vanishes** once `π₀ Map(C, -)` is trivial on every
admissible test object. -/
theorem pi_trivial_of_subsingleton_π₀ (C : SymmetricSpectrum)
    (h : ∀ Z : SymmetricSpectrum, IsInjectiveFibrant Z → IsLevelKan Z → IsOmegaSpectrum Z →
      Subsingleton ((MapG.obj (op C)).obj Z).right.π₀) (n : ℕ) :
    ∀ (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z), IsLevelKan Z → IsOmegaSpectrum Z →
      ∀ x : @KanCx.π ((MapG.obj (op C)).obj Z).right n (CofRed.bp _)
        (injLevel_mapping_complex_kan C Z hZ).2, x = 1 := by
  induction n with
  | zero =>
    intro Z hZ hK hΩ x
    have := h Z hZ hK hΩ
    have : KanComplex ((MapG.obj (op C)).obj Z).right := (injLevel_mapping_complex_kan C Z hZ).2
    have : Subsingleton (KanCx.π ((MapG.obj (op C)).obj Z).right 0 (CofRed.bp _)) :=
      (Milnor.π0Equiv (CofRed.bp _)).subsingleton
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro Z hZ hK hΩ x
    have : KanComplex ((MapG.obj (op C)).obj Z).right := (injLevel_mapping_complex_kan C Z hZ).2
    obtain ⟨hCi, hCk, hCΩ⟩ := cotCircle_valid hZ hK hΩ
    obtain ⟨hBi, -, -⟩ := cotBd_valid hZ hΩ
    have : KanComplex ((MapG.obj (op C)).obj ((Gc.obj (op bd)).obj Z)).right :=
      (injLevel_mapping_complex_kan C _ hBi).2
    have : KanComplex ((MapG.obj (op C)).obj ((Gc.obj (op PointedSSet.circle)).obj Z)).right :=
      (injLevel_mapping_complex_kan C _ hCi).2
    have hbd := Deloop.pi_succ_trivial_of_cotCircle C hZ n (ih _ hCi hCk hCΩ)
    let ψ : ((MapG.obj (op C)).obj ((Gc.obj (op bd)).obj Z)).right ≅ ((MapG.obj (op C)).obj Z).right :=
      (Under.forget _).mapIso ((MapG.obj (op C)).mapIso (cotBdIso Z))
    have hψ : ψ.hom.app _ (CofRed.bp _) = CofRed.bp _ := CofRed.bp_map _
    obtain ⟨y, rfl⟩ := (Milnor.bijective_mapπ_of_iso (n := n + 1) ψ hψ).2 x
    rw [hbd y]
    exact KanCx.mapπ_one _ _

/-- **Stable triviality from `π₀`-triviality.** -/
theorem WOmega_of_subsingleton_π₀ {C T : SymmetricSpectrum} (t : C ⟶ T) (hT : IsTerminal T)
    (h : ∀ Z : SymmetricSpectrum, IsInjectiveFibrant Z → IsLevelKan Z → IsOmegaSpectrum Z →
      Subsingleton ((MapG.obj (op C)).obj Z).right.π₀) : WOmega t := by
  intro Z hZ hK hΩ
  have : KanComplex ((MapG.obj (op C)).obj Z).right := (injLevel_mapping_complex_kan C Z hZ).2
  have : KanComplex ((MapG.obj (op T)).obj Z).right := (injLevel_mapping_complex_kan T Z hZ).2
  have hMT : IsTerminal ((MapG.obj (op T)).obj Z).right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal hT) Z
  have hrlp : I.rlp (stdSimplex.isTerminalObj₀.from ((MapG.obj (op T)).obj Z).right) := by
    have := isIso_of_isTerminal hMT stdSimplex.isTerminalObj₀
      (stdSimplex.isTerminalObj₀.from ((MapG.obj (op T)).obj Z).right)
    exact MorphismProperty.rlp_of_isIso _ _
  have h0 := h Z hZ hK hΩ
  let f := ((MapG.map t.op).app Z).right
  have hkw : KanW f := by
    refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
    · exact (Milnor.subsingleton_π₀_of_rlp_I hrlp).elim a b
    · obtain ⟨v⟩ : Nonempty (((MapG.obj (op T)).obj Z).right _⦋0⦌) :=
        ⟨SSet.yonedaEquiv (hMT.from _)⟩
      exact ⟨π₀.mk v, Subsingleton.elim _ _⟩
    · exact (Milnor.subsingleton_π_of_rlp_I hrlp (n + 1) x).elim a b
    · have hx : f.app _ x = CofRed.bp ((MapG.obj (op C)).obj Z) :=
        (congrArg (f.app _) (vertex_eq_of_isTerminal hMT x (CofRed.bp _))).trans
          (CofRed.bp_map ((MapG.map t.op).app Z))
      have hsub : ∀ y : KanCx.π ((MapG.obj (op C)).obj Z).right (n + 1) (f.app _ x), y = 1 := by
        rw [hx]; exact pi_trivial_of_subsingleton_π₀ C h (n + 1) Z hZ hK hΩ
      exact ⟨1, (hsub _).trans (hsub b).symm⟩
  show SSetW.IsWeakEquivalence f
  exact (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hkw)

/-- **A spectrum with level contractible `R^∞` is stably trivial.** -/
theorem WOmega_of_RInf_levelW {C T : SymmetricSpectrum} (t : C ⟶ T) (hT : IsTerminal T)
    (hC : levelW (terminal.from (RInf C))) : WOmega t :=
  WOmega_of_subsingleton_π₀ t hT fun _ hZ hK hΩ => subsingleton_π₀_of_RInf C hC hZ hK hΩ

end

end StableAdams.ConnectiveComplexKTheory.SymStab
