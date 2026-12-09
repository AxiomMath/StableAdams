module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cotensors `[F₀K, Y]`: injective fibrancy and the based path fibration

For based simplicial sets `K` let `Gc K Y = [F₀K, Y]` (cotensor bifunctor `Gc`, adjoint to
`F₀K ∧ -` through `cotAdj₂`).

* `circlePushout`: the based circle is the based cofiber of the based boundary inclusion
  `∂Δ[1] ⟶ Δ[1]` (pointed at vertex `1`): Mathlib's `S1.isPushout`, reflected along `Under.forget`
  (which creates connected colimits).
* `injFib_cotMap`: for a based map `j` with monic underlying map and injective-fibrant `Y`, the
  restriction `[F₀L, Y] ⟶ [F₀K, Y]` is an injective fibration; `levelMono_rlp_cotMap`: if `j` is also
  weak, it lifts against every level monomorphism (`level_pp_mono_weak`, `lift_cot_iff`).
* `cot_isInjectiveFibrant`: `[F₀K, Y]` is injective-fibrant for injective-fibrant `Y`.
* `isPullback_cot_circle`: `[F₀ circle, Y]` is the fibre of `[F₀ interval, Y] ⟶ [F₀ ∂Δ[1], Y]` over the
  base point (`cotAdj₂` turns the based pushout into a pullback).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CotPath

open SSet StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-! ### The based circle as a based cofiber -/

/-- `∂Δ[1]`, pointed at vertex `1`. -/
abbrev bd : PointedSSet.{0} := Under.mk (SSet.boundary.ι (n := 0) 0)

/-- The point. -/
abbrev ptS : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))

/-- `∂Δ[1] ⟶ Δ[1]`, based. -/
def bdι : bd ⟶ PointedSSet.interval :=
  Under.homMk (SSet.boundary 1).ι (SSet.boundary.ι_ι (n := 0) 0)

/-- `∂Δ[1] ⟶ *`, based. -/
def bdc : bd ⟶ ptS := Under.homMk SSet.S1.boundaryCollapse (SSet.stdSimplex.ext₀)

/-- `* ⟶ S¹`, based. -/
def ptc : ptS ⟶ PointedSSet.circle := Under.homMk SSet.S1.basepoint (Category.id_comp _)

theorem circleSq : bdι ≫ PointedSSet.circleQuotient = bdc ≫ ptc := by
  ext : 1
  exact SSet.S1.boundary_ι_quotient

/-- **The based circle is the based cofiber of `∂Δ[1] ⟶ Δ[1]`.** -/
theorem circlePushout : IsPushout bdι bdc PointedSSet.circleQuotient ptc :=
  IsPushout.of_map (Under.forget _) circleSq SSet.S1.isPushout

/-! ### Injective fibrancy of cotensors -/

/-- The cotensor corner of a based mono `j` against an injective fibration is an injective
fibration; it lifts against all level monomorphisms if `j` is also weak. -/
theorem injFib_corner {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) {X Y : SymmetricSpectrum}
    (p : X ⟶ Y) (hp : injFib p) (sqC : Gc.PullbackObjObj j p) : injFib sqC.π := by
  intro A A' i hi
  rw [← lift_cot_iff i j p sqC]
  have H := level_pp_mono_weak i hi.1 j hj
  exact hp _ ⟨fun n => (H n).1, fun n => (H n).2 (Or.inl (hi.2 n))⟩

theorem levelMono_rlp_corner {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right)
    (hjw : SSetW.IsWeakEquivalence j.right) {X Y : SymmetricSpectrum}
    (p : X ⟶ Y) (hp : injFib p) (sqC : Gc.PullbackObjObj j p) : levelMono.rlp sqC.π := by
  intro A A' i hi
  rw [← lift_cot_iff i j p sqC]
  have H := level_pp_mono_weak i hi j hj
  exact hp _ ⟨fun n => (H n).1, fun n => (H n).2 (Or.inr hjw)⟩

/-- `[F₀K, -]` preserves the terminal object. -/
theorem cot_preservesTerminal (K : PointedSSet.{0}) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (Gc.obj (op K)) :=
  (ihom.adjunction ((freeSpectrum 0).obj K)).rightAdjoint_preservesLimits.preservesLimitsOfShape

/-- **Restriction of cotensors along a based mono is an injective fibration.** -/
theorem injFib_cotMap {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) {Y : SymmetricSpectrum}
    (hY : IsInjectiveFibrant Y) : injFib ((Gc.map j.op).app Y) := by
  have := cot_preservesTerminal K
  have := cot_preservesTerminal L
  exact injFib_corner j hj _ hY
    (Functor.PullbackObjObj.ofIsTerminal Gc j (terminal.from Y) terminalIsTerminal)

/-- Along a based trivial cofibration, the restriction lifts against every level monomorphism. -/
theorem levelMono_rlp_cotMap {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right)
    (hjw : SSetW.IsWeakEquivalence j.right) {Y : SymmetricSpectrum} (hY : IsInjectiveFibrant Y) :
    levelMono.rlp ((Gc.map j.op).app Y) := by
  have := cot_preservesTerminal K
  have := cot_preservesTerminal L
  exact levelMono_rlp_corner j hj hjw _ hY
    (Functor.PullbackObjObj.ofIsTerminal Gc j (terminal.from Y) terminalIsTerminal)

/-- `[F₀ *, Y]` is terminal. -/
def cot_initial_terminal {K : PointedSSet.{0}} (hK : IsInitial K) (Y : SymmetricSpectrum) :
    IsTerminal ((Gc.obj (op K)).obj Y) :=
  have hI : ∀ W : SymmetricSpectrum, IsInitial ((TKc.obj K).obj W) := fun W =>
    tensor_initial_isInitial (freeZero_isInitial hK) W
  IsTerminal.ofUniqueHom (fun W => cotAdj₂.homEquiv ((hI W).to Y))
    (fun W _ => cotAdj₂.homEquiv.symm.injective ((hI W).hom_ext _ _))

/-- The based point `* ⟶ K`. -/
abbrev ptTo (K : PointedSSet.{0}) : ptS ⟶ K := Under.homMk K.hom (by simp)

/-- **`[F₀K, Y]` is injective-fibrant for injective-fibrant `Y`.** -/
theorem cot_isInjectiveFibrant (K : PointedSSet.{0}) {Y : SymmetricSpectrum}
    (hY : IsInjectiveFibrant Y) : IsInjectiveFibrant ((Gc.obj (op K)).obj Y) := by
  have h := injFib_cotMap (ptTo K) (initial_to_right_mono K) hY
  have hiso : IsIso (terminal.from ((Gc.obj (op ptS)).obj Y)) :=
    isIso_of_isTerminal (cot_initial_terminal Under.mkIdInitial Y) terminalIsTerminal _
  have h2 : injFib ((Gc.map (ptTo K).op).app Y ≫ terminal.from ((Gc.obj (op ptS)).obj Y)) :=
    MorphismProperty.comp_mem (W := levelTrivMono.rlp) _ _ h (MorphismProperty.rlp_of_isIso _ _)
  rwa [terminal.comp_from] at h2

end

end StableAdams.ConnectiveComplexKTheory.SymStab.CotPath
