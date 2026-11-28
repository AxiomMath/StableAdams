module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.StructureMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.AdjointStructureIso
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluationNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q E` is an `Ω`-spectrum

Every level `Q Eₙ` is Kan (`kanComplex_qLevel`) and
the adjoint of the realized structure map `|Q Eₙ| → Ω |Q Eₙ₊₁|` is a weak homotopy equivalence.

Proof: for any simplicial spectrum `F`, the realized adjoint
`αₙ : |Fₙ| → Ω|Fₙ₊₁|` factors as `|curry σₙ| : |Fₙ| → |Ωₛ Fₙ₊₁|` followed by the realized Kan loop
evaluation `e_{Fₙ₊₁}` (`realAdjoint_eq_kanLoopEval_comp`). For `F = Q E`, `curry σₙ = βₙ` is an
isomorphism, and `Q Eₙ₊₁` is Kan, so `e` is a weak equivalence.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open RealizationPiZero ProdSimplex PtSSet PtTop Spectrum

/-- The simplicial structure map `Fₙ × Δ[1] → Fₙ₊₁` is `curry σₙ × Δ[1]` followed by the
simplicial evaluation `Ωₛ Fₙ₊₁ × Δ[1] → Fₙ₊₁`. -/
lemma structSimplicial_eq_eval (F : Spectrum.{u}) (n : ℕ) :
    F.structSimplicial n = (toSSet.map (PtSSet.curryEquiv (F.σ n)) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      TwoSidedNerveBarComparison.evalSimplicial (F.E (n + 1)) := by
  ext K ⟨e, a⟩
  change ((F.σ n).app K).toFun (PointedSmash.mk (CircleQuotient.quot.app K a) e) =
    ((F.σ n).app K).toFun (PointedSmash.mk (CircleQuotient.quot.app K a)
      (((F.E n).map (𝟙 K.unop).op).toFun e))
  exact congrArg (fun x => ((F.σ n).app K).toFun (PointedSmash.mk _ x))
    (map_id_toFun (F.E n) e).symm

/-- **The realized adjoint factors through the Kan loop evaluation**:
`αₙ = e_{Fₙ₊₁} ∘ |curry σₙ|`. -/
theorem realAdjoint_eq_kanLoopEval_comp (F : Spectrum.{u}) (n : ℕ) :
    F.realAdjoint n = (TwoSidedNerveBarComparison.kanLoopEval (F.E (n + 1))).comp
      (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (F.σ n)))).hom := by
  ext e t
  change SSet.toTop.map (F.structSimplicial n) ((coordEquiv _ _).symm (e, intervalHomeo t)) =
    SSet.toTop.map (TwoSidedNerveBarComparison.evalSimplicial (F.E (n + 1))) ((coordEquiv _ _).symm
      (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (F.σ n))) e, intervalHomeo t))
  have h := ReducedSuspensionCWStructure.coordEquiv_symm_naturality (toSSet.map (PtSSet.curryEquiv (F.σ n)))
    (𝟙 (Δ[1] : SSet.{u})) (e, intervalHomeo t)
  have h1 : Prod.map (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (F.σ n))))
      (SSet.toTop.map (𝟙 (Δ[1] : SSet.{u}))) (e, intervalHomeo t) =
      (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (F.σ n))) e, intervalHomeo t) := by
    simp
  rw [h1] at h
  rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← structSimplicial_eq_eval]

/-- **Criterion**: if every `Fₙ₊₁` is Kan and every `curry σₙ : Fₙ → Ωₛ Fₙ₊₁` is a simplicial weak
equivalence, then `F` is an `Ω`-spectrum. -/
theorem isOmegaSpectrum_of_kan (F : Spectrum.{u})
    (hK : ∀ n, SSet.KanComplex (toSSet.obj (F.E (n + 1))))
    (hW : ∀ n, SSetW.IsWeakEquivalence (toSSet.map (PtSSet.curryEquiv (F.σ n)))) :
    F.IsOmegaSpectrum := by
  intro n
  rw [realAdjoint_eq_kanLoopEval_comp]
  have := hK n
  exact (TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval (F.E (n + 1))).comp (hW n)

lemma curryEquiv_qσ (E : Spectrum.{u}) (n : ℕ) :
    PtSSet.curryEquiv (E.qσ n) = E.qStructAdj n :=
  PtSSet.curryEquiv.apply_symm_apply _

/-- Every level of `Q E` is Kan and the adjoint
`|Q Eₙ| → Ω |Q Eₙ₊₁|` of the realized structure map is a weak homotopy equivalence. -/
theorem explicit_omega_colimit_fibrancy (E : Spectrum.{u}) :
    (∀ n, SSet.KanComplex (toSSet.obj (E.qSpectrum.E n))) ∧ E.qSpectrum.IsOmegaSpectrum := by
  refine ⟨fun n => E.kanComplex_qLevel n, ?_⟩
  refine isOmegaSpectrum_of_kan _ (fun n => E.kanComplex_qLevel (n + 1)) (fun n => ?_)
  change SSetW.IsWeakEquivalence (toSSet.map (PtSSet.curryEquiv (E.qσ n)))
  rw [curryEquiv_qσ]
  exact SSetW.isWeakEquivalence_of_isIso _

/-- `Q E` is a levelwise-Kan `Ω`-spectrum. -/
theorem isKanOmegaSpectrum_qSpectrum (E : Spectrum.{u}) : E.qSpectrum.IsKanOmegaSpectrum :=
  ⟨(explicit_omega_colimit_fibrancy E).2, (explicit_omega_colimit_fibrancy E).1⟩

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
