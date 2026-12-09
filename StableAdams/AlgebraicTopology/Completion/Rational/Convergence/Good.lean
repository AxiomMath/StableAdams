module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyInjective
public import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Existence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ℚ`-goodness and its invariance

A simplicial set `Y` is **`ℚ`-good** (`IsRatGood Y`) when the actual rational completion unit
`ratCompletionUnit Y : Y ⟶ ℚ_∞ Y = Tot (C^•_{A_ℚ} Y)` is a `ULift ℚ`-homology isomorphism
(`IsRatHomologyEquiv`). The proposition `RatUnitHomologyIso` is exactly
`ℚ`-goodness of every simply connected Kan complex with uniquely divisible higher homotopy groups
(`ratUnitHomologyIso_iff_isRatGood`).

* `ratUnitRetraction Y n`: the map `H_n(ev₀) ≫ H_n(flat) : H_n(ℚ_∞ Y; ℚ) ⟶ H_n(Y; ℚ)`, where
  `ev₀ : ℚ_∞ Y ⟶ A_ℚ Y` evaluates at cosimplicial degree `0` and `flat : ℚ[A_ℚ Y] ⟶ ℚ[Y]` is the
  chain map `[Σ aᵢ yᵢ] ↦ Σ aᵢ [yᵢ]`; it is a retraction of the map induced by the completion unit
  on `H_n` (`homologyMap_completionUnit_retraction`).
* **Invariance** (`isRatGood_iff_of_isRatHomologyEquiv`): along any rational homology equivalence
  `g : X ⟶ Y` out of a simplicial set with a vertex, `X` is `ℚ`-good iff `Y` is
  (`ℚ_∞ g` is a weak equivalence; naturality of the unit; two out of three).
* `isRatGood_sing_of_ratUnitHomologyIso`: under `RatUnitHomologyIso`, `Sing X` is `ℚ`-good for
  every simply connected Hausdorff CW space `X`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.NilpotentLocalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- **`ℚ`-goodness**: the rational completion unit is a rational homology isomorphism. -/
def IsRatGood (Y : SSet.{u}) : Prop := IsRatHomologyEquiv (ratCompletionUnit Y)

/-! ### The retraction -/

/-- The rational retraction `H_n(ℚ_∞ Y; ℚ) ⟶ H_n(Y; ℚ)`, `H_n(ev₀) ≫ H_n(flat)`. -/
abbrev ratUnitRetraction (Y : SSet.{u}) (n : ℕ) :
    (ratCompletion Y).homology QMod.{u} n ⟶ Y.homology QMod.{u} n :=
  unitHomologyRetraction Qu.{u} Y n

/-! ### Invariance under rational homology equivalences -/

/-- **`ℚ`-goodness is invariant under rational homology equivalences** (out of a simplicial set
with a vertex), in both directions. -/
theorem isRatGood_iff_of_isRatHomologyEquiv {X Y : SSet.{u}} (g : X ⟶ Y) (x₀ : X _⦋0⦌)
    (hg : IsRatHomologyEquiv g) : IsRatGood X ↔ IsRatGood Y := by
  let Qg : ratCompletion X ⟶ ratCompletion Y := ratCompletionFunctor.map g
  have hQ : IsRatHomologyEquiv Qg :=
    isRatHomologyEquiv_of_isWeakEquivalence _ (rat_completion_map_isWeakEquivalence g x₀ hg).2
  have hsq : ∀ n : ℕ, SSet.homologyMap g QMod.{u} n ≫
      SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n =
        SSet.homologyMap (ratCompletionUnit X) QMod.{u} n ≫ SSet.homologyMap Qg QMod.{u} n :=
    fun n => (SSet.homologyMap_comp _ _ _ g (ratCompletionUnit Y) QMod.{u} n).symm.trans
      ((congrArg (fun f => SSet.homologyMap f QMod.{u} n) (ratCompletionUnit_naturality g)).trans
        (SSet.homologyMap_comp _ _ _ (ratCompletionUnit X) Qg QMod.{u} n))
  refine ⟨fun hX n => ?_, fun hY n => ?_⟩
  · have := hX n
    have := hg n
    have := hQ n
    have : IsIso (SSet.homologyMap g QMod.{u} n ≫
        SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) := by
      rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_left (SSet.homologyMap g QMod.{u} n) _
  · have := hY n
    have := hg n
    have := hQ n
    have : IsIso (SSet.homologyMap (ratCompletionUnit X) QMod.{u} n ≫
        SSet.homologyMap Qg QMod.{u} n) := by
      rw [← hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap Qg QMod.{u} n)

/-- Weakly equivalent simplicial sets (with a vertex in the source) are simultaneously
`ℚ`-good. -/
theorem isRatGood_iff_of_isWeakEquivalence {X Y : SSet.{u}} (g : X ⟶ Y) (x₀ : X _⦋0⦌)
    (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g) : IsRatGood X ↔ IsRatGood Y :=
  isRatGood_iff_of_isRatHomologyEquiv g x₀ (isRatHomologyEquiv_of_isWeakEquivalence g hg)

/-! ### `RatUnitHomologyIso` and goodness -/

/-- `RatUnitHomologyIso` is `ℚ`-goodness of simply connected rational Kan complexes. -/
theorem ratUnitHomologyIso_iff_isRatGood : RatUnitHomologyIso.{u} ↔
    ∀ (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌), Subsingleton Y.π₀ →
      (∀ y, Subsingleton (KanCx.π Y 1 y)) → (∀ k, UniquelyDivisible (KanCx.π Y (k + 2) y₀)) →
        IsRatGood Y :=
  Iff.rfl

/-- `RatUnitHomologyIso` gives `ℚ`-goodness of `Sing X` for every simply connected Hausdorff CW
space `X` (through `X_ℚ` and invariance). -/
theorem isRatGood_sing_of_ratUnitHomologyIso (hR : RatUnitHomologyIso.{u}) (X : PtSp.{u})
    [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
    [Topology.CWComplex (Set.univ : Set X.carrier)] :
    IsRatGood (TopCat.toSSet.obj (TopCat.of X.carrier)) := by
  have hX := CWCat.isClosedHEP_singleton_univ X.base
  have hXc := CWCat.hasPointedCWType_of_cw inferInstance X.base
  obtain ⟨hsc, -, -, hloc⟩ := localization_values LocalizationCalculus.Spositive X hX hXc
  have : SimplyConnectedSpace (XQ X) := hsc
  obtain ⟨h0, h1, hk⟩ := sing_hypotheses (XQ X) (lsBase.{u} LocalizationCalculus.Spositive X) hloc
  exact (isRatGood_iff_of_isRatHomologyEquiv (TopCat.toSSet.map (etaTop X))
    (TopCat.toSSetObj₀Equiv.symm X.base) (eta_isRatHomologyEquiv X hX hXc)).2
    (hR _ _ h0 h1 hk)

end StableAdams.ArithmeticFractureSquare.BKCompleteness
