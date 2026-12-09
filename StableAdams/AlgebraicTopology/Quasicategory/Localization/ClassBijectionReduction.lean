module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.UniversalProperty
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SourceCategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.ClassTest
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Standard-localization universality from the all-target class bijection

For a relative category `(C, W)` (`X : Cat.{u, u}`, `W` multiplicative), with the map `u_S` out of
`N C` (`uS X W`):

* `t2_resW_of_classBij` (generic): for a map `u : A ⟶ B` into a quasicategory sending a marking
  `W ⊆ A₁` to equivalence edges, if `u^* : [B, D]_J → [A, D]_{J,W}` is bijective for every
  quasicategory `D`, then the restriction `resW u W` is `CET.T2` at every quasicategory `E`;
* `markV`: the marking `V = t_C(W)` of `N_hc Q R_• C`;
* **`stdLocUniversalityAt_of_classBij`**, **`stdLocUniversality_of_classBij`**: the all-target class
  bijection for `u_S` gives `HammockUniversalProperty.StdLocUniversality X W`.

The class bijection is a hypothesis of these statements.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC

/-- **The all-target class bijection gives full functor equivalences** (repackaging of
`all_target_class_tests_full_functor_upgrade` as `CET.T2` of the actual restriction). -/
theorem t2_resW_of_classBij {A B : SSet.{u}} [B.Quasicategory] (u : A ⟶ B) (W : Set (A _⦋1⦌))
    (hW : ∀ w ∈ W, IsEquivEdge (SSet.Edge.mk' (u.app _ w)))
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestrW u W hW D))
    (E : SSet.{u}) [E.Quasicategory] : CET.T2 (resW u W hW E) := by
  obtain ⟨g, ⟨hA⟩, ⟨hB⟩, -⟩ := all_target_class_tests_full_functor_upgrade u W hW hbij E
  exact ⟨g, ⟨hB⟩, ⟨hA⟩⟩

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- The marking `V = t_C(W)` of `N_hc Q R_• C`. -/
abbrev markV : Set ((SimplicialNerve (QCat (RC X))) _⦋1⦌) :=
  (tC X).app _ '' MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W

/-- **Standard-localization universality at `E` from the all-target
class bijection for `u_S`.** -/
theorem stdLocUniversalityAt_of_classBij
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory],
      Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (uS_marked' X W) D))
    (E : SSet.{u}) [E.Quasicategory] : HammockUniversalProperty.StdLocUniversalityAt X W E :=
  ⟨resW (uS X W) _ (uS_marked' X W) E, resW_ι _ _ _ E, t2_resW_of_classBij _ _ _ hbij E⟩

theorem stdLocUniversality_of_classBij
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory],
      Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (uS_marked' X W) D)) : HammockUniversalProperty.StdLocUniversality X W :=
  fun E _ => stdLocUniversalityAt_of_classBij X W hbij E

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection
