module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.WeakEquivalenceEdge
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe-lift transport of simplices of the localization

* `ulE0`, `ulE2`, `ulE_δ1`: the universe-lift transport of vertices and `2`-simplices of `L(C, W)`,
  and the compatibility of the transport of edges with the face `δ 1`;
* `PW`: the component category of the universe-lifted simplicial category of `L(C, W)`.
-/

open CategoryTheory Simplicial Opposite SimplicialObject.Truncated

noncomputable section

universe v w

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.SimpComp StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- The transport of a vertex. -/
abbrev ulE0 (x : (LL W) _⦋0⦌) := ((CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).hom.app _ x)

/-- The transport of a `2`-simplex. -/
abbrev ulE2 (s : (LL W) _⦋2⦌) := ((CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).hom.app _ s)

lemma ulE_δ1 (F : (LL W) _⦋1⦌) : (hnW W).δ 1 (ulE W F) = ulE0 W ((LL W).δ 1 F) :=
  (NatTrans.naturality_apply (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).hom
    (SimplexCategory.δ (1 : Fin 2)).op F).symm

/-- The component category of `L(C, W)`'s universe-lifted simplicial category. -/
abbrev PW := Pi0Cat (StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W)))

lemma eqToHom_PW_refl {X : PW W} (p : X = X) : eqToHom p = 𝟙 X := rfl

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
