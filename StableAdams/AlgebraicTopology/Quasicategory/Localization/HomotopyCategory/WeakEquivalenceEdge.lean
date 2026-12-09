module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift
public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.MarkedCoreKan
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLiftLocallyKan
import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.EquivalenceEdgeIso
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.ModuleUnitActionTriangle
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.EquivalenceEdgeOfMarked
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked edges of the localization are equivalence edges

For a relative category `(C, W)`, `L(C, W) = N_hc Q H(C, W)` is the coherent nerve of the locally Kan simplicial
category `Q H(C, W)` (SimplicialIndexBarEvaluation `kan_hom`); through CoherentNerveUniverseLift `ulNerveIsoInv`, `L(C, W) ≅ N_hc(ULiftEnr Q H(C, W))`:

* `qh_kan`: the universe lift `ULiftEnr Q H(C, W)` is locally Kan (CoherentNerveUniverseLift `ulift_locallyKan`);
* `isEquivEdge_mk'_map` (generic), `hnW`, `ulE`: the image of an edge of `L(C, W)` in `N_hc(ULiftEnr Q H(C, W))`;
* **`ll_isEquivEdge_of_marked`**: an edge of `L(C, W)` whose vertex arrow is invertible in `π₀ Q H(C, W)` is an
  equivalence edge (CohEq `isEquivEdge_of_isMarked`, the outer horn fillers of a locally Kan coherent nerve, through
  the authenticated auth6 pinned objects).
-/

open CategoryTheory Simplicial Opposite

noncomputable section

universe u v w

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

lemma qh_kan (a b : StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))) :
    SSet.KanComplex (EnrichedCategory.Hom (V := SSet.{max w v}) a b) :=
  CoherentNerveUniverseLift.ulift_locallyKan (fun x y => SimplicialIndexBarEvaluation.SCatQ.kan_hom x y) a b

/-- The coherent nerve of the universe lift of `Q H(C, W)`. -/
abbrev hnW : SSet.{max w v} :=
  Binerve.hcNerve.{max w v, max w v} (StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W)))

/-- The image of an edge of `L(C, W)` in the coherent nerve of the universe lift. -/
abbrev ulE (F : (LL W) _⦋1⦌) := ((CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).hom.app _ F)

omit [W.IsMultiplicative] in
/-- Simplicial maps send equivalence edges `Edge.mk' x` to `Edge.mk' (φ x)`. -/
lemma isEquivEdge_mk'_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (φ : X ⟶ Y) (x : X _⦋1⦌)
    (h : IsEquivEdge (SSet.Edge.mk' x)) : IsEquivEdge (SSet.Edge.mk' (φ.app _ x)) := by
  have h3 := isEquivEdge_ofEq _ (NatTrans.naturality_apply φ (SimplexCategory.δ (1 : Fin 2)).op x)
    (NatTrans.naturality_apply φ (SimplexCategory.δ (0 : Fin 2)).op x) (isEquivEdge_map' φ h)
  have h4 : ((SSet.Edge.mk' x).map φ).ofEq (NatTrans.naturality_apply φ (SimplexCategory.δ (1 : Fin 2)).op x)
      (NatTrans.naturality_apply φ (SimplexCategory.δ (0 : Fin 2)).op x) = SSet.Edge.mk' (φ.app _ x) :=
    SSet.Edge.ext rfl
  exact cast (congrArg IsEquivEdge h4) h3

/-- **Marked edges of `L(C, W)` are equivalence edges.** -/
theorem ll_isEquivEdge_of_marked (F : (LL W) _⦋1⦌) (hF : CohEq.IsMarked (ulE W F)) :
    IsEquivEdge (SSet.Edge.mk' F) := by
  have hK := qh_kan W
  have : SSet.Quasicategory (hnW W) := StableAdams.SectionedFibrationClassification.CoherentHorn.hcNerve_quasicategory hK
  have h1 : IsEquivEdge (SSet.Edge.mk' (ulE W F)) := CohEq.isEquivEdge_of_isMarked hK _ hF
  have h2 := isEquivEdge_mk'_map (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).inv _ h1
  have e : (CoherentNerveUniverseLift.ulNerveIsoInv (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))).inv.app _ (ulE W F) = F :=
    CoherentNerveUniverseLift.lowerF_liftF F
  rwa [e] at h2

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
