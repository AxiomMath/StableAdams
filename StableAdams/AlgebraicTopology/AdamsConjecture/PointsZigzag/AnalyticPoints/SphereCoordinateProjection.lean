module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalRegularAction
import Mathlib.CategoryTheory.Sites.LocalSite
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forgetting the analytic comparison coordinates

* `prodFstS`, **`weq_prodFstS_of_wContr`**: the projection `K × Z ⟶ K` of simplicial sets is a weak equivalence when
  `Z` is weakly contractible (`weq_whiskerLeft`);
* `topFst` and `diagSing_topFst`: on diagonal singular sets the projection of a product of simplicial spaces is the
  projection of the product;
* `anForget J S : topDiag (anAct J S) ⟶ topDiag (anSphAct J S)`: the analytic splitting coordinate
  functor, which is an isomorphism (`isIso_anSplitCoord`), followed by the projection onto the
  sphere coordinates, at every grading and every support.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The projection of a product of simplicial sets. -/
def prodFstS (K Z : SSet.{0}) : StableAdams.ArithmeticFractureSquare.Bar.prodSSet K Z ⟶ K where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- **The projection off a weakly contractible factor is a weak equivalence.** -/
theorem weq_prodFstS_of_wContr (K Z : SSet.{0}) (hZ : WContr Z) : SSetW.IsWeakEquivalence (prodFstS K Z) := by
  have ht : SSetW.IsWeakEquivalence (toUnit Z) := by
    have h : toUnit Z = terminal.from Z ≫ (terminalIsTerminal.conePointUniqueUpToIso isTerminalTensorUnit).hom :=
      isTerminalTensorUnit.hom_ext _ _
    rw [h]
    exact hZ.comp (SSetW.isWeakEquivalence_of_isIso _)
  have e : prodFstS K Z = ((K ◁ toUnit Z) ≫ (ρ_ K).hom : K ⊗ Z ⟶ K) := rfl
  rw [e]
  exact (StableAdams.SectionedFibrationClassification.ProdWeak.weq_whiskerLeft _ _ ht).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The projection of a product of simplicial spaces. -/
def topFst (Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : topProd Y Z ⟶ Y where
  app _ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  naturality _ _ _ := rfl

theorem diagSing_topFst (Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diagSingMap (topFst Y Z) = (diagSingProdIso Y Z).hom ≫ prodFstS (diagSing Y) (diagSing Z) := rfl

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **Forgetting the analytic comparison coordinates**: split, then project onto the sphere coordinates. -/
def anForget : topDiag (anAct J S) ⟶ topDiag (anSphAct J S) :=
  (anSplitCoord J S).topDiagHom ≫ (topDiagProdIso (anSphAct J S) (anRegAct J)).hom ≫
    topFst (topDiag (anSphAct J S)) (topDiag (anRegAct J))

instance isIso_anSplitCoord : IsIso (anSplitCoord J S).topDiagHom := by
  have : (anSplitCoord J S).topDiagHom = (NatIso.ofComponents (fun s => TopCat.isoOfHomeo (anSplitHomeo J S s))
      (fun α => (anSplitCoord J S).topDiagHom.naturality α)).hom := rfl
  rw [this]; infer_instance

end StableAdams.ArithmeticFractureSquare.PointNerve
