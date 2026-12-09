module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.CommaNerveDiagonal
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Rows
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.QuasiIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Theorem A for singular nerves, weak-equivalence version

**`weak_singNerveMap_of_wcontr`**: let `Φ : A → B` be a continuous internal functor such that

* the object space of `B` is discrete, and
* for every object `b` of `B`, the singular comma nerve `comCol Φ b` is weakly contractible (`WContr`).

Then `B_sing Φ : B_sing A → B_sing B` is a weak equivalence (geometric realization a weak homotopy equivalence).

The proof follows the homology version (`quasiIso_singNerveMap_of_acyclic`) on the same two-sided bisimplicial set,
with the homotopy invariance of the diagonal (`diag_weakEquivalence_of_levelwise`, inner and outer) in place
of the row and column theorems for chains:

* **`weak_diag_rows`**, **`weak_diag_cols`**: the diagonal of a rowwise or columnwise weak equivalence is one;
* **`weak_diag_vY`**: rows of `vY` are weak (over-category nerves, `weak_rowMap_vY`);
* **`weak_fst_of_wcontr`**: `L × K → L` is weak when `K` is weakly contractible; **`weak_diag_wY`**: columns of `wY`
  are disjoint unions of such projections (`sigMap_weak`);
* **`wcontr_comCol_id`**: the comma nerves of the identity are weakly contractible.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

open StableAdams.GammaSpaceHomotopyTheory

/-- **Rowwise weak equivalences have weak diagonals.** -/
theorem weak_diag_rows {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ q : ℕ, SSetW.IsWeakEquivalence (HZ.ConeBar.rowMap f q)) :
    SSetW.IsWeakEquivalence (diagSSetMap f) :=
  Diagonal.diag_weakEquivalence_of_levelwise_inner f fun n => h n.unop.len

/-- **Columnwise weak equivalences have weak diagonals.** -/
theorem weak_diag_cols {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ p : ℕ, SSetW.IsWeakEquivalence (f.app (op ⦋p⦌))) :
    SSetW.IsWeakEquivalence (diagSSetMap f) :=
  Diagonal.diag_weakEquivalence_of_levelwise f fun m => h m.unop.len

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

theorem weak_diag_vY : SSetW.IsWeakEquivalence (diagSSetMap (vY Φ)) :=
  weak_diag_rows _ fun j => weak_rowMap_vY Φ j

/-- **The projection `L × K → L` is weak when `K` is weakly contractible.** -/
theorem weak_fst_of_wcontr (L K : SSet.{0}) (hK : WContr K) : SSetW.IsWeakEquivalence (fst L K) := by
  have e : fst L K = (L ◁ toPt K) ≫ fst L (Δ[0] : SSet.{0}) := (whiskerLeft_fst _ _).symm
  have : IsIso (fst L (Δ[0] : SSet.{0})) :=
    ⟨⟨lift (𝟙 L) (toPt L), by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩⟩
  rw [e]
  exact (SSetW.isWeakEquivalence_whiskerLeft hK L).comp (SSetW.isWeakEquivalence_of_isIso _)

theorem weak_diag_wY [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, WContr (comCol Φ b)) :
    SSetW.IsWeakEquivalence (diagSSetMap (wY Φ)) := by
  refine weak_diag_cols _ fun p => ?_
  rw [colMap_wY_eq]
  have i1 := Iso.isIso_hom (colIso Φ p)
  have i2 := Iso.isIso_inv (sBColIso B p)
  exact (@SSetW.isWeakEquivalence_of_isIso _ _ _ i1).comp
    ((sigMap_weak _ fun b => weak_fst_of_wcontr _ _ (hK b)).comp (@SSetW.isWeakEquivalence_of_isIso _ _ _ i2))

/-- **The comma nerves of the identity are weakly contractible.** -/
theorem wcontr_comCol_id (b : B.Ob) : WContr (comCol (ContArrowFunctor.id B) b) := by
  have hd : SSetW.IsWeakEquivalence (diagSSetMap (comBisToPt (ContArrowFunctor.id B) b)) :=
    weak_diag_rows _ fun i => weak_rowMap_comBisToPt b i
  have e : toPt (comCol (ContArrowFunctor.id B) b) = (diagComBisIso (ContArrowFunctor.id B) b).inv ≫
      diagSSetMap (comBisToPt (ContArrowFunctor.id B) b) ≫
        toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj Δ[0])) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})))) :=
    isIso_toPt_of_subsingleton _ (fun _ => stdSimplex_zero_subsingleton _)
      (fun _ => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ 0))⟩)
  unfold WContr
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hd.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **The coordinate form of the weak Theorem A.** -/
theorem weak_sgnMap_of_wcontr [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, WContr (comCol Φ b)) :
    SSetW.IsWeakEquivalence (sgnMap Φ) := by
  have hv := weak_diag_vY Φ
  have hv1 := weak_diag_vY (ContArrowFunctor.id B)
  have hw := weak_diag_wY Φ hK
  have hw1 := weak_diag_wY (ContArrowFunctor.id B) (wcontr_comCol_id (B := B))
  have hc : SSetW.IsWeakEquivalence (diagSSetMap (cmpY Φ)) := by
    have e : diagSSetMap (cmpY Φ) ≫ diagSSetMap (wY (ContArrowFunctor.id B)) = diagSSetMap (wY Φ) := by
      rw [← diagSSetMap_comp, cmpY_wY]
    exact SSetW.IsWeakEquivalence.of_comp_left hw1 (e ▸ hw)
  have hs : SSetW.IsWeakEquivalence (diagSSetMap (sAMap Φ)) := by
    have e : diagSSetMap (vY Φ) ≫ diagSSetMap (sAMap Φ) =
        diagSSetMap (cmpY Φ) ≫ diagSSetMap (vY (ContArrowFunctor.id B)) := by
      rw [← diagSSetMap_comp, ← diagSSetMap_comp, cmpY_vY]
    exact SSetW.IsWeakEquivalence.of_comp_right hv (e ▸ hc.comp hv1)
  have e : sgnMap Φ = (diagSAIso A).inv ≫ diagSSetMap (sAMap Φ) ≫ (diagSAIso B).hom := rfl
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hs.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Theorem A for singular nerves, weak-equivalence version.** -/
theorem weak_singNerveMap_of_wcontr [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, WContr (comCol Φ b)) :
    SSetW.IsWeakEquivalence Φ.singNerveMap := by
  have e : Φ.singNerveMap = (sgnIso A).hom ≫ sgnMap Φ ≫ (sgnIso B).inv := by
    rw [← Category.assoc, ← sgnIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((weak_sgnMap_of_wcontr Φ hK).comp (SSetW.isWeakEquivalence_of_isIso _))

/-- Weak contractibility transfers from the internal comma category to the singular comma nerve. -/
theorem wcontr_comCol_of_commaCat (b : B.Ob) (h : WContr (commaCat Φ b).singNerve) : WContr (comCol Φ b) := by
  unfold WContr at h ⊢
  have e : toPt (comCol Φ b) = (commaNerveIso Φ b).inv ≫ toPt (commaCat Φ b).singNerve :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp h

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
