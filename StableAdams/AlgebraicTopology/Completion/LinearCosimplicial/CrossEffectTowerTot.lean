module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Product
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.SurjectiveReedyFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Tot` of the pairing of resolutions

* `rlp_I_tot_resPair`: `Tot` of the pairing `C^•(X × Y) ⟶ C^• X × C^• Y` is a trivial fibration;
* `subIncLin F`: the inclusion of a sub-object of a pointed linear object, as a linear map;
* `isWeakEquivalence_of_contr`: the map from a contractible simplicial set to `Δ[0]` is a weak
  equivalence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R]

/-- **`Tot` of the pairing is a trivial fibration.** -/
theorem rlp_I_tot_resPair {X Y : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) :
    I.rlp (Tot.map (resPair (R := R) x₀ y₀).φ) := by
  have hJ := (BKCoefficient.tot_fibration_of_reedyFib _ (reedyFib_of_linearHom_surjective
    (resPair (R := R) x₀ y₀).h (resPair_surjective x₀ y₀))).1
  have hW : SSetW.IsWeakEquivalence (Tot.map (resPair (R := R) x₀ y₀).φ) := by
    have h := isWeakEquivalence_projComparison_of_vertices (R := R) x₀ y₀
    rw [← tot_resPair_comp] at h
    exact SSetW.IsWeakEquivalence.of_comp_left
      (@SSetW.isWeakEquivalence_of_isIso _ _ (totProdIso (resPt (R := R) X x₀).Z
        (resPt (R := R) Y y₀).Z).hom (Iso.isIso_hom _)) h
  exact keyFacts.trivialFibration_of_fibration _ hJ hW

variable {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌}

/-- The inclusion of a sub-object as a linear map. -/
def subIncLin {A : PtLin R} (F : A.SubFam) : PtLin.Hom (PtLin.sub F) A :=
  ⟨PtLin.subInc F, PtLin.subIncHom F⟩

lemma isWeakEquivalence_of_contr {K : SSet.{u}} (h : Contr K) :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from K) :=
  isWeakEquivalence_of_rlp_I _ h

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
