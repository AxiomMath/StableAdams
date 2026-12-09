module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.SpectrumHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private theorem cylinderEdge_map_comp {K L M : SSet.{1}} {a b : K _⦋0⦌}
    (e : K.Edge a b) (i : K ⟶ L) (j : L ⟶ M) :
    (e.map i).map j = e.map (i ≫ j) := by
  apply SSet.Edge.ext
  rfl

theorem gammaCutTrace_cylinder (B : GammaSpace.{1}) {K : SSet.{1}} [SSet.KanComplex K]
    (H : K ⊗ (Δ[1] : SSet.{1}) ⟶ PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)))
    (f₀ f₁ : K ⟶ PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)))
    (h₀ : CoCart.vI K 0 ≫ H = f₀) (h₁ : CoCart.vI K 1 ≫ H = f₁)
    {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) :
    gammaCutTrace B (e₀.map f₀) (e₁.map f₀) =
      gammaCutTrace B (e₀.map f₁) (e₁.map f₁) := by
  let j := PtSSet.toSSet.map B.nablaZeroIso.inv
  have h₀' : CoCart.vI K 0 ≫ (H ≫ j) = f₀ ≫ j :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ j) h₀)
  have h₁' : CoCart.vI K 1 ≫ (H ≫ j) = f₁ ≫ j :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ j) h₁)
  unfold gammaCutTrace
  simp only [cylinderEdge_map_comp]
  exact stableCutTrace_family B.nabla (H ≫ j) (f₀ ≫ j) (f₁ ≫ j) h₀' h₁' e₀ e₁

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
