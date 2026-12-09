module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectEvaluation
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The endpoint map of the path space of a Kan complex is a Kan fibration

For a simplicial set `W`, `EqArrPow.ends W : W^I → W × W` is a retract of the restriction to
`∂Δ[1]` (`endsRetract`), hence a Kan fibration when `W` is a Kan complex (`ends_fibration`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace DerPB

universe u

open SSet SSet.modelCategoryQuillen FunComplex StableAdams.GammaSpaceHomotopyTheory

/-! ### `ends` is a Kan fibration -/

section Ends

variable (W : SSet.{u})

/-- `ends : W^I → W × W` is a retract of the restriction to `∂Δ[1]`. -/
noncomputable def endsRetract :
    RetractArrow (EqArrPow.ends W) (ProductCone.restr (X := W) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) where
  i := Arrow.homMk (𝟙 _) (EqArrPow.ψ W) (by rw [Category.id_comp]; exact (EqArrPow.ends_ψ W).symm)
  r := Arrow.homMk (𝟙 _) (EqArrPow.χ W) (by rw [Category.id_comp]; exact (EqArrPow.restr_χ W).symm)
  retract := by
    apply Arrow.hom_ext
    · exact Category.id_comp _
    · exact EqArrPow.ψ_χ W

instance ends_fibration [KanComplex W] : Fibration (EqArrPow.ends W) := by
  have h := MapPathT.restr_fibration (B := W) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  rw [fibration_iff] at h ⊢
  exact MorphismProperty.of_retract (endsRetract W) h

end Ends

variable {X Y Z : SSet.{u}} (k : X ⟶ Z) (l : Y ⟶ Z)

end DerPB

end StableAdams.SectionedFibrationClassification
