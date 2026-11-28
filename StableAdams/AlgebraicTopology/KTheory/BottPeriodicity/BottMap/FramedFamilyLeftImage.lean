module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.Zigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The map `W_m ⟶ kuGeom₀` from the nerve of the frame action

* `ιW m : W_m ⟶ ∐ₙ W_n`, the summand inclusion;
* **`yOf m : W_m ⟶ kuGeom₀`**, the composite `W_m → ∐ W_n → ∐ singBar U(n) ≅ KGeom(𝟏) ≅ ∇(KGeom)₀`
  of the maps (`leftSig`, `kgeomOneIso`, `nablaZeroIso`);
* `kgeomOne_yOf`: under `kgeomOneIso`, `yOf m` sends a simplex `τ` to the pair of `m` and the image
  of `τ` under the projection `actionProj` of the action category.
-/

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Limits TopologicalSpace StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory ContArrowFunctor

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct

variable (m : ℕ)

/-- The summand inclusion `W_m ⟶ ∐ₙ W_n`. -/
def ιW : (frameAction m).actionCat.singNerve ⟶ WSig where
  app _ := TypeCat.ofHom fun τ => ⟨m, τ⟩
  naturality _ _ _ := rfl

/-- **The map `W_m ⟶ kuGeom₀`.** -/
def yOf : (frameAction m).actionCat.singNerve ⟶ PtSSet.toSSet.obj (kuGeom.E 0) :=
  ιW m ≫ leftSig ≫ kgeomOneIso.inv ≫ PtSSet.toSSet.map KGeom.nablaZeroIso.inv

theorem kgeomOne_yOf {Δ : SimplexCategoryᵒᵖ} (τ : (frameAction m).actionCat.singNerve.obj Δ) :
    kgeomOneIso.hom.app Δ ((yOf m).app Δ τ) = ⟨m, (actionProj (frameAction m)).singNerveMap.app Δ τ⟩ :=
  congrArg (fun f => f.app Δ (⟨m, (actionProj (frameAction m)).singNerveMap.app Δ τ⟩ :
    (sigmaSSet fun n => singBar (UG (Fin n))).obj Δ)) kgeomOneIso.inv_hom_id

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
