module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
import Mathlib.CategoryTheory.Countable
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.UnaryRigidBorel

variable (grade : Fin 1 → ℕ) (support : Finset (Fin 1))

private abbrev objectChart :=
  (Homeomorph.prodUnique (∀ slot, (rigidFam 1 grade support).X slot) (GLPlus 1 grade)).trans
    (Homeomorph.piUnique fun slot => (rigidFam 1 grade support).X slot)

private abbrev labelChart :=
  (MulEquiv.prodUnique (M := ∀ slot, MatrixUnits (grade slot)) (N := GLPlus 1 grade)).trans
    (MulEquiv.piUnique fun slot => MatrixUnits (grade slot))

def toFactor :
    (rigidGL 1 grade support).actionCat.singNerve ⟶
      (fGL (grade 0) (decide (0 ∈ support))).actionCat.singNerve :=
  actMap _ _ (objectChart grade support) (objectChart grade support).continuous
    (labelChart grade).toMonoidHom ((continuous_apply (0 : Fin 1)).comp continuous_fst)
    (fun _ _ => rfl)

instance : IsIso (toFactor grade support) :=
  isIso_actMap _ _ (objectChart grade support) (labelChart grade)
    ((continuous_apply (0 : Fin 1)).comp continuous_fst)
    ((Homeomorph.piUnique fun slot => MatrixUnits (grade slot)).symm.continuous.prodMk
      continuous_const) (fun _ _ => rfl)

end StableAdams.PLocalStableAdamsConjecture.UnaryRigidBorel
