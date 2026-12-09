module

public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.CubeCells
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Kification
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kification and homology equivalences

For a space `Y`, the continuous identity
`StableAdams.SectionedFibrationClassification.SingK.kCounit Y` from `Y` with its compactly
generated topology is a homology equivalence for any coefficients (`isHomologyEquiv_kCounit`), so
kification (`StableAdams.SectionedFibrationClassification.SingK.kMap`) preserves homology
equivalences (`IsHomologyEquiv.kMap`).
-/

open CategoryTheory Limits Topology Set

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.CubeAttachment

open StableAdams.ArithmeticFractureSquare.Serre

/-! ### Kification -/

theorem isHomologyEquiv_kCounit {C : Type v} [Category.{u} C] [Abelian C] [HasCoproducts.{u} C]
    (R : C) (Y : TopCat.{u}) : IsHomologyEquiv R (StableAdams.SectionedFibrationClassification.SingK.kCounit Y) := fun n =>
  ⟨⟨SSet.homologyMap (inv (TopCat.toSSet.map (StableAdams.SectionedFibrationClassification.SingK.kCounit Y))) R n, by
      rw [← SSet.homologyMap_comp, IsIso.hom_inv_id, SSet.homologyMap_id],
    by rw [← SSet.homologyMap_comp, IsIso.inv_hom_id, SSet.homologyMap_id]⟩⟩

/-- Kification preserves homology equivalences. -/
theorem IsHomologyEquiv.kMap {C : Type v} [Category.{u} C] [Abelian C] [HasCoproducts.{u} C]
    (R : C) {Y Y' : TopCat.{u}} {g : Y ⟶ Y'} (hg : IsHomologyEquiv R g) :
    IsHomologyEquiv R (StableAdams.SectionedFibrationClassification.SingK.kMap g) :=
  (isHomologyEquiv_iff_of_square R (i := StableAdams.SectionedFibrationClassification.SingK.kCounit Y)
    (i' := StableAdams.SectionedFibrationClassification.SingK.kCounit Y') (g := g) (g' := StableAdams.SectionedFibrationClassification.SingK.kMap g) rfl
    (isHomologyEquiv_kCounit R Y) (isHomologyEquiv_kCounit R Y')).1 hg

/-! ### Exact coproducts of vector spaces -/

instance (k : Type u) [Field k] (ι : Type u) :
    HasExactColimitsOfShape (Discrete ι) (ModuleCat.{u} k) := inferInstance

end StableAdams.ArithmeticFractureSquare.CubeAttachment
