module

public import StableAdams.AlgebraicTopology.SingularHomology.FiberDecomposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The virtual-rank components of the telescope are `BU_st`

* **`fibreStableHomeo z : Tel_z ≃ₜ BU_st`**: each virtual-rank component of the actual telescope is
  the stable classifier;
* `ofStableC z : C(BU_st, Tel)`, the inclusion of `BU_st` as the component of virtual rank `z`;
  `fibreIncl_comp_symm`: it is the fibre inclusion after `fibreStableHomeo.symm`.
-/

open CategoryTheory Limits Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Each virtual-rank component of the telescope is `BU_st`.** -/
def fibreStableHomeo (z : ℤ) : Fibre vrankC z ≃ₜ BUst where
  toFun x := toStable x.1
  invFun w := ⟨ofStable z w, rfl⟩
  left_inv := by
    rintro ⟨x, rfl⟩
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toStable.comp continuous_subtype_val
  continuous_invFun := (continuous_ofStable z).subtype_mk _

/-- The component of virtual rank `z`, as a map `BU_st → Tel`. -/
def ofStableC (z : ℤ) : C(BUst, Tel) := ⟨ofStable z, continuous_ofStable z⟩

theorem fibreIncl_comp_symm (z : ℤ) :
    (fibreInclC vrankC z).comp ⟨(fibreStableHomeo z).symm, (fibreStableHomeo z).symm.continuous⟩ = ofStableC z :=
  rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
