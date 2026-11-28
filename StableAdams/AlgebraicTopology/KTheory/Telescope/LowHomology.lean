module

public import Mathlib.Algebra.Category.ModuleCat.Products
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coproduct cofans of `ℤ`-modules

* `cofanPtAddEquivDFinsupp`: the point of a colimit coproduct cofan of `ℤ`-modules is additively the
  finitely supported dependent functions `Π₀ j, Z j`.
-/

noncomputable section

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- A coproduct cofan of `ℤ`-modules is additively the finitely supported sections. -/
def cofanPtAddEquivDFinsupp {J : Type} [DecidableEq J] {Z : J → ModuleCat.{0} ℤ} {c : Cofan Z}
    (hc : IsColimit c) : c.pt ≃+ Π₀ j, Z j :=
  let e := IsColimit.coconePointUniqueUpToIso hc (ModuleCat.coproductCoconeIsColimit Z)
  { toFun := fun x => e.hom.hom x
    invFun := fun y => e.inv.hom y
    left_inv := fun x => ConcreteCategory.congr_hom e.hom_inv_id x
    right_inv := fun y => ConcreteCategory.congr_hom e.inv_hom_id y
    map_add' := fun x y => map_add e.hom.hom x y }

end StableAdams.ConnectiveComplexKTheory.KGeom
