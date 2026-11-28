module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Pullback
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid pullback functor along a map of schemes

For `f : Y ⟶ X` with `Y` locally noetherian, the rigid pullback (Isaksen, math/0106158, Def. 6.8
and Prop. 6.10) is a functor `f^* : HRRₚ(X) ⥤ HRRₚ(Y)` (`PointedRigidHypercover.pullbackFunctor`).
A map `R ⟶ R'` in `HRRₚ(X)` induces a rigid map `f^*R ⟶ f^*R'` over `𝟙 Y`
(`PointedRigidHypercover.pullbackMapOver`), which gives the functor on morphisms.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

namespace PointedRigidHypercover

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsLocallyNoetherian Y]

/-- The rigid map over `𝟙 Y` between rigid pullbacks induced by a map in `HRRₚ(X)`. -/
def pullbackMapOver {R R' : PointedRigidHypercover Ω X} (h : R ⟶ R') :
    RigidHypercover.MapOver (𝟙 Y) (RigidHypercover.pullback f R.property)
      (RigidHypercover.pullback f R'.property) :=
  (RigidHypercover.exists_mapOver_pullback f R'.property
    (RigidHypercover.pullback_pointed f R.property)
    (((RigidHypercover.pullbackπ f R.property).comp (RigidHypercover.MapOver.ofHom h.hom)).congr
      (by simp))).some

variable (Ω) in
/-- **The rigid pullback functor** `f^* : HRRₚ(X) ⥤ HRRₚ(Y)`. -/
def pullbackFunctor : PointedRigidHypercover Ω X ⥤ PointedRigidHypercover Ω Y where
  obj R := ⟨RigidHypercover.pullback f R.property, RigidHypercover.pullback_pointed f R.property⟩
  map h := ObjectProperty.homMk (pullbackMapOver f h).toHom
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end PointedRigidHypercover

end StableAdams.EtaleHomotopyType
