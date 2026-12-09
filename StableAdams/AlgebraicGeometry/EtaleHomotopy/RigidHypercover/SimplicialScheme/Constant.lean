module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConstantScheme
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid hypercoverings of a constant simplicial scheme

For a scheme `X` with constant simplicial scheme `cX`, the category of pointed rigid
hypercoverings of `cX` is equivalent to that of `X` (Isaksen, math/0106158, Lemma 6.5, pointed
version): `constEquiv : PointedRigidHypercover Ω X ≌ SimplicialRigidHypercover Ω (cS X)`, with
`constFunctor R = (n ↦ R)` and inverse the degree-`0` component.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

namespace SimplicialRigidHypercover

variable (Ω X) in
/-- The constant rigid hypercovering of `cX`. -/
def constObj (R : PointedRigidHypercover Ω X) : SimplicialRigidHypercover Ω (cS X) where
  hc _ := R.obj
  pointed _ := R.property
  str _ := RigidHypercover.MapOver.id R.obj

variable (Ω X) in
/-- `HRRₚ(X) ⥤ HRRₚ(cX)`. -/
def constFunctor : PointedRigidHypercover Ω X ⥤ SimplicialRigidHypercover Ω (cS X) where
  obj := constObj Ω X
  map f := ⟨fun _ => f.hom⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable (Ω X) in
/-- `HRRₚ(cX) ⥤ HRRₚ(X)`, the degree-`0` component. -/
def evalZero : SimplicialRigidHypercover Ω (cS X) ⥤ PointedRigidHypercover Ω X where
  obj S := ⟨S.hc ⦋0⦌, S.pointed ⦋0⦌⟩
  map f := ObjectProperty.homMk (f.c ⦋0⦌)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The degree-`n` component of a rigid hypercovering of `cX` is isomorphic to the degree-`0`
one, through the horizontal maps of `[0] ⟶ [n]` and `[n] ⟶ [0]`. -/
def compIso (S : SimplicialRigidHypercover Ω (cS X)) (n : SimplexCategory) :
    S.hc n ⟶ S.hc ⦋0⦌ :=
  (S.str (SimplexCategory.const ⦋0⦌ n 0)).toHom

/-- The inverse direction. -/
def compIsoInv (S : SimplicialRigidHypercover Ω (cS X)) (n : SimplexCategory) :
    S.hc ⦋0⦌ ⟶ S.hc n :=
  (S.str (SimplexCategory.isTerminalZero.from n)).toHom

variable (Ω X) in
/-- **Isaksen, Lemma 6.5** (pointed version): `HRRₚ(X) ≌ HRRₚ(cX)`. -/
def constEquiv : PointedRigidHypercover Ω X ≌ SimplicialRigidHypercover Ω (cS X) where
  functor := constFunctor Ω X
  inverse := evalZero Ω X
  unitIso := NatIso.ofComponents (fun _ => ⟨ObjectProperty.homMk (𝟙 _),
    ObjectProperty.homMk (𝟙 _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun S => ⟨⟨fun n => compIsoInv S n⟩, ⟨fun n => compIso S n⟩,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end SimplicialRigidHypercover

end StableAdams.EtaleHomotopyType
