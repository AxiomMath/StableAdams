module

public import StableAdams.CategoryTheory.Pro.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Simplicial
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.WithBase
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.WithBaseTerminal
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison pro-morphism for simplicial schemes

For a simplicial scheme `X_•` with locally noetherian terms:

* `SimplicialRigidHypercover.withBaseS T`: for a simplicial rigid cover `T` (an object of `RC(X_•)`),
  a pointed rigid hypercovering of `X_•` whose degree-`0` covers are the `T_p`; its horizontal maps
  exist by `RigidHypercover.exists_mapOver_withBase`;
* `SimplicialRigidHypercover.cover₀_initial`: the degree-`0` cover functor
  `HRRₚ(X_•) ⥤ RC(X_•)` is initial;
* `hypToCechSimp Ω X : hypProSimp Ω X ⟶ cechProSimp Ω X`: the comparison pro-morphism from the
  simplicial rigid hypercover type `diag π₀ U_{•,•}` to the rigid Čech type `X_ret`,
  built from the strict map `toCech` and the inverse of restriction along `cover₀`. This is the
  analogue in this model of the natural strict map of Friedlander's Prop. 8.2 (p. 72) for simplicial
  schemes; no equivalence is asserted.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SimplicialRigidHypercover

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj n)]

/-- The structure map of a simplicial rigid cover, transported to the base of `withBase`. -/
def strBase (T : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X) {m n : SimplexCategory} (α : m ⟶ n) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (X.map α.op) (RigidWithBase.withBase (T.cover n)).A₀
      (T.cover m) :=
  cast (by rw [RigidWithBase.withBase_A₀]) (T.str α)

/-- **The pointed rigid hypercovering of `X_•` with degree-`0` covers `T_p`.** -/
def withBaseS (T : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X) : SimplicialRigidHypercover Ω X where
  hc p := RigidWithBase.withBase (T.cover p)
  pointed p := RigidWithBase.withBase_pointed (T.cover p)
  str {m n} α := (RigidHypercover.exists_mapOver_withBase (RigidWithBase.withBase_pointed _)
    (T.cover m) (strBase T α)).some

/-- The degree-`0` covers of `withBaseS T` map to `T`. -/
def withBaseSHom (T : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X) : cover₀.obj (withBaseS T) ⟶ T :=
  ⟨fun p => eqToHom (RigidWithBase.withBase_A₀ (T.cover p))⟩

variable (Ω X) in
/-- **`cover₀ : HRRₚ(X_•) ⥤ RC(X_•)` is initial.** -/
theorem cover₀_initial : (cover₀ (Ω := Ω) (X := X)).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun T => ⟨withBaseS T, ⟨withBaseSHom T⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

end SimplicialRigidHypercover

variable (Ω : Type u) [Field Ω] (X : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian (X.obj n)]

/-- The simplicial rigid hypercover type as a pro-object. -/
abbrev hypProSimp : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨SimplicialRigidHypercover Ω X, SimplicialRigidHypercover.hyperType Ω X⟩

/-- The rigid Čech type as a pro-object. -/
abbrev cechProSimp : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X, StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X⟩

instance cover₀S_initial : (SimplicialRigidHypercover.cover₀ (Ω := Ω) (X := X)).Initial :=
  SimplicialRigidHypercover.cover₀_initial Ω X

/-- The strict comparison into the restricted Čech type. -/
def hypToMidSimp : hypProSimp Ω X ⟶ Pro.restrictObj (cechProSimp Ω X) SimplicialRigidHypercover.cover₀ :=
  Pro.strict (X := hypProSimp Ω X)
    (Y := Pro.restrictObj (cechProSimp Ω X) SimplicialRigidHypercover.cover₀) (𝟭 _)
    (SimplicialRigidHypercover.toCech Ω X)

/-- **Restriction of the Čech type to `HRRₚ(X_•)` is an isomorphism.** -/
def cechMidIsoSimp :
    cechProSimp Ω X ≅ Pro.restrictObj (cechProSimp Ω X) SimplicialRigidHypercover.cover₀ :=
  Pro.restrictIso (cechProSimp Ω X) SimplicialRigidHypercover.cover₀

/-- **The comparison pro-morphism for simplicial schemes**, from the simplicial rigid hypercover
type to the rigid Čech type. -/
def hypToCechSimp : hypProSimp Ω X ⟶ cechProSimp Ω X :=
  hypToMidSimp Ω X ≫ (cechMidIsoSimp Ω X).inv

end StableAdams.EtaleHomotopyType
