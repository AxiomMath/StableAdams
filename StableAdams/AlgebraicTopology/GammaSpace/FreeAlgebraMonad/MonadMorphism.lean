module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.CoendIso
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monad morphism `θ : D → R T L` and the right `D`-action on `T L`

* `thetaApp X : D X ⟶ R T L X`, `θ_X = D δ_X ≫ λ_{L X}`: `D δ` followed by the isomorphism
  `D R ≅ R T`; it is natural (`thetaApp_naturality`) and compatible with the units and the
  multiplications (`theta_eta`, `theta_mu`), where `R T L` carries the unit `δ` followed by
  `R η^T L` and the multiplication `R (T ε_{TL}) ≫ R μ^T_L`;
* `rightAct : D ⋙ L ⋙ T ⟶ L ⋙ T`, the right `D`-action `T L D → T T L → T L`
  (`rightActApp`: `T(L θ ≫ ε_{TL}) ≫ μ^T_L`), unital (`rightAct_unit`) and associative
  (`rightAct_assoc`).

Universe-general version of
`StableAdams/AlgebraicTopology/GammaSpace/FreeAlgebraMonad/UniverseZero/MonadMorphism.lean`: the label universe is `u`.
-/

open CategoryTheory

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend

/-! ### Syntactic forms of the structure maps -/

/-- `δ_X : X → R L X`, the Segal unit. -/
def delta (X : RedPi) : X ⟶ R.obj (L.obj X) := segalAdj.unit.app X
/-- `ε_Z : L R Z → Z`. -/
def eps (Z : PtSSet.{u}) : L.obj (R.obj Z) ⟶ Z := segalAdj.counit.app Z
/-- `λ_Z : D R Z ≅ R T Z`. -/
def lam (Z : PtSSet.{u}) : Dfun.obj (R.obj Z) ⟶ R.obj (Tfun.obj Z) := DRiso.hom.app Z
/-- `η^D`. -/
def etaD (X : RedPi) : X ⟶ Dfun.obj X := Dmonad.η.app X
/-- `μ^D`. -/
def muD (X : RedPi) : Dfun.obj (Dfun.obj X) ⟶ Dfun.obj X := Dmonad.μ.app X
/-- `η^T`. -/
def etaT (Z : PtSSet.{u}) : Z ⟶ Tfun.obj Z := Tmonad.η.app Z
/-- `μ^T`. -/
def muT (Z : PtSSet.{u}) : Tfun.obj (Tfun.obj Z) ⟶ Tfun.obj Z := Tmonad.μ.app Z

lemma delta_nat {X Y : RedPi} (f : X ⟶ Y) : f ≫ delta Y = delta X ≫ R.map (L.map f) :=
  segalAdj.unit.naturality f
@[reassoc] lemma eps_nat {Z W : PtSSet.{u}} (g : Z ⟶ W) : L.map (R.map g) ≫ eps W = eps Z ≫ g :=
  segalAdj.counit.naturality g
lemma tri_left (X : RedPi) : L.map (delta X) ≫ eps (L.obj X) = 𝟙 _ :=
  segalAdj.left_triangle_components X
lemma tri_right (Z : PtSSet.{u}) : delta (R.obj Z) ≫ R.map (eps Z) = 𝟙 _ :=
  segalAdj.right_triangle_components Z

@[reassoc] lemma tri_right_D (Z : PtSSet.{u}) :
    Dfun.map (delta (R.obj Z)) ≫ Dfun.map (R.map (eps Z)) = 𝟙 _ := by
  rw [← Dfun.map_comp, tri_right, CategoryTheory.Functor.map_id]
@[reassoc] lemma lam_nat {Z W : PtSSet.{u}} (g : Z ⟶ W) :
    Dfun.map (R.map g) ≫ lam W = lam Z ≫ R.map (Tfun.map g) := DRiso.hom.naturality g
lemma etaD_nat {X Y : RedPi} (f : X ⟶ Y) : f ≫ etaD Y = etaD X ≫ Dfun.map f :=
  Dmonad.η.naturality f
lemma muD_nat {X Y : RedPi} (f : X ⟶ Y) : Dfun.map (Dfun.map f) ≫ muD Y = muD X ≫ Dfun.map f :=
  Dmonad.μ.naturality f
lemma muT_nat {Z W : PtSSet.{u}} (g : Z ⟶ W) :
    Tfun.map (Tfun.map g) ≫ muT W = muT Z ≫ Tfun.map g := Tmonad.μ.naturality g
lemma lam_unit (Z : PtSSet.{u}) : etaD (R.obj Z) ≫ lam Z = R.map (etaT Z) := DRiso_unit Z
lemma lam_mul (Z : PtSSet.{u}) :
    muD (R.obj Z) ≫ lam Z = Dfun.map (lam Z) ≫ lam (Tfun.obj Z) ≫ R.map (muT Z) := DRiso_mul Z
lemma T_right_unit (Z : PtSSet.{u}) : Tfun.map (etaT Z) ≫ muT Z = 𝟙 _ := Tmonad.right_unit Z
lemma T_assoc (Z : PtSSet.{u}) : Tfun.map (muT Z) ≫ muT Z = muT (Tfun.obj Z) ≫ muT Z :=
  Tmonad.assoc Z

/-! ### The monad morphism -/

/-- `θ_X = D δ_X ≫ λ_{L X}`. -/
def thetaApp (X : RedPi) : Dfun.obj X ⟶ R.obj (Tfun.obj (L.obj X)) :=
  Dfun.map (delta X) ≫ lam (L.obj X)

lemma thetaApp_naturality {X Y : RedPi} (f : X ⟶ Y) :
    Dfun.map f ≫ thetaApp Y = thetaApp X ≫ R.map (Tfun.map (L.map f)) := by
  rw [thetaApp, thetaApp, ← Category.assoc, ← Dfun.map_comp, delta_nat, Dfun.map_comp,
    Category.assoc, lam_nat, ← Category.assoc]

lemma theta_eta (X : RedPi) : etaD X ≫ thetaApp X = delta X ≫ R.map (etaT (L.obj X)) := by
  rw [thetaApp, ← Category.assoc, ← etaD_nat, Category.assoc, lam_unit]

lemma theta_mu (X : RedPi) :
    muD X ≫ thetaApp X = (Dfun.map (thetaApp X) ≫ thetaApp (R.obj (Tfun.obj (L.obj X)))) ≫
      (R.map (Tfun.map (eps (Tfun.obj (L.obj X)))) ≫ R.map (muT (L.obj X))) := by
  rw [thetaApp, ← Category.assoc, ← muD_nat, Category.assoc, lam_mul]
  simp only [thetaApp, Functor.map_comp, Category.assoc]
  simp only [← lam_nat_assoc, tri_right_D_assoc]

/-! ### The right `D`-action on `T L` -/

/-- `κ_X : L D X → T L X`: `L θ_X` followed by `L R = 1`. -/
def kappa (X : RedPi) : L.obj (Dfun.obj X) ⟶ Tfun.obj (L.obj X) :=
  L.map (thetaApp X) ≫ eps (Tfun.obj (L.obj X))

lemma kappa_naturality {X Y : RedPi} (f : X ⟶ Y) :
    L.map (Dfun.map f) ≫ kappa Y = kappa X ≫ Tfun.map (L.map f) := by
  rw [kappa, kappa, ← Category.assoc, ← L.map_comp, thetaApp_naturality, L.map_comp,
    Category.assoc, eps_nat, Category.assoc]

/-- The right action, componentwise: `T(κ_X) ≫ μ^T_{L X}`. -/
def rightActApp (X : RedPi) : Tfun.obj (L.obj (Dfun.obj X)) ⟶ Tfun.obj (L.obj X) :=
  Tfun.map (kappa X) ≫ muT (L.obj X)

lemma rightActApp_naturality {X Y : RedPi} (f : X ⟶ Y) :
    Tfun.map (L.map (Dfun.map f)) ≫ rightActApp Y = rightActApp X ≫ Tfun.map (L.map f) := by
  rw [rightActApp, rightActApp, ← Category.assoc, ← Tfun.map_comp, kappa_naturality,
    Tfun.map_comp, Category.assoc, muT_nat, Category.assoc]

/-- **The right `D`-action on `T L`**: `T L D → T T L → T L`. -/
def rightAct : Dfun ⋙ L ⋙ Tfun ⟶ L ⋙ Tfun where
  app := rightActApp
  naturality _ _ f := rightActApp_naturality f

lemma kappa_unit (X : RedPi) : L.map (etaD X) ≫ kappa X = etaT (L.obj X) := by
  rw [kappa, ← Category.assoc, ← L.map_comp, theta_eta, L.map_comp, Category.assoc, eps_nat,
    ← Category.assoc, tri_left, Category.id_comp]

/-- **Unitality of the right action**: `T L η^D ≫ ρ = 1`. -/
theorem rightAct_unit (X : RedPi) :
    Tfun.map (L.map (Dmonad.η.app X)) ≫ rightAct.app X = 𝟙 _ := by
  change Tfun.map (L.map (etaD X)) ≫ Tfun.map (kappa X) ≫ muT (L.obj X) = 𝟙 _
  rw [← Category.assoc, ← Tfun.map_comp, kappa_unit, T_right_unit]

lemma kappa_mul (X : RedPi) :
    L.map (muD X) ≫ kappa X = kappa (Dfun.obj X) ≫ Tfun.map (kappa X) ≫ muT (L.obj X) := by
  rw [kappa, ← Category.assoc, ← L.map_comp, theta_mu, ← R.map_comp, L.map_comp, Category.assoc,
    eps_nat, thetaApp_naturality]
  simp only [kappa, Functor.map_comp, Category.assoc, eps_nat_assoc]

/-- **Associativity of the right action**: `T L μ^D ≫ ρ = ρ_D ≫ ρ`. -/
theorem rightAct_assoc (X : RedPi) :
    Tfun.map (L.map (Dmonad.μ.app X)) ≫ rightAct.app X =
      rightAct.app (Dfun.obj X) ≫ rightAct.app X := by
  change Tfun.map (L.map (muD X)) ≫ Tfun.map (kappa X) ≫ muT (L.obj X) =
    (Tfun.map (kappa (Dfun.obj X)) ≫ muT (L.obj (Dfun.obj X))) ≫ Tfun.map (kappa X) ≫
      muT (L.obj X)
  rw [← Category.assoc, ← Tfun.map_comp, kappa_mul, Tfun.map_comp, Tfun.map_comp,
    Category.assoc, Category.assoc, T_assoc, ← Category.assoc (Tfun.map (Tfun.map (kappa X))),
    muT_nat]
  simp only [Category.assoc]

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

end
