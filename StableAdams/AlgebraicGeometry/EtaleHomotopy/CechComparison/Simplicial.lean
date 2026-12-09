module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison of the simplicial rigid hypercover type with the rigid Čech type

For a simplicial scheme `X_•`, the degree-`0` covers of a pointed rigid hypercovering `U` of `X_•`
form a simplicial rigid cover (`SimplicialRigidHypercover.cover₀`), and the unit maps
`U_{p,•} ⟶ Č(U_{p,0} → X_p)` assemble to a natural map of bisimplicial schemes. On diagonals of
`π₀` this is a natural map
`SimplicialRigidHypercover.toCech : hyperType Ω X ⟶ cover₀ ⋙ rigidCechType Ω X`
from the rigid hypercover type to the rigid Čech type. No equivalence is asserted.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

namespace RigidHypercover

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {T : RigidHypercover Ω Y} {R : RigidHypercover Ω X}

/-- The chosen degree-`0` cover map of a rigid map over `f`. -/
def MapOver.h₀ (φ : MapOver f T R) : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f T.A₀ R.A₀ :=
  (MapOver.exists_homOver₀ φ).choose

lemma MapOver.h₀_total (φ : MapOver f T R) :
    φ.h₀.total = T.e₀.inv ≫ φ.ψ.app (op ⦋0⦌) ≫ R.e₀.hom :=
  (MapOver.exists_homOver₀ φ).choose_spec

/-- The arrow map of the degree-`0` covers of a rigid map over `f`. -/
def arrowHomOver (φ : MapOver f T R) : Arrow.mk T.A₀.totalMap ⟶ Arrow.mk R.A₀.totalMap :=
  Arrow.homMk (f := Arrow.mk T.A₀.totalMap) (g := Arrow.mk R.A₀.totalMap) φ.h₀.total f
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap _)

/-- The map of augmented simplicial schemes of a rigid map over `f`. -/
def augmentedMapOver (φ : MapOver f T R) : T.augmented ⟶ R.augmented where
  left := φ.ψ
  right := f
  w := by
    ext n
    exact φ.hover n

lemma arrow₀_naturalityOver (φ : MapOver f T R) :
    SimplicialObject.Augmented.toArrow.map (augmentedMapOver φ) ≫ R.arrow₀ =
      T.arrow₀ ≫ arrowHomOver φ := by
  ext
  · change φ.ψ.app (op ⦋0⦌) ≫ R.e₀.hom = T.e₀.hom ≫ φ.h₀.total
    rw [MapOver.h₀_total, Iso.hom_inv_id_assoc]
  · change f ≫ 𝟙 X = 𝟙 Y ≫ f
    simp

lemma toCechNerve_naturalityOver (φ : MapOver f T R) :
    φ.ψ ≫ R.toCechNerve =
      T.toCechNerve ≫ Arrow.mapCechNerve (arrowHomOver φ) := by
  have h := congrArg (fun g => g.left)
    ((SimplicialObject.cechNerveAdjunction.homEquiv_naturality_left (augmentedMapOver φ)
      R.arrow₀).symm.trans (congrArg (SimplicialObject.cechNerveAdjunction.homEquiv _ _)
        (arrow₀_naturalityOver φ) |>.trans
      (SimplicialObject.cechNerveAdjunction.homEquiv_naturality_right T.arrow₀ _)))
  exact h

end RigidHypercover

namespace SimplicialRigidHypercover

variable {X : SimplicialObject Scheme.{u}}

/-- **The simplicial rigid cover of degree-`0` covers.** -/
def cover₀ : SimplicialRigidHypercover Ω X ⥤ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X where
  obj S := ⟨fun n => (S.hc n).A₀, fun α => (S.str α).h₀⟩
  map f := ⟨fun n => (f.c n).h₀.toHom⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The bisimplicial comparison map to the Čech nerves of the degree-`0` covers. -/
def toCechBisimplicial (S : SimplicialRigidHypercover Ω X) :
    bisimplicial S ⟶ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrows (cover₀.obj S) ⋙
      SimplicialObject.cechNerve where
  app n := (S.hc n.unop).toCechNerve
  naturality _ _ α := RigidHypercover.toCechNerve_naturalityOver (S.str α.unop)
lemma toCechBisimplicial_naturality {S S' : SimplicialRigidHypercover Ω X} (f : S ⟶ S') :
    bisimplicialMap f ≫ toCechBisimplicial S' =
      toCechBisimplicial S ≫ Functor.whiskerRight
        (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap (cover₀.map f)) SimplicialObject.cechNerve := by
  apply NatTrans.ext
  funext n
  exact RigidHypercover.toCechNerve_naturality (f.c n.unop)

variable [∀ n, IsLocallyNoetherian (X.obj n)]

variable (Ω X) in
/-- **The comparison map from the simplicial rigid hypercover type to the rigid Čech type of the
degree-`0` simplicial rigid cover**, natural on `HRRₚ(X_•)`. No equivalence is asserted. -/
def toCech : hyperType Ω X ⟶ cover₀ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X where
  app S := Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map (toCechBisimplicial S))
    StableAdams.AlgebraicPermutativeCategories.pi0
  naturality S S' f := by
    change Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map (bisimplicialMap f))
        StableAdams.AlgebraicPermutativeCategories.pi0 ≫
      Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map (toCechBisimplicial S'))
        StableAdams.AlgebraicPermutativeCategories.pi0 =
      Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map (toCechBisimplicial S))
        StableAdams.AlgebraicPermutativeCategories.pi0 ≫
      Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map (Functor.whiskerRight
        (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap (cover₀.map f)) SimplicialObject.cechNerve))
          StableAdams.AlgebraicPermutativeCategories.pi0
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, ← Functor.map_comp,
      ← Functor.map_comp, toCechBisimplicial_naturality]

end SimplicialRigidHypercover

end StableAdams.EtaleHomotopyType
