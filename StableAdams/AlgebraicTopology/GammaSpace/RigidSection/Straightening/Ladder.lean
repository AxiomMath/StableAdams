module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The straightening step on commutative ladders

The straightening step is functorial in commutative ladders, strictly (not only in the homotopy
category):

* `midMap`, `hatMap`: the induced maps of the functorial factorizations and of the pullbacks of one
  step, with `iM_midMap`, `midMap_qM`, `hatMap_jM`, `hatMap_prM`;
* **equivalences go to equivalences**: if the vertical map on `X` is objectwise weak, then `midMap`
  is objectwise weak (`weq_midMap`); if moreover the backward legs `g₀`, `g₀'` are objectwise weak,
  then `hatMap` is objectwise weak (`weq_hatMap`), by two-out-of-three through the anodyne part and
  right properness.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

variable {C : Type w} [Category.{v} C]

section Step

variable {X Y₀ X₁ X' Y₀' X₁' : C ⥤ SSet.{u}} {f₀ : X ⟶ Y₀} {f₀' : X' ⟶ Y₀'} {g₀ : X₁ ⟶ Y₀} {g₀' : X₁' ⟶ Y₀'}
  (vX : X ⟶ X') (v₀ : Y₀ ⟶ Y₀') (sq : f₀ ≫ v₀ = vX ≫ f₀')

/-- The map of arrow diagrams of a commutative square. -/
def arrowMap : arrowF f₀ ⟶ arrowF f₀' where
  app c := Arrow.homMk (vX.app c) (v₀.app c) (by
    change vX.app c ≫ f₀'.app c = f₀.app c ≫ v₀.app c
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, sq])
  naturality _ _ h := Arrow.hom_ext _ _ (vX.naturality h) (v₀.naturality h)

/-- **The induced map of factorization middles.** -/
def midMap : mid f₀ ⟶ mid f₀' := Functor.whiskerRight (arrowMap vX v₀ sq) ffd.Z

theorem iM_midMap : iM f₀ ≫ midMap vX v₀ sq = vX ≫ iM f₀' :=
  NatTrans.ext (funext fun c => (ffd.i.naturality ((arrowMap vX v₀ sq).app c)).symm)

theorem midMap_qM : midMap vX v₀ sq ≫ qM f₀' = qM f₀ ≫ v₀ :=
  NatTrans.ext (funext fun c => ffd.p.naturality ((arrowMap vX v₀ sq).app c))

variable (v₁ : X₁ ⟶ X₁') (sg : v₁ ≫ g₀' = g₀ ≫ v₀)

/-- **The induced map of the straightened sources of one step.** -/
def hatMap : hat f₀ g₀ ⟶ hat f₀' g₀' :=
  pullback.lift (prM f₀ g₀ ≫ midMap vX v₀ sq) (jM f₀ g₀ ≫ v₁) (by
    rw [Category.assoc, midMap_qM, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, sg])

theorem hatMap_jM : hatMap vX v₀ sq v₁ sg ≫ jM f₀' g₀' = jM f₀ g₀ ≫ v₁ := pullback.lift_snd _ _ _

theorem hatMap_prM : hatMap vX v₀ sq v₁ sg ≫ prM f₀' g₀' = prM f₀ g₀ ≫ midMap vX v₀ sq := pullback.lift_fst _ _ _

theorem weq_midMap (hX : ObjWeak vX) : ObjWeak (midMap vX v₀ sq) := fun c =>
  SSetW.IsWeakEquivalence.of_comp_right (weq_iM f₀ c) (by
    rw [← NatTrans.comp_app, iM_midMap, NatTrans.comp_app]
    exact (hX c).comp (weq_iM f₀' c))

theorem weq_hatMap (hX : ObjWeak vX) (hg : ObjWeak g₀) (hg' : ObjWeak g₀') :
    ObjWeak (hatMap vX v₀ sq v₁ sg) := fun c =>
  SSetW.IsWeakEquivalence.of_comp_left (weq_prM f₀' g₀' hg' c) (by
    rw [← NatTrans.comp_app, hatMap_prM, NatTrans.comp_app]
    exact (weq_prM f₀ g₀ hg c).comp (weq_midMap vX v₀ sq hX c))

end Step

end StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
