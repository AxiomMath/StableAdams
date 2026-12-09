module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.CircleQuotient
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Power
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison of the two circle/smash models

The circle comparison is the canonical isomorphism of two colimits of the same parallel pair
`Δ[0] ⇉ Δ[1]` (`StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.isColimit`); no definitional identification is used.
-/

open CategoryTheory MonoidalCategory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The two coequalizer presentations of the circle. -/
noncomputable def circleIsoSSet : SSet.S1 ≅ StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0} :=
  (colimit.isColimit _).coconePointUniqueUpToIso StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.isColimit.{0}

lemma quotient_circleIsoSSet_hom :
    SSet.S1.quotient ≫ circleIsoSSet.hom = StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot.{0} :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.isColimit.{0}
    WalkingParallelPair.one

lemma quot_circleIsoSSet_inv :
    StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot.{0} ≫ circleIsoSSet.inv = SSet.S1.quotient := by
  rw [← quotient_circleIsoSSet_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma circleIsoSSet_inv_point (d : SimplexCategoryᵒᵖ) :
    circleIsoSSet.inv.app d (StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}.obj d).point = PointedSSet.circle.point d := by
  let x : (Δ[0] : SSet.{0}).obj d := SSet.stdSimplex.const 0 0 d
  rw [← StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.vertex_comp_quot 0 d x]
  have h := congrArg (fun f => f.app d ((StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.vertex 0).app d x))
    quot_circleIsoSSet_inv
  exact h

lemma circleIsoSSet_hom_point (d : SimplexCategoryᵒᵖ) :
    circleIsoSSet.hom.app d (PointedSSet.circle.point d) = (StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}.obj d).point := by
  rw [← circleIsoSSet_inv_point]
  exact congrArg (fun f => f.app d (StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}.obj d).point) circleIsoSSet.inv_hom_id

/-- The retained circle maps to the Tau Ceti circle (as pointed simplicial sets). -/
noncomputable def ptCircleToPort :
    StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0} ⟶ PointedSSet.toSimplicialPointed.obj PointedSSet.circle where
  app d := ⟨circleIsoSSet.inv.app d, circleIsoSSet_inv_point d⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x =>
    congrArg (fun f => f x) (circleIsoSSet.inv.naturality θ))

/-- The Tau Ceti circle maps to the retained circle. -/
noncomputable def portToPtCircle :
    PointedSSet.toSimplicialPointed.obj PointedSSet.circle ⟶ StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0} where
  app d := ⟨circleIsoSSet.hom.app d, circleIsoSSet_hom_point d⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x =>
    congrArg (fun f => f x) (circleIsoSSet.hom.naturality θ))

/-- The circle comparison isomorphism `ptCircle ≅ toSimplicialPointed circle`. -/
noncomputable def ptCircleIso :
    StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0} ≅ PointedSSet.toSimplicialPointed.obj PointedSSet.circle where
  hom := ptCircleToPort
  inv := portToPtCircle
  hom_inv_id := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x =>
    congrArg (fun f => f.app d x) circleIsoSSet.inv_hom_id))
  inv_hom_id := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x =>
    congrArg (fun f => f.app d x) circleIsoSSet.hom_inv_id))

/-- The smash comparison `PtSSet.smash (toSP X) (toSP Y) ⟶ toSP (X ⊗ Y)`, `x ∧ y ↦ smashMk x y`. -/
@[no_expose] noncomputable def smashCmp (X Y : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash (PointedSSet.toSimplicialPointed.obj X)
      (PointedSSet.toSimplicialPointed.obj Y) ⟶ PointedSSet.toSimplicialPointed.obj (X ⊗ Y) where
  app d := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.lift (fun x y => PointedSSet.smashMk (n := d) x y)
    (fun y => PointedSSet.smashMk_point_left y) (fun x => PointedSSet.smashMk_point_right x)
  naturality _ _ _ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl

lemma smashCmp_mk (X Y : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (x : X.right.obj d)
    (y : Y.right.obj d) :
    ((smashCmp X Y).app d).toFun (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk (X := Pointed.of (X.point d))
      (Y := Pointed.of (Y.point d)) x y) = PointedSSet.smashMk x y := (rfl)

lemma smashCmp_natural {X X' Y Y' : PointedSSet.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap (PointedSSet.toSimplicialPointed.map f)
        (PointedSSet.toSimplicialPointed.map g) ≫ smashCmp X' Y' =
      smashCmp X Y ≫ PointedSSet.toSimplicialPointed.map (f ⊗ₘ g) := by
  refine NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun x y => ?_)
  change PointedSSet.smashMk (f.right.app d x) (g.right.app d y) =
    (f ⊗ₘ g).right.app d (PointedSSet.smashMk x y)
  exact (PointedSSet.tensorHom_app_smashMk (n := d) f g x y).symm

/-- The map `C → C^{∧1}`, `x ↦ [x]`. -/
noncomputable def toSmashPowOne (X : PointedSSet.{0}) : X ⟶ X.smashPow (Fin 1) :=
  Under.homMk
    { app d := TypeCat.ofHom fun x => PointedSSet.smashPowMk (n := d) (fun _ : Fin 1 => x)
      naturality _ _ θ := by
        ext x
        exact (PointedSSet.map_smashPowMk θ _).symm }
    (by
      ext d a
      change PointedSSet.smashPowMk (fun _ : Fin 1 => X.hom.app d a) = (X.smashPow (Fin 1)).hom.app d a
      rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashPowMk_eq_point_iff]
      exact ⟨0, rfl⟩)

lemma toSmashPowOne_app (X : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (x : X.right.obj d) :
    (toSmashPowOne X).right.app d x = PointedSSet.smashPowMk (fun _ : Fin 1 => x) := rfl

end StableAdams.SectionedFibrationClassification.SymSp
