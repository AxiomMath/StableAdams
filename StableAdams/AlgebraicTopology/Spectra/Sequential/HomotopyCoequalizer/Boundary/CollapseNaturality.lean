module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SuspensionBoundaryPushout

theorem positiveInterval_natural {E E' : Spectrum.{u}} (e : E ⟶ E') :
    tensorMapLeft e interval ≫ positiveInterval E' =
      positiveInterval E ≫ suspensionFunctor.map e := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x t
  cases t with
  | none =>
    have hp : PointedSmash.mk x (none : Option (interval.obj k)) =
        (((tensor E interval).E n).obj k).point :=
      PointedSmash.mk_point_right x
    rw [hp]
    exact ((((tensorMapLeft e interval ≫ positiveInterval E').f n).app k).map_point).trans
      ((((positiveInterval E ≫ suspensionFunctor.map e).f n).app k).map_point).symm
  | some t => rfl

theorem collapse_natural {E F E' F' : Spectrum.{u}} {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    (e : E ⟶ E') (f : F ⟶ F')
    (ha : a ≫ f = e ≫ a') (hb : b ≫ f = e ≫ b') :
    cylinderMap e f ha hb ≫ collapse a' b' = collapse a b ≫ suspensionFunctor.map e := by
  apply pushout.hom_ext
  · change base a b ≫ _ = base a b ≫ _
    rw [← Category.assoc, base_map, Category.assoc, base_collapse]
    rw [← Category.assoc (base a b), base_collapse]
    rw [← Category.assoc, Spectrum.toZero_ext (f ≫ Spectrum.toZero F')]
    rw [Category.assoc, Spectrum.fromZero_ext (Spectrum.fromZero (suspension E) ≫ suspensionFunctor.map e)]
    rfl
  · change homotopy a b ≫ _ = homotopy a b ≫ _
    rw [← Category.assoc, homotopy_map, Category.assoc, homotopy_collapse,
      ← Category.assoc, homotopy_collapse, positiveInterval_natural]

end StableAdams.SuspensionBoundaryPushout
