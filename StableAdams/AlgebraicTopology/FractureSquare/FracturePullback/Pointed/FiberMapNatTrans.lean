module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapUnitCounitLegs
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

/-!
# Pointed functors and natural transformations on strict squares of pointed spaces

* `tf`, `tf_square`: the underlying continuous maps of a pointed functor applied to a strict square of pointed
  spaces commute;
* `tf_nat`, `hd_nat`: the naturality squares of a natural transformation `α : F ⟶ G` of functors
  `PtCat ⥤ PtCat`, on underlying continuous maps and on points;
* `sing_vertex`, `fpbC`, **`fracMapV_sing`**: at `Sing` of a pointed map, the fixed-localization fracture-pullback
  map `fracMapV` is literally `fpbMap` (definitional).
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

section NatTrans

/-- A pointed space viewed from `PtCat`. -/
def pc (A : PtCat.{u}) : PtSp.{u} := A

/-- The underlying continuous map of a morphism of pointed spaces. -/
abbrev tf {A B : PtCat.{u}} (f : A ⟶ B) : C((pc A).carrier, (pc B).carrier) :=
  (f : PtHom (A : PtSp.{u}) B).toFun

theorem tf_comp {A B C : PtCat.{u}} (f : A ⟶ B) (g : B ⟶ C) : tf (f ≫ g) = (tf g).comp (tf f) := rfl

variable (F G : PtCat.{u} ⥤ PtCat.{u}) (α : F ⟶ G) {X Y X' Y' : PtCat.{u}} (q : X ⟶ Y) (q' : X' ⟶ Y')
  (bE : X ⟶ X') (bB : Y ⟶ Y') (e : q ≫ bB = bE ≫ q')

include e in
theorem tf_square : (tf (F.map q')).comp (tf (F.map bE)) = (tf (F.map bB)).comp (tf (F.map q)) := by
  rw [← tf_comp, ← tf_comp, ← F.map_comp, ← F.map_comp, e]

theorem tf_nat {A B : PtCat.{u}} (f : A ⟶ B) : (tf (α.app B)).comp (tf (F.map f)) = (tf (G.map f)).comp (tf (α.app A)) := by
  rw [← tf_comp, ← tf_comp, α.naturality]

theorem hd_nat {y₀ : (pc (F.obj Y)).carrier} {y₀' : (pc (F.obj Y')).carrier}
    (hb : tf (F.map bB) y₀ = y₀') : tf (G.map bB) (tf (α.app Y) y₀) = tf (α.app Y') y₀' :=
  (DFunLike.congr_fun (tf_nat F G α bB) y₀).symm.trans (congrArg (tf (α.app Y')) hb)

end NatTrans

section Binding

variable (p : ℕ) [hp : Fact p.Prime]

/-- `Sing` of a pointed map preserves the base vertex. -/
theorem sing_vertex {X Y : PtSp.{u}} (f : PtHom X Y) :
    (TopCat.toSSet.map (TopCat.ofHom f.toFun)).app _ (sx₀ X) = sx₀ Y :=
  congrArg (TopCat.toSSetObj₀Equiv (X := TopCat.of Y.carrier)).symm f.map_base

/-- `fpbMap p f` with its source and target written as the fixed-localization fracture pullbacks of
`Sing X`, `Sing Y` at their base vertices. -/
abbrev fpbC {X Y : PtSp.{u}} (f : PtHom X Y) :
    letI := kan_completion_SX p X; letI := kan_completion_SX p Y
    C(FracPullback (κK p (singX X) (sx₀ X)), FracPullback (κK p (singX Y) (sx₀ Y))) := (fpbMap p f).toFun

/-- **The `P_O` map of `Sing f` (`fracMapV`) is `fpbMap p f`.** -/
theorem fracMapV_sing {X Y : PtSp.{u}} (f : PtHom X Y) :
    letI := kan_completion_SX p X; letI := kan_completion_SX p Y
    fracMapV p (TopCat.toSSet.map (TopCat.ofHom f.toFun)) (sx₀ X) (sing_vertex f) = fpbC p f := by
  rfl

end Binding

end StableAdams.ArithmeticFractureSquare.ModP
