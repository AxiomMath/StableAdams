module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.SmashPairing
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct

@[expose] public section

open CategoryTheory Simplicial

universe u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory

variable (R : Type u) [CommRing R]

def smashSlice (X Y : Pointed.{u}) (x : X) : Y ⟶ PointedSmash.obj X Y :=
  ⟨fun y ↦ PointedSmash.mk x y, PointedSmash.mk_point_right x⟩

theorem smashSlice_point (X Y : Pointed.{u}) :
    Lmap (R := R) (smashSlice X Y X.point) = 0 := by
  apply Lmod_ext
  intro y
  rw [Lmap_e]
  change e (PointedSmash.mk X.point y) = 0
  rw [PointedSmash.mk_point_left, e_point]

def smashStrength (X Y : Pointed.{u}) :
    PointedSmash.obj X ((linearize (R := R)).obj Y) ⟶
      (linearize (R := R)).obj (PointedSmash.obj X Y) :=
  PointedSmash.lift (fun x a ↦ Lmap (smashSlice X Y x) a)
    (fun a ↦ by
      change Lmap (smashSlice X Y X.point) a = 0
      rw [smashSlice_point]
      rfl)
    (fun x ↦ by
      change Lmap (smashSlice X Y x) 0 = 0
      exact map_zero _)

theorem smashStrength_mk (X Y : Pointed.{u}) (x : X) (a : Lmod R Y) :
    (smashStrength R X Y).toFun (PointedSmash.mk x a) =
      Lmap (smashSlice X Y x) a := rfl

theorem smashStrength_generator (X Y : Pointed.{u}) (x : X) (y : Y) :
    (smashStrength R X Y).toFun (PointedSmash.mk x (e y)) =
      e (PointedSmash.mk x y) :=
  Lmap_e (smashSlice X Y x) y

theorem smashStrength_linear_natural {X X' Y Y' : Pointed.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X) :
    (Lmap (R := R) (PointedSmash.map f g)).comp (Lmap (smashSlice X Y x)) =
      (Lmap (smashSlice X' Y' (f.toFun x))).comp (Lmap g) := by
  apply Lmod_ext
  intro y
  simp only [LinearMap.comp_apply, Lmap_e]
  rfl

theorem smashStrength_natural {X X' Y Y' : Pointed.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    PointedSmash.map f ((linearize (R := R)).map g) ≫ smashStrength R X' Y' =
      smashStrength R X Y ≫
        (linearize (R := R)).map (PointedSmash.map f g) := by
  apply PointedSmash.hom_ext
  intro x a
  exact (LinearMap.congr_fun (smashStrength_linear_natural R f g x) a).symm

def ptLinearize : PtSSet.{u} ⥤ PtSSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (linearize (R := R))

def ptStrength (X Y : PtSSet.{u}) :
    PtSSet.smash X ((ptLinearize R).obj Y) ⟶
      (ptLinearize R).obj (PtSSet.smash X Y) where
  app n := smashStrength R (X.obj n) (Y.obj n)
  naturality n m θ := smashStrength_natural R (X.map θ) (Y.map θ)

theorem ptStrength_natural {X X' Y Y' : PtSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    PtSSet.smashMap f ((ptLinearize R).map g) ≫ ptStrength R X' Y' =
      ptStrength R X Y ≫ (ptLinearize R).map (PtSSet.smashMap f g) :=
  NatTrans.ext (funext fun n ↦ smashStrength_natural R (f.app n) (g.app n))

end StableAdams.EilenbergMacLaneRingSpectrum
