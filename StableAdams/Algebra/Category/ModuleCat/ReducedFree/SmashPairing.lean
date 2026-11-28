module

public import TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFree
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree

variable {R : Type u} [CommRing R]

def pairRight (X Y : Pointed.{u}) (x : X) : Lmod R Y →ₗ[R] Lmod R (X ⊗ Y) :=
  lift (M := ModuleCat.of R (Lmod R (X ⊗ Y)))
    ⟨fun y ↦ e (Pointed.smash.mk x y), by
      change e (Pointed.smash.mk x Y.point) = 0
      rw [Pointed.smash.mk_point_right]
      exact e_point (X ⊗ Y)⟩

theorem pairRight_e (X Y : Pointed.{u}) (x : X) (y : Y) :
    pairRight (R := R) X Y x (e y) = e (Pointed.smash.mk x y) :=
  lift_e _ _

theorem pairRight_point (X Y : Pointed.{u}) : pairRight (R := R) X Y X.point = 0 :=
  Lmod_ext fun y ↦ by
    rw [pairRight_e, Pointed.smash.mk_point_left, e_point]
    rfl

def pair (X Y : Pointed.{u}) :
    Lmod R X →ₗ[R] Lmod R Y →ₗ[R] Lmod R (X ⊗ Y) :=
  lift (M := ModuleCat.of R (Lmod R Y →ₗ[R] Lmod R (X ⊗ Y)))
    ⟨pairRight X Y, pairRight_point X Y⟩

theorem pair_e (X Y : Pointed.{u}) (x : X) (y : Y) :
    pair (R := R) X Y (e x) (e y) = e (Pointed.smash.mk x y) := by
  rw [pair, lift_e, pairRight_e]

def linearize : Pointed.{u} ⥤ Pointed.{u} := L R ⋙ U R

def pairMap (X Y : Pointed.{u}) :
    (linearize (R := R)).obj X ⊗ (linearize (R := R)).obj Y ⟶
      (linearize (R := R)).obj (X ⊗ Y) :=
  Pointed.smash.lift (fun a b ↦ pair X Y a b)
    (fun b ↦ by change pair X Y 0 b = 0; rw [map_zero]; rfl)
    (fun a ↦ by change pair X Y a 0 = 0; simp)

theorem pairMap_mk (X Y : Pointed.{u}) (a : Lmod R X) (b : Lmod R Y) :
    (pairMap X Y).toFun (Pointed.smash.mk a b) = pair X Y a b := (rfl)

theorem pair_natural {X Y X' Y' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : Lmod R X) (b : Lmod R Y) :
    Lmap (f ⊗ₘ g) (pair X Y a b) =
      pair X' Y' (Lmap f a) (Lmap g b) := by
  have h : (pair (R := R) X Y).compr₂ (Lmap (f ⊗ₘ g)) =
      (pair X' Y').compl₁₂ (Lmap f) (Lmap g) := by
    apply Lmod_ext
    intro x
    apply Lmod_ext
    intro y
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      pair_e, Lmap_e, Pointed.tensorHom_mk]
  exact congrArg (fun z ↦ z a b) h

theorem pairMap_natural {X Y X' Y' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((linearize (R := R)).map f ⊗ₘ (linearize (R := R)).map g) ≫ pairMap X' Y' =
      pairMap X Y ≫ (linearize (R := R)).map (f ⊗ₘ g) := by
  apply Pointed.tensor_ext
  intro a b
  exact (pair_natural f g a b).symm

end StableAdams.EilenbergMacLaneRingSpectrum
