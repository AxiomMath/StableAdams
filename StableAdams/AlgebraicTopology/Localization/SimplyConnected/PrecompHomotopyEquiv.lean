module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.PointedSphere
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
public import StableAdams.Topology.CWComplex.HomotopyType.Pointed
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionFibration
public import StableAdams.Topology.MappingSpace.PrecompositionHomotopy

@[expose] public section

open Topology Set CategoryTheory MonoidalCategory AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
universe u v w x

namespace StableAdams.ArithmeticFractureSquare.RHomologyLocalizationMapping

variable (S : Submonoid ℤ) {X Y : PtSp.{u}}
  [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]
  (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
  (hXc : HasPointedCWType X.carrier X.base)
  (hY : IsClosedHEP.{u} ({Y.base} : Set Y.carrier))
  (hYc : HasPointedCWType Y.carrier Y.base)
  (f : PtHom X Y)
  (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
    (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))).map (TopCat.ofHom f.toFun)))

def precompBasedEquiv {A : Type v} {B : Type w} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : BasedHomotopyEquiv A B a b) {Z : Type x} [TopologicalSpace Z]
    (z : Z) : ContinuousMap.HomotopyEquiv (MapStar.{u} b z) (MapStar.{u} a z) where
  toFun := precompStar.{u} e.toFun e.map_base z
  invFun := precompStar.{u} e.invFun e.inv_map_base z
  left_inv := by
    rw [precompStar_comp]
    have h := precompStar_homotopic.{u} (a₀ := b) (b₀ := b)
      (by simp [e.map_base, e.inv_map_base]) rfl e.right z
    exact ⟨h.some.cast rfl (by ext φ : 1; exact mapStar_ext fun _ ↦ rfl)⟩
  right_inv := by
    rw [precompStar_comp]
    have h := precompStar_homotopic.{u} (a₀ := a) (b₀ := a)
      (by simp [e.map_base, e.inv_map_base]) rfl e.left z
    exact ⟨h.some.cast rfl (by ext φ : 1; exact mapStar_ext fun _ ↦ rfl)⟩

end StableAdams.ArithmeticFractureSquare.RHomologyLocalizationMapping
