module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ProductCoordinates
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level-zero smash identities and the three seams of κ̃

The level-zero coordinate of the original spectrum tensor `Spectrum.tensor R Δ[1]` is natural in
`R` and carries the named endpoints to the original `tensorEndpoint`. With the original cylinder
ends `endpoint_zero`/`endpoint_one`, this gives the three seams of κ̃ simplicially and after
realization in the archived interval coordinate. Source only; not elaborated.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

universe u

/-- The named endpoints in Mathlib vertex form, independent of `StableAdams.SectionedFibrationClassification.MapInv`. -/
noncomputable abbrev endLift (L : SSet.{u}) (e : Fin 2) : L ⟶ L ⊗ Δ[1] :=
  lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e))

theorem endIncl_eq_endLift (L : SSet.{u}) (e : Fin 2) : endIncl L e = endLift L e := by
  simp only [endIncl, endLift, vtx_eq_obj₀Equiv_symm]

theorem endLift_whisker {L K : SSet.{u}} (j : L ⟶ K) (e : Fin 2) :
    endLift L e ≫ (j ▷ Δ[1]) = j ≫ endLift K e := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [endLift]

/-- The level-zero coordinate `(a, t) ↦ a ∧ t₊` of the original spectrum tensor. -/
def levelSmash (R : Spectrum.{u}) :
    PtSSet.toSSet.obj (R.E 0) ⊗ Δ[1] ⟶ PtSSet.toSSet.obj ((Spectrum.tensor R Δ[1]).E 0) where
  app _ := TypeCat.ofHom (fun p => PointedSmash.mk p.1 (some p.2))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem levelSmash_natural {R R' : Spectrum.{u}} (g : R ⟶ R') :
    levelSmash R ≫ PtSSet.toSSet.map ((Spectrum.tensorMapLeft g Δ[1]).f 0) =
      (PtSSet.toSSet.map (g.f 0) ▷ Δ[1]) ≫ levelSmash R' := by
  ext k p
  rfl

theorem const_obj₀_eq_endpoint {L : SSet.{u}} (e : Fin 2) (k : SimplexCategoryᵒᵖ) (a : L.obj k) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e) : L ⟶ Δ[1]).app k a = endpoint e k := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

theorem endLift_levelSmash (R : Spectrum.{u}) (e : Fin 2) :
    endLift (PtSSet.toSSet.obj (R.E 0)) e ≫ levelSmash R =
      PtSSet.toSSet.map ((tensorEndpoint R e).f 0) := by
  have h : ∀ (k : SimplexCategoryᵒᵖ) (a : (PtSSet.toSSet.obj (R.E 0)).obj k),
      (levelSmash R).app k (a, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e) :
        PtSSet.toSSet.obj (R.E 0) ⟶ Δ[1]).app k a) =
      (PtSSet.toSSet.map ((tensorEndpoint R e).f 0)).app k a := fun k a => by
    rw [const_obj₀_eq_endpoint]
    rfl
  ext k a
  exact h k a

/-- An endpoint of the level-zero interval leg of a parallel cylinder, on any lift. -/
theorem endLift_intervalLeg {E F : Spectrum.{u}} (a b : E ⟶ F) {L : SSet.{u}}
    (j : L ⟶ PtSSet.toSSet.obj (E.E 0)) (e : Fin 2) :
    endLift L e ≫ (j ▷ Δ[1]) ≫ levelSmash E ≫
        PtSSet.toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy a b).f 0) =
      j ≫ PtSSet.toSSet.map ((tensorEndpoint E e ≫ StableAdams.FreeSequentialSpectra.homotopy a b).f 0) := by
  rw [← Category.assoc, endLift_whisker, Category.assoc, ← Category.assoc (endLift _ e),
    endLift_levelSmash, ← CategoryTheory.Functor.map_comp]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum
open RankOneFractureZero DerivedKappa

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap (GradedHom.f (adams p E eP eS eE e₁ e₃))
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "Rt" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj Xp
local notation "X1" => X₁ p E eP eS eE e₁ e₃
local notation "a1" => f₁ p E eP eS eE e₁ e₃
local notation "κl" => kappaLift p E eP eS eE e₁ e₃
local notation "Hk" => kappaHomotopy p E eP eS eE e₁ e₃
local notation "Lt" => PtSSet.toSSet.map (((Rt).map left).f 0)
local notation "bt" => PtSSet.toSSet.map
  ((StableAdams.FreeSequentialSpectra.base ((Rt).map left) ((Rt).map right)).f 0)
local notation "ht" => PtSSet.toSSet.map
  ((StableAdams.FreeSequentialSpectra.homotopy ((Rt).map left) ((Rt).map right)).f 0)

/-- The interval leg of κ̃ on `X₁ ⊗ Δ[1]`: the original interval leg of the replaced cylinder. -/
def kappaIntervalLeg :
    X1 ⊗ Δ[1] ⟶ PtSSet.toSSet.obj
      ((StableAdams.FreeSequentialSpectra.parallelCylinder ((Rt).map left) ((Rt).map right)).E 0) :=
  (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫ ht

/-- The vertical leg of κ̃: the fibrewise homotopy in the base. -/
def kappaVerticalLeg :
    X1 ⊗ Δ[1] ⟶ PtSSet.toSSet.obj
      ((StableAdams.FreeSequentialSpectra.parallelCylinder ((Rt).map left) ((Rt).map right)).E 0) :=
  Hk ≫ bt

local notation "GA" => kappaIntervalLeg p E eP eS eE e₁ e₃
local notation "GB" => kappaVerticalLeg p E eP eS eE e₁ e₃

theorem seam_zero : endLift X1 0 ≫ GA = κl ≫ Lt ≫ bt := by
  refine (endLift_intervalLeg ((Rt).map left) ((Rt).map right) κl 0).trans ?_
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg (fun m => κl ≫ PtSSet.toSSet.map (Spectrum.Hom.f m 0))
    (StableAdams.FreeSequentialSpectra.endpoint_zero ((Rt).map left) ((Rt).map right))

theorem seam_half : endLift X1 1 ≫ GA = endLift X1 0 ≫ GB := by
  refine (endLift_intervalLeg ((Rt).map left) ((Rt).map right) κl 1).trans ?_
  have h := kappaHomotopy_zero p E eP eS eE e₁ e₃
  rw [endIncl_eq_endLift] at h
  change _ = endLift X1 0 ≫ Hk ≫ bt
  rw [← Category.assoc, h, Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun m => κl ≫ PtSSet.toSSet.map (Spectrum.Hom.f m 0))
    (StableAdams.FreeSequentialSpectra.endpoint_one ((Rt).map left) ((Rt).map right))

theorem seam_one : endLift X1 1 ≫ GB = a1 ≫ κl ≫ Lt ≫ bt := by
  have h := kappaHomotopy_one p E eP eS eE e₁ e₃
  rw [endIncl_eq_endLift] at h
  change endLift X1 1 ≫ Hk ≫ bt = _
  rw [← Category.assoc, h]
  simp only [Category.assoc]

local notation "a₀" => (SSet.toTop.map (f₁ p E eP eS eE e₁ e₃)).hom

/-- The vertex leg of κ̃. -/
def kappaVertex : C(SSet.toTop.obj X1, SSet.toTop.obj (PtSSet.toSSet.obj
    ((StableAdams.FreeSequentialSpectra.parallelCylinder ((Rt).map left) ((Rt).map right)).E 0))) :=
  (SSet.toTop.map (κl ≫ Lt ≫ bt)).hom

theorem realLeg_endLift {L Y : SSet.{1}} (G : L ⊗ Δ[1] ⟶ Y) (e : Fin 2) (z : SSet.toTop.obj L) :
    realLeg G (endParam e, z) = SSet.toTop.map (endLift L e ≫ G) z := by
  rw [realLeg_end, endIncl_eq_endLift]

theorem realSeam_zero (z : SSet.toTop.obj X1) :
    realLeg GA (endParam 0, z) = kappaVertex p E eP eS eE e₁ e₃ z := by
  rw [realLeg_endLift, seam_zero]
  rfl

theorem realSeam_half (z : SSet.toTop.obj X1) :
    realLeg GA (endParam 1, z) = realLeg GB (endParam 0, z) := by
  rw [realLeg_endLift, realLeg_endLift, seam_half]

theorem realSeam_one (z : SSet.toTop.obj X1) :
    realLeg GB (endParam 1, z) = kappaVertex p E eP eS eE e₁ e₃ (a₀ z) := by
  rw [realLeg_endLift, seam_one, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
