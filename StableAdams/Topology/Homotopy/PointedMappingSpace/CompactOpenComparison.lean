module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalenceHomotopyGroup
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkSmashPower
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
public import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.PLocalPicardGroup.HomotopyExcision

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u v

abbrev nativeBasedCompactOpen {A : Type u} [TopologicalSpace A] (a : A) :=
  {f : C(A,A) // f a = a}

def nativeMapStarToCompactOpen {A : Type u} [TopologicalSpace A] [T2Space A]
    [IsGeneratedBy tests.{u} A] (a : A) : C(MapStar.{u} a a, nativeBasedCompactOpen a) :=
  ⟨fun f => WithGeneratedByTopology.equiv (mapStarHomeomorph a a f),
    WithGeneratedByTopology.continuous_equiv.comp (mapStarHomeomorph a a).continuous⟩

theorem nativeMapStarToCompactOpen_bijective {A : Type u} [TopologicalSpace A] [T2Space A]
    [IsGeneratedBy tests.{u} A] (a : A) (b : MapStar.{u} a a) (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (nativeMapStarToCompactOpen a) (x := b) rfl) := by
  let e := mapStarHomeomorph a a
  have he := (isCubicalWeakEquivalence_homeomorph e).2.2 j b
  have eqn : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (nativeMapStarToCompactOpen a) (x := b) rfl =
      homotopyGroupKifyEquiv j (e b) ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (⟨e,e.continuous⟩ : C(_, _)) (x := b) rfl := by
    funext c
    induction c using Quotient.inductionOn with | h f => rfl
  rw [eqn]
  exact (homotopyGroupKifyEquiv j (e b)).bijective.comp he

private def conj {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : A ≃ₜ B) (h : e a = b) :
    nativeBasedCompactOpen a ≃ₜ nativeBasedCompactOpen b :=
  (Homeomorph.arrowCongr e e).subtype fun f => by
    change f a = a ↔ e (f (e.symm b)) = b
    rw [← h, e.symm_apply_apply]
    exact e.injective.eq_iff.symm

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
private abbrev a (m : ℕ) := rpt X (m+1)
private abbrev b (m : ℕ) := rpt (smallPointed X) (m+1)
private def chart (m : ℕ) := conj (smallPowerTensorHomeo X m) (smallPowerTensorHomeo_point X m)

def nativePositiveSmallCompactOpen (m : ℕ) : C(SM X (m+1), nativeBasedCompactOpen (b X m)) :=
  (⟨chart X m,(chart X m).continuous⟩ : C(_, _)).comp
    ((nativeMapStarToCompactOpen (a X m)).comp (hAutToMapStar (a X m)))

theorem nativePositiveSmallCompactOpen_bijective (m j : ℕ) (g : SM X (m+1)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1)) (nativePositiveSmallCompactOpen X m) (x := g) rfl) := by
  let i := hAutToMapStar (a X m)
  let w := nativeMapStarToCompactOpen (a X m)
  let e := chart X m
  have h := ((isCubicalWeakEquivalence_homeomorph e).2.2 (j+1) (w (i g))).comp
    ((nativeMapStarToCompactOpen_bijective (a X m) (i g) (j+1)).comp (sm_mapStar_homotopyGroup_bijective X (m+1) j g))
  convert h using 1
  apply Iff.of_eq
  apply congrArg Function.Bijective
  funext c
  induction c using Quotient.inductionOn with | h f => exact rfl

end StableAdams.EvenPicardSpectrum.MayRectification
