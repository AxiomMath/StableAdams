module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open scoped Topology.Homotopy

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def PiTwoTorsionFree (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (s : ℤ), s ≠ 0 →
    ∀ a : Additive (HomotopyGroup (Fin 2) X x), s • a = 0 → a = 0

private theorem torsionFree_pullback {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f)
    (ht : ∀ (s : ℤ), s ≠ 0 → ∀ b : B, s • b = 0 → b = 0)
    (s : ℤ) (hs : s ≠ 0) (a : A) (ha : s • a = 0) : a = 0 := by
  apply hf
  rw [map_zero]
  apply ht s hs
  rw [← map_zsmul, ha, map_zero]

theorem piTwoTorsionFree_of_weq_rev {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X,Y)) (hf : IsCubicalWeakEquivalence f)
    (hY : PiTwoTorsionFree Y) : PiTwoTorsionFree X := by
  intro x
  let φ := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2) f (rfl : f x = f x)).toAdditive
  apply torsionFree_pullback φ
  · exact Additive.ofMul.injective.comp ((hf.2.2 2 x).1.comp Additive.toMul.injective)
  · exact hY (f x)

theorem piTwoTorsionFree_of_weq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,Y)) (hf : IsCubicalWeakEquivalence f)
    (hX : PiTwoTorsionFree X) : PiTwoTorsionFree Y := by
  intro y
  let x : X := Classical.choice (inferInstance : Nonempty X)
  let e := (MulEquiv.ofBijective
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin 2) f (rfl : f x = f x)) (hf.2.2 2 x)).trans
      (basepointChangeMulEquiv (PathConnectedSpace.somePath (f x) y) 2)
  exact torsionFree_pullback e.symm.toAdditive.toAddMonoidHom
    e.symm.toAdditive.injective (hX x)

theorem simplyConnected_piTwoTorsionFree_iff_of_topWE {A B : TopCat.{u}} (h : TopWE A B) :
    (SimplyConnectedSpace A ∧ PiTwoTorsionFree A) ↔
      (SimplyConnectedSpace B ∧ PiTwoTorsionFree B) := by
  induction h with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    constructor
    · rintro ⟨hA, ht⟩
      have := hA
      have := StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq g hg
      exact ⟨inferInstance, piTwoTorsionFree_of_weq g hg ht⟩
    · rintro ⟨hB, ht⟩
      have := hB
      exact ⟨sc_of_weq_rev g hg, piTwoTorsionFree_of_weq_rev g hg ht⟩
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end StableAdams.RankOneFiberDegree
