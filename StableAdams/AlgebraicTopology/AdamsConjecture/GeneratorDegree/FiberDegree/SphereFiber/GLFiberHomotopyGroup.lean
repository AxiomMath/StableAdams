module

import all TauCeti.AlgebraicTopology.Disk
import all TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.GLFiberHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# First homotopy of a positive unary GL fibre

The geometric fibre has first nonzero homotopy group ℤ, as follows from
its actual sphere homeomorphism.
-/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison TauCeti

noncomputable section
set_option maxHeartbeats 1800000

universe u v w

namespace StableAdams.RankOneFiberDegree

private theorem weak_firstHomotopy_iff {A : TopCat.{u}} {B : TopCat.{v}} (f : C(A, B))
    (hf : IsCubicalWeakEquivalence f) (n : ℕ) (M : Type w) [AddCommGroup M] :
    (∀ a : A, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) A a)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) A a) ≃+ M)) ↔
    (∀ b : B, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) B b)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) B b) ≃+ M)) := by
  let equiv (k : ℕ) (a : A) := Equiv.ofBijective (HomotopyGroup.map (N := Fin k) f
    (rfl : f a = f a)) (hf.2.2 k a)
  let mulEquiv (a : A) := MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n + 2)) f
    (rfl : f a = f a)) (hf.2.2 (n + 2) a)
  constructor
  · intro ha b
    obtain ⟨a, h⟩ := hf.1 b
    let γ := h.some
    obtain ⟨haLow, ⟨haTop⟩⟩ := ha a
    refine ⟨fun k hk => ?_, ⟨(basepointChangeMulEquiv γ (n + 2)).symm.toAdditive.trans
      ((mulEquiv a).symm.toAdditive.trans haTop)⟩⟩
    let : Subsingleton (HomotopyGroup (Fin k) A a) := haLow k hk
    exact ((equiv k a).trans (basepointChange γ k)).symm.injective.subsingleton
  · intro hb a
    obtain ⟨hbLow, ⟨hbTop⟩⟩ := hb (f a)
    refine ⟨fun k hk => ?_, ⟨(mulEquiv a).toAdditive.trans hbTop⟩⟩
    let : Subsingleton (HomotopyGroup (Fin k) B (f a)) := hbLow k hk
    exact (equiv k a).injective.subsingleton

theorem topWE_firstHomotopy_iff {A B : TopCat.{u}} (h : TopWE A B) (n : ℕ) (M : Type w) [AddCommGroup M] :
    (∀ a : A, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) A a)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) A a) ≃+ M)) ↔
    (∀ b : B, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) B b)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) B b) ≃+ M)) := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    exact weak_firstHomotopy_iff f hf n M
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ e e' => exact e.trans e'

/-- The actual geometric GL fibre in positive unary rank has lower
homotopy zero and first homotopy group infinite cyclic. -/
theorem positiveUnaryGLFibre_firstHomotopy (m : ℕ)
    (x : glFib (positiveAnalyticUnaryGrade m) rankOneSupport) :
    (∀ k < 2 * m + 2, Subsingleton (HomotopyGroup (Fin k)
      (glFib (positiveAnalyticUnaryGrade m) rankOneSupport) x)) ∧
    Nonempty (Additive (HomotopyGroup (Fin (2 * m + 2))
      (glFib (positiveAnalyticUnaryGrade m) rankOneSupport) x) ≃+ ℤ) := by
  let n := 2 * m
  let S := StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2)
  let h : 2 * (m + 1) = n + 2 := by dsimp [n]; omega
  let e₀ : glFib (positiveAnalyticUnaryGrade m) rankOneSupport ≃ₜ
      StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (2 * (m + 1)) :=
    (positiveUnaryGLFibreSphereHomeomorph m).trans
      ((diskBoundaryHomeomorph _).trans (LocalizedSphereDegree.uHomeo.{1} _).symm)
  let e : glFib (positiveAnalyticUnaryGrade m) rankOneSupport ≃ₜ S :=
    cast (congrArg (fun d => glFib (positiveAnalyticUnaryGrade m) rankOneSupport ≃ₜ
      StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere d) h) e₀
  let b := EuclideanSpace.basisFun (Fin (n + 3)) ℝ
  apply (weak_firstHomotopy_iff (A := glFib (positiveAnalyticUnaryGrade m) rankOneSupport)
    (B := TopCat.of S) ⟨e, e.continuous⟩ (isCubicalWeakEquivalence_homeomorph e) n ℤ).2
  intro y
  refine ⟨fun k hk => ?_, ⟨homotopyGroupSphereAddEquiv (n := n) b y⟩⟩
  exact subsingleton_homotopyGroup_sphere_of_lt (n := n + 2)
    (by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) (by simpa using hk) y

end StableAdams.RankOneFiberDegree
