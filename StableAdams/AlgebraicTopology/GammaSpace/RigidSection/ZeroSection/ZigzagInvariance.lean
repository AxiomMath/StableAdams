module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.GradingFiber
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.IntegralRank
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CospanHomotopyPullback
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher invariants along the rigid zero-section zigzag

The actual zero-section maps transport stable homotopy in every degree and
simple connectivity of each fixed grading fibre.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- A rigid weak zigzag identifies the stable groups of its literal zero sections. -/
theorem zeroStableEquiv_of_weaklyEquivalent {A B : RigSObj.{u}}
    (hAB : RigSObj.WeaklyEquivalent A B) (q : ℤ) :
    Nonempty (A.X.zeroGamma.nabla.stableHomotopyGroup q ≃+
      B.X.zeroGamma.nabla.stableHomotopyGroup q) := by
  induction hAB with
  | rel A B hr =>
      obtain ⟨h, hh⟩ := hr
      exact ⟨zeroNatStableEquiv h hh q⟩
  | refl A => exact ⟨AddEquiv.refl _⟩
  | symm A B _ ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.symm⟩
  | trans A B C _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁
      obtain ⟨e₂⟩ := ih₂
      exact ⟨e₁.trans e₂⟩

/-- Simple connectivity of a fixed zero grading fibre is invariant under a rigid equivalence. -/
theorem zeroNatGraded_fiber_simplyConnected_iff {A B : RigSObj.{u}}
    (h : A ⟶ B) (hh : RigSObj.IsEquiv h) (n : ℕ) (I : Vec n) :
    SimplyConnectedSpace (SSet.toTop.obj (A.X.zeroGraded.fiber n I)) ↔
      SimplyConnectedSpace (SSet.toTop.obj (B.X.zeroGraded.fiber n I)) := by
  have hw := zeroNatGraded_fiberWeak h hh n I
  constructor
  · intro hA
    letI := hA
    exact StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq
      (SSet.toTop.map ((RigSHom.zeroNatGraded h).fiberMap n I)).hom
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hw)
  · intro hB
    letI := hB
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.simplyConnected_of_weakHE hw

/-- A rigid zigzag preserves simple connectivity at the same level and grade, in either direction. -/
theorem zeroFiber_simplyConnected_iff_of_weaklyEquivalent {A B : RigSObj.{u}}
    (hAB : RigSObj.WeaklyEquivalent A B) (n : ℕ) (I : Vec n) :
    SimplyConnectedSpace (SSet.toTop.obj (A.X.zeroGraded.fiber n I)) ↔
      SimplyConnectedSpace (SSet.toTop.obj (B.X.zeroGraded.fiber n I)) := by
  induction hAB with
  | rel A B hr =>
      obtain ⟨h, hh⟩ := hr
      exact zeroNatGraded_fiber_simplyConnected_iff h hh n I
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
