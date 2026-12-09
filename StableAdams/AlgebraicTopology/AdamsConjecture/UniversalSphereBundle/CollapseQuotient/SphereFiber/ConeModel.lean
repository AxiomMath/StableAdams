module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward transfer of simple connectivity

* `mono_cone_ι₀`, `mono_cone_ι₁`: the two end inclusions `W ⟶ W ⊗ Δ[1]` of the cylinder are
  monomorphisms;
* `simplyConnectedSpace_of_cubicalWeq_fwd`: simple connectivity transfers forward along a cubical
  weak equivalence;
* `simplyConnectedSpace_realization_of_weq`: simple connectivity of realizations transfers forward
  along a weak equivalence of simplicial sets.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {W K : SSet.{0}} (i : W ⟶ K) [Mono i] (t : W ⟶ Δ[0])

instance mono_cone_ι₁ : Mono (SSet.ι₁ (X := W)) := mono_of_mono_fac (SSet.ι₁_fst _)
instance mono_cone_ι₀ : Mono (SSet.ι₀ (X := W)) := mono_of_mono_fac (SSet.ι₀_fst _)

end Generic

/-- **Simple connectivity transfers forward along a cubical weak equivalence.** -/
theorem simplyConnectedSpace_of_cubicalWeq_fwd {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (g : C(A, B)) (hg : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence g) :
    SimplyConnectedSpace B := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hpc : PathConnectedSpace B := by
    refine ⟨⟨g a₀⟩, fun b b' => ?_⟩
    obtain ⟨e, he⟩ := hg.1 b
    obtain ⟨e', he'⟩ := hg.1 b'
    exact he.symm.trans ((PathConnectedSpace.joined e e').map g.continuous |>.trans he')
  have h1 : Subsingleton (HomotopyGroup (Fin 1) A a₀) :=
    StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected a₀
  have h2 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) := by
    have hb := hg.2.2 1 a₀
    exact (Function.Surjective.subsingleton hb.2 :)
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun b =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (g a₀) b) 1 h2

/-- Simple connectivity of realizations transfers forward along a weak equivalence of simplicial sets. -/
theorem simplyConnectedSpace_realization_of_weq {K L : SSet.{0}} (f : K ⟶ L) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f)
    [SimplyConnectedSpace (SSet.toTop.obj K)] : SimplyConnectedSpace (SSet.toTop.obj L) :=
  simplyConnectedSpace_of_cubicalWeq_fwd (SSet.toTop.map f).hom
    (isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _ hf)

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
