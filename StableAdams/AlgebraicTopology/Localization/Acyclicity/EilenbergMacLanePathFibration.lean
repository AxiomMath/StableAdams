module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.PathFibration
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiber
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.ReducedAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inductive step through the Eilenberg–Mac Lane path fibration

Second paragraph of `proof-s-torsion-eilenberg-maclane-acyclicity`. For `m = n + 2 ≥ 2` the
endpoint fibration `Ω K(A,m) → P_* K(A,m) → K(A,m)` has contractible total space and fiber
pointed homotopy equivalent to `K(A, m-1)`. If `H̃_*(K(A,m-1); R) = 0`, the fiber is
`R`-acyclic, so the acyclic-fiber Serre edge (`SerreSS.isIso_singularHomology_of_acyclic_fiber`,
the bottom-row edge of the Serre spectral sequence with `R` coefficients) identifies
`H_*(P_* K(A,m); R)` with `H_*(K(A,m); R)`; the total space being contractible,
`H̃_*(K(A,m); R) = 0` (`isZero_reduced_KA_of_lower`).

The step uses no torsion hypothesis and works over every commutative ring `R`.
-/

open CategoryTheory Limits AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.EMPathFibration StableAdams.ArithmeticFractureSquare.HigherEM StableAdams.ArithmeticFractureSquare.Telescope

universe u

namespace StableAdams.ArithmeticFractureSquare.STorsionEM

variable (R : Type u) [CommRing R]

/-- Reduced acyclicity is invariant under homotopy equivalence. -/
theorem isZero_reduced_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y)
    (h : ∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
      (TopCat.of X))) (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj (TopCat.of Y)) :=
  (h n).of_iso (e.reducedSingularHomologyIso (ModuleCat.of R R) n).symm

/-- A based homotopy equivalence as an unbased one. -/
def BasedHomotopyEquiv.toHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (E : BasedHomotopyEquiv X Y x₀ y₀) : ContinuousMap.HomotopyEquiv X Y where
  toFun := E.toFun
  invFun := E.invFun
  left_inv := ⟨E.left.toHomotopy⟩
  right_inv := ⟨E.right.toHomotopy⟩

variable (A : Type u) [AddCommGroup A]

/-- **The fiber `Ω K(A, m)` is `R`-acyclic when `K(A, m-1)` is**, `m = n + 2`. -/
theorem isZero_reduced_loops_of_lower (n : ℕ)
    (h : ∀ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) k).obj
      (KLower A n))) (k : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) k).obj
      (TopCat.of (Loops (kPt A n)))) := by
  obtain ⟨-, -, -, -, E, -⟩ := exists_basedHomotopyEquiv_lower A n
  exact isZero_reduced_of_homotopyEquiv R (BasedHomotopyEquiv.toHomotopyEquiv E) h k

/-- **The inductive step**: if `H̃_*(K(A, m-1); R) = 0` then `H̃_*(K(A, m); R) = 0`, for
`m = n + 2 ≥ 2`, through the path fibration and the acyclic-fiber Serre edge. -/
theorem isZero_reduced_KA_of_lower (n : ℕ)
    (h : ∀ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) k).obj
      (KLower A n))) (k : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) k).obj (KA A n)) := by
  have : PathConnectedSpace (KA A n) := pathConnectedSpace_KA A n
  cases k with
  | zero => exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ _
  | succ k =>
    let E : TopCat.{u} := TopCat.of (pathsFrom (kPt A n))
    let p : E ⟶ KA A n := TopCat.ofHom (endpoint (kPt A n))
    have : ContractibleSpace E := contractibleSpace_pathsFrom (kPt A n)
    have : Nonempty (p.hom ⁻¹' {kPt A n}) := ⟨loopBase (kPt A n)⟩
    have : PathConnectedSpace (p.hom ⁻¹' {kPt A n}) := pathConnectedSpace_loopK A n
    have hF := isZero_reduced_loops_of_lower R A n h
    obtain ⟨h0, hpos⟩ :=
      (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected.reducedAcyclic_iff (R := R)
        (TopCat.of (p.hom ⁻¹' {kPt A n}))).1 hF
    have hiso := SerreSS.isIso_singularHomology_of_acyclic_fiber R p
      (isSerreFibration_endpoint (kPt A n)) (kPt A n) h0 hpos (k + 1)
    have hE : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
        (ModuleCat.of R R)).obj E) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ E (Nat.succ_ne_zero k)
    exact (hE.of_iso (asIso (((singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R R)).map p)).symm).of_iso
        ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) k).app (KA A n))

end StableAdams.ArithmeticFractureSquare.STorsionEM
