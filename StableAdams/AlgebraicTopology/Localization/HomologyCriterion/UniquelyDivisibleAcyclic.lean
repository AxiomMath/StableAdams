module

public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.TorsionEilenbergMacLane
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiber
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.ReducedAcyclic
import StableAdams.Algebra.Homology.BarComplex.UniquelyDivisibleAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Postnikov stages with uniquely `ℓ`-divisible homotopy are acyclic in characteristic `ℓ`

Let `ℓ` be a prime and `R` a commutative ring (in the universe of the spaces) with `ℓ = 0` in `R` in which every
integer prime to `ℓ` is a unit. For a path-connected space `Z` of pointed CW type with trivial `π₁` on which
multiplication by `ℓ` is bijective on every `π_n`, `n ≥ 2`:

* `isZero_reduced_KEM_of_bijective`: `H̃_*(K(A, m); R) = 0`, `m ≥ 1` (`hcAcyclic_of_bijective`, then the
  path-fibration induction);
* `isZero_reduced_P_of_bijective`: every finite Postnikov stage `P_m Z` is `R`-acyclic.
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovFibers
 SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.FilteredSpectral
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.EMPathFibration
  StableAdams.ArithmeticFractureSquare.HigherEM

variable (R : Type u) [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : R) = 0)
  (hunit : ∀ n : ℕ, ¬ ℓ ∣ n → IsUnit (n : R))

section EM

variable {A : Type u} [AddCommGroup A] (hb : Function.Bijective (fun x : A => ℓ • x))

include hℓ hunit hb in
/-- **`K(A, m)` is `R`-acyclic** for a uniquely `ℓ`-divisible `A`, `m ≥ 1`. -/
theorem isZero_reduced_KEM_of_bijective (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj (STorsionEM.KEM A m)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj (KLower A k))
  clear hm
  have hA : HCAcyclic R A := hcAcyclic_of_bijective ℓ hℓ hunit hb
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => exact (isZero_kernel_homAug R A).of_iso (redIsoZero R A).symm
    | succ n => exact (hA n).of_iso (redIsoSucc R A n).symm
  | succ k ih => exact STorsionEM.isZero_reduced_KA_of_lower R A k ih n

end EM

section Tower

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

include hℓ hunit in
/-- The stage fibre `F_m ≃ K(π_m Z, m)` is `R`-acyclic. -/
theorem isZero_reduced_Fib_of_bijective (k : ℕ)
    (hb : Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x)) (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
      (TopCat.of (Fib hZ hab k))) := by
  obtain ⟨-, -, -, -, e, -⟩ := exists_basedHomotopyEquiv_K hZ hab k
  exact STorsionEM.isZero_reduced_of_homotopyEquiv R
    (STorsionEM.BasedHomotopyEquiv.toHomotopyEquiv e)
    (isZero_reduced_KEM_of_bijective R ℓ hℓ hunit hb (k + 2) (by omega)) n

include hℓ hunit in
theorem isIso_singularHomology_proj_of_bijective (k : ℕ)
    (hb : Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x)) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (proj hZ hab (k + 1)))) := by
  have := pathConnectedSpace_P hZ hab (k + 1)
  have : PathConnectedSpace ((TopCat.ofHom (proj hZ hab (k + 1))).hom ⁻¹'
      {base hZ hab (k + 1)}) := pathConnectedSpace_Fib hZ hab k
  have : Nonempty ((TopCat.ofHom (proj hZ hab (k + 1))).hom ⁻¹' {base hZ hab (k + 1)}) :=
    ⟨fibBase hZ hab k⟩
  obtain ⟨h0, hpos⟩ :=
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected.reducedAcyclic_iff (R := R)
      (TopCat.of ((TopCat.ofHom (proj hZ hab (k + 1))).hom ⁻¹' {base hZ hab (k + 1)}))).1
      (isZero_reduced_Fib_of_bijective R ℓ hℓ hunit hZ hab k hb)
  exact SerreSS.isIso_singularHomology_of_acyclic_fiber R (TopCat.ofHom (proj hZ hab (k + 1)))
    (isSerreFibration_proj hZ hab k) (base hZ hab (k + 1)) h0 hpos n

include hℓ hunit in
/-- **The finite Postnikov stages are `R`-acyclic.** -/
theorem isZero_reduced_P_of_bijective
    (h1 : Function.Bijective (fun x : PiOneAb Z z₀ hab => ℓ • x)) (m : ℕ) (hm : 1 ≤ m)
    (hbij : ∀ k : ℕ, k + 2 ≤ m → Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x))
    (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj (P hZ hab m)) := by
  induction m, hm using Nat.le_induction generalizing n with
  | base => exact isZero_reduced_KEM_of_bijective R ℓ hℓ hunit h1 1 le_rfl n
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := pathConnectedSpace_P hZ hab (k + 2)
    cases n with
    | zero => exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ _
    | succ n =>
      have hlow := ih (fun j hj => hbij j (by omega)) (n + 1)
      have hlow' : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
          (ModuleCat.of R R)).obj (P hZ hab (k + 1))) :=
        hlow.of_iso ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _).symm
      have hiso := isIso_singularHomology_proj_of_bijective R ℓ hℓ hunit hZ hab k (hbij k (by omega)) (n + 1)
      exact (hlow'.of_iso (@asIso _ _ _ _ _ hiso)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _)

end Tower

end StableAdams.ArithmeticFractureSquare.SerreLocal
