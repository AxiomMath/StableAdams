module

public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiber
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.ReducedAcyclic
import StableAdams.AlgebraicTopology.Localization.Acyclicity.TorsionEilenbergMacLane
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite Postnikov stages with `S`-torsion homotopy are `R`-acyclic

Consider the finite tower `P_{n-1}Z`.
Its first stage is an `R`-acyclic `K(π₁Z,1)`, and each successive fiber is an `R`-acyclic
`K(π_iZ,i)`; the Serre sequence at every stage has only the bottom row and shows that
`P_{n-1}Z` is `R`-acyclic.

For the Postnikov tower `(P, base, unit, proj)` of a path-connected pointed CW-type `Z` with abelian
`π₁`, and a commutative ring `R` in which the elements of `S` are units: if `π₁ Z` and
`π_i Z` (`2 ≤ i ≤ m`) are elementwise `S`-torsion, then `H̃_*(P_m Z; R) = 0`
(`isZero_reduced_P`).

* `P₁ = K(π₁Z, 1)` is the homogeneous bar model, `R`-acyclic by
  `STorsionEM.isZero_reduced_KEM_of_sTorsion`;
* the stage fibre `F_m = p_m⁻¹(base)` is based homotopy equivalent to `K(π_m Z, m)`, hence
  `R`-acyclic; the acyclic-fibre Serre edge (`SerreSS.isIso_singularHomology_of_acyclic_fiber`,
  the bottom-row collapse) identifies `H_*(P_m; R)` with `H_*(P_{m-1}; R)`.
-/

open CategoryTheory Limits AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.PostnikovFibers
open scoped Topology Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)
  (R : Type u) [CommRing R]

/-- **The stage fibre `F_m` is `R`-acyclic** when `π_m Z` is elementwise `S`-torsion
(`m = k + 2`). -/
theorem isZero_reduced_Fib (S : Submonoid ℤ) (hS : ∀ s ∈ S, IsUnit (s : R)) (k : ℕ)
    (htors : ∀ a : Additive (π_ (k + 2) Z z₀), ∃ s ∈ S, s • a = 0) (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
      (TopCat.of (Fib hZ hab k))) := by
  obtain ⟨-, -, -, -, e, -⟩ := exists_basedHomotopyEquiv_K hZ hab k
  exact STorsionEM.isZero_reduced_of_homotopyEquiv R
    (STorsionEM.BasedHomotopyEquiv.toHomotopyEquiv e)
    (STorsionEM.isZero_reduced_KEM_of_sTorsion R S hS htors (k + 2) (by omega)) n

/-- **One stage**: the stage map `p_m : P_m → P_{m-1}` (`m = k + 2`) induces isomorphisms on
`H_*(-; R)` when `π_m Z` is elementwise `S`-torsion. -/
theorem isIso_singularHomology_proj (S : Submonoid ℤ) (hS : ∀ s ∈ S, IsUnit (s : R)) (k : ℕ)
    (htors : ∀ a : Additive (π_ (k + 2) Z z₀), ∃ s ∈ S, s • a = 0) (n : ℕ) :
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
      (isZero_reduced_Fib hZ hab R S hS k htors)
  exact SerreSS.isIso_singularHomology_of_acyclic_fiber R (TopCat.ofHom (proj hZ hab (k + 1)))
    (isSerreFibration_proj hZ hab k) (base hZ hab (k + 1)) h0 hpos n

/-- **The finite Postnikov stages are `R`-acyclic**: if `π₁ Z` and `π_i Z` for `2 ≤ i ≤ m` are
elementwise `S`-torsion, then `H̃_*(P_m Z; R) = 0` for every `m ≥ 1`. -/
theorem isZero_reduced_P (S : Submonoid ℤ) (hS : ∀ s ∈ S, IsUnit (s : R))
    (h1 : ∀ a : PiOneAb Z z₀ hab, ∃ s ∈ S, s • a = 0) (m : ℕ) (hm : 1 ≤ m)
    (htors : ∀ k : ℕ, k + 2 ≤ m → ∀ a : Additive (π_ (k + 2) Z z₀), ∃ s ∈ S, s • a = 0)
    (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj (P hZ hab m)) := by
  induction m, hm using Nat.le_induction generalizing n with
  | base => exact STorsionEM.isZero_reduced_KEM_of_sTorsion R S hS h1 1 le_rfl n
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := pathConnectedSpace_P hZ hab (k + 2)
    cases n with
    | zero => exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ _
    | succ n =>
      have hlow := ih (fun j hj => htors j (by omega)) (n + 1)
      have hlow' : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
          (ModuleCat.of R R)).obj (P hZ hab (k + 1))) :=
        hlow.of_iso ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _).symm
      have hiso := isIso_singularHomology_proj hZ hab R S hS k (htors k (by omega)) (n + 1)
      exact (hlow'.of_iso (@asIso _ _ _ _ _ hiso)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _)

end StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
