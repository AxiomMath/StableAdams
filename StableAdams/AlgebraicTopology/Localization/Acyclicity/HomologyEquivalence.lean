module

public import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R`-homology equivalences of simply connected spaces are `R`-local `π_*`-equivalences

A map `f : X → Y` between pointed simply connected CW-type spaces which induces isomorphisms
on all `R`-homology groups induces isomorphisms `π_nX ⊗ R → π_nY ⊗ R` for all `n ≥ 2`.

Conventions (those of `StableAdams.ArithmeticFractureSquare.SimpleRAcyclic`).
* `S : Submonoid ℤ`, `R = S⁻¹ℤ = LocalizationCalculus.R S`; homology is Mathlib singular
  homology with coefficients `ULift.{u} (S⁻¹ℤ)` (the coefficient ring lives in the universe of
  the spaces), in every degree `n ≥ 0`.
* `X Y : Type u` are simply connected (Mathlib `SimplyConnectedSpace`: path connected with
  trivial fundamental groupoid) and of pointed CW type at `x₀`, `y₀`
  (`Telescope.HasPointedCWType`: based homotopy equivalent to a pointed Hausdorff CW complex);
  `f : C(X, Y)` is based, `f x₀ = y₀`. No well-pointedness is assumed.
* homotopy groups are Mathlib's cubical `π_ n`; `π_n ⊗ R` is `R ⊗[ℤ] Additive (π_ n X x₀)`
  for `n = k + 2`, and the comparison map is `R ⊗ π_n(f)`, `π_n(f) = HomotopyGroup.mapHom f hf`.

Proof.
* `F = p_f⁻¹(y₀) → M_f → Y`, the actual mapping-path fibration; `F` is path connected and simple
  (`fiber_pathConnected_simple`) and has pointed CW type (`hasPointedCWType_fiber`);
* `F` is `R`-acyclic (`isZero_reduced_fiber`): Serre spectral sequence with constant local
  system over the simply connected `Y`, first-nonzero-degree argument with the bottom-row edge
  surjective and `p_f * ` injective (`SimplyConnectedRComparison.Edge`);
* `simple_r_acyclic_space_homotopy` gives `π_iF ⊗ R = 0` for `i ≥ 1` (`fiber_sTorsion`,
  `fiber_sTorsion_piOne`, the latter covering the abelian `π₁F` needed at `n = 2`);
* exactness of `π_nF → π_nX → π_nY → π_{n-1}F` and exactness of `R ⊗ -`
  (`SimplyConnectedRComparison.Comparison`).
No ordinary Hurewicz theorem is applied to `F`, and surjectivity of the unlocalized `π₂(f)` is
not assumed.

The tensored long exact sequence is used through its
two four-term pieces (`S`-torsion kernel and cokernel of `π_n(f)`), which is equivalent.
-/

open CategoryTheory TensorProduct AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison

/-- **Each degree `n = k + 2`.** For a based map `f : (X, x₀) → (Y, y₀)` of simply connected
spaces of pointed CW type inducing isomorphisms on `H_*(-; R)`, the map
`R ⊗ π_n(f) : R ⊗ π_nX → R ⊗ π_nY` is bijective. -/
theorem bijective_lTensor_homotopyGroup (S : Submonoid ℤ) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y))
    (x₀ : X) (y₀ : Y) (hf : f x₀ = y₀) (hX : HasPointedCWType X x₀)
    (hY : HasPointedCWType Y y₀)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
        (ModuleCat.of (ULift.{u} (LocalizationCalculus.R S))
          (ULift.{u} (LocalizationCalculus.R S)))).map (TopCat.ofHom f)))
    (k : ℕ) :
    Function.Bijective ((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap.lTensor
        (LocalizationCalculus.R S)) := by
  subst hf
  obtain ⟨hab, h1⟩ := fiber_sTorsion_piOne S rfl hX hY hH
  have h2 := fiber_sTorsion S rfl hX hY hH
  exact bijective_lTensor_of_sTorsion S _
    (fun a ha => sTorsion_ker S f x₀ k (h2 k) a ha)
    (fun b => sTorsion_coker S f x₀ k (sTorsion_mul_of_clauses S hab h1 h2 k) b)

/-- Let `S ⊆ ℤ` be a
multiplicative submonoid and `R = S⁻¹ℤ`. Let `f : (X, x₀) → (Y, y₀)` be a based map between
simply connected spaces of pointed CW type which induces isomorphisms
`H_n(X; R) → H_n(Y; R)` for all `n` (coefficients `ULift R`). Then for every `n = k + 2 ≥ 2`
the induced map `π_nX ⊗_ℤ R → π_nY ⊗_ℤ R` (written `R ⊗[ℤ] -`) is an isomorphism. -/
theorem simply_connected_r_homology_homotopy_comparison (S : Submonoid ℤ) {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) (y₀ : Y) (hf : f x₀ = y₀) (hX : HasPointedCWType X x₀)
    (hY : HasPointedCWType Y y₀)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
        (ModuleCat.of (ULift.{u} (LocalizationCalculus.R S))
          (ULift.{u} (LocalizationCalculus.R S)))).map (TopCat.ofHom f))) :
    ∀ k : ℕ, Function.Bijective ((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap.lTensor
        (LocalizationCalculus.R S)) :=
  bijective_lTensor_homotopyGroup S f x₀ y₀ hf hX hY hH

end StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison
