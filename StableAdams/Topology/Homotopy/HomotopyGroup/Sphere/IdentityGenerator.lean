module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.CubicalComparison
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.InfiniteCyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The identity generator of the top homotopy group of a sphere

For `d = n + 1 ≥ 1` (in particular `d ≥ 2`), the class
`identityClass d ∈ π_d(S^d, north pole)` of the identity sphere map, transported to a cubical
class through the north-pole cube collapse (`StableAdams.SphereGenLoopComparison.mapEquiv`), is sent
to `1` by some isomorphism `π_d(S^d) ≃* Multiplicative ℤ` (`exists_mulEquiv_int_identityClass`).

The integral computation is in `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi`.
-/

noncomputable section

open scoped Topology Topology.Homotopy unitInterval
open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.NorthPoleCubeCollapse StableAdams.SphereGenLoopComparison

universe u

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### The identity class -/

/-- The identity map of `S^d` as a based sphere map at the north pole. -/
def identitySphereMap (d : ℕ) : BasedSphereMap d (Sphere d) (sphereNorthPole d) :=
  ⟨ContinuousMap.id _, rfl⟩

/-- The class `u ∈ π_{n+1}(S^{n+1}, N)` of the identity sphere map, i.e. of the north-pole cube
collapse `I^{n+1} → S^{n+1}` under the cube–sphere comparison. -/
def identityClass (n : ℕ) : HomotopyGroup.Pi (n + 1) (Sphere (n + 1)) (sphereNorthPole (n + 1)) :=
  (comparison n (sphereNorthPole (n + 1))).classEquiv ⟦identitySphereMap (n + 1)⟧

theorem identityClass_eq (n : ℕ) :
    identityClass n = ⟦toLoop n (sphereNorthPole (n + 1)) (identitySphereMap (n + 1))⟧ := rfl

/-- Naturality: `a_*(u)` is the class of `a` itself. -/
theorem map_identityClass (n : ℕ)
    (a : BasedSphereMap (n + 1) (Sphere (n + 1)) (sphereNorthPole (n + 1))) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) a.1 a.2 (identityClass n) =
      (comparison n (sphereNorthPole (n + 1))).classEquiv ⟦a⟧ := by
  rw [identityClass_eq, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  rfl

/-- Every class is represented by a based sphere map. -/
theorem exists_basedSphereMap (n : ℕ)
    (c : HomotopyGroup.Pi (n + 1) (Sphere (n + 1)) (sphereNorthPole (n + 1))) :
    ∃ a : BasedSphereMap (n + 1) (Sphere (n + 1)) (sphereNorthPole (n + 1)),
      (comparison n (sphereNorthPole (n + 1))).classEquiv ⟦a⟧ = c := by
  obtain ⟨q, rfl⟩ := ((comparison n (sphereNorthPole (n + 1))).classEquiv).surjective c
  induction q using Quotient.inductionOn with
  | h a => exact ⟨a, rfl⟩

/-- A monoid endomorphism of `Multiplicative ℤ` is a power map. -/
theorem multInt_endo_apply (φ : Multiplicative ℤ →* Multiplicative ℤ) (m : ℤ) :
    φ (Multiplicative.ofAdd m) = Multiplicative.ofAdd (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * m) := by
  have : Multiplicative.ofAdd m = (Multiplicative.ofAdd (1 : ℤ)) ^ m := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [this, map_zpow, ← ofAdd_toAdd (φ (Multiplicative.ofAdd 1)), ← ofAdd_zsmul, toAdd_ofAdd,
    smul_eq_mul, mul_comm]

/-- Some isomorphism `θ : π_d(S^d) ≅ ℤ`, `d = n + 1`,
sends the identity class to `1`. -/
theorem exists_mulEquiv_int_identityClass (n : ℕ) :
    ∃ θ : HomotopyGroup.Pi (n + 1) (Sphere (n + 1)) (sphereNorthPole (n + 1)) ≃* Multiplicative ℤ,
      θ (identityClass n) = Multiplicative.ofAdd 1 := by
  obtain ⟨θ₀⟩ := StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.pin_sphere_n_mulEquiv_int n (sphereNorthPole (n + 1))
  obtain ⟨a, ha⟩ := exists_basedSphereMap n (θ₀.symm (Multiplicative.ofAdd 1))
  let aStar := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n + 1)) a.1 a.2
  let φ : Multiplicative ℤ →* Multiplicative ℤ :=
    θ₀.toMonoidHom.comp (aStar.comp θ₀.symm.toMonoidHom)
  set m := Multiplicative.toAdd (θ₀ (identityClass n)) with hm
  have hu : identityClass n = θ₀.symm (Multiplicative.ofAdd m) := by
    rw [hm, ofAdd_toAdd, MulEquiv.symm_apply_apply]
  have hφ : φ (Multiplicative.ofAdd m) = Multiplicative.ofAdd 1 := by
    change θ₀ (aStar (θ₀.symm (Multiplicative.ofAdd m))) = _
    rw [← hu]
    change θ₀ (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) a.1 a.2 (identityClass n)) = _
    rw [map_identityClass, ha, MulEquiv.apply_symm_apply]
  rw [multInt_endo_apply] at hφ
  have hkm : Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * m = 1 :=
    Multiplicative.ofAdd.injective hφ
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkm with ⟨_, h1⟩ | ⟨_, h1⟩
  · refine ⟨θ₀, ?_⟩
    rw [← ofAdd_toAdd (θ₀ (identityClass n)), ← hm, h1]
  · refine ⟨θ₀.trans (MulEquiv.inv (Multiplicative ℤ)), ?_⟩
    rw [MulEquiv.trans_apply, ← ofAdd_toAdd (θ₀ (identityClass n)), ← hm, h1]
    rfl

/-- The case `d = n + 2 ≥ 2`. -/
theorem exists_mulEquiv_int_identityClass_two_le (n : ℕ) :
    ∃ θ : HomotopyGroup.Pi (n + 2) (Sphere (n + 2)) (sphereNorthPole (n + 2)) ≃* Multiplicative ℤ,
      θ (identityClass (n + 1)) = Multiplicative.ofAdd 1 :=
  exists_mulEquiv_int_identityClass (n + 1)

/-- Additive form: an additive isomorphism `θ : π_d(S^d) ≃+ ℤ`, `d = n + 2`, with `θ(u) = 1`. -/
theorem exists_addEquiv_int_identityClass_two_le (n : ℕ) :
    ∃ θ : Additive (HomotopyGroup.Pi (n + 2) (Sphere (n + 2)) (sphereNorthPole (n + 2))) ≃+ ℤ,
      θ (Additive.ofMul (identityClass (n + 1))) = 1 := by
  obtain ⟨θ, hθ⟩ := exists_mulEquiv_int_identityClass_two_le n
  exact ⟨MulEquiv.toAdditiveLeft θ, congrArg Multiplicative.toAdd hθ⟩

end StableAdams.ArithmeticFractureSquare.Serre
