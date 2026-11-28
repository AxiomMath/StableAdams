module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

@[expose] public section

/-!
# The top homotopy group of a sphere via Hurewicz and the basis orientation

`sphereTopHomotopyAddEquiv` is `TauCeti.homotopyGroupSphereAddEquiv`. For a real inner-product space `E` with an orthonormal basis `b` indexed by
`Fin (n + 3)` and a point `x` of its unit sphere, the additive isomorphism
`π_{n+2}(S(E), x) ≃+ ℤ` is the cubical Hurewicz isomorphism
`π_{n+2}(S(E), x) ≃+ H_{n+2}(S(E); ℤ)` (valid because `S(E)` is `(n+1)`-connected), followed by
the identification of `H_{n+2}` with reduced homology and the isomorphism `H̃_{n+2}(S(E); ℤ) ≅ ℤ`
determined by `b`.
-/

open Metric CategoryTheory Module

namespace StableAdams.ArithmeticFractureSquare.Serre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The unit sphere of `E` (with an orthonormal basis indexed by `Fin (n + 3)`) is
`(n + 1)`-connected at every point: `π_k(S(E), x)` is trivial for `k < n + 2`. -/
theorem sphere_homotopyGroup_subsingleton_below (b : OrthonormalBasis (Fin (n + 3)) ℝ E)
    (x : sphere (0 : E) 1) :
    ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) x) := fun k hk =>
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := n + 2)
    (by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]) (by simpa using hk) x

/-- The Hurewicz-and-orientation isomorphism `π_{n+2}(S(E), x) ≃+ ℤ`, as a definition. -/
noncomputable abbrev sphereTopHomotopyAddEquiv (b : OrthonormalBasis (Fin (n + 3)) ℝ E)
    (x : sphere (0 : E) 1) : Additive (HomotopyGroup.Pi (n + 2) (sphere (0 : E) 1) x) ≃+ ℤ :=
  TauCeti.homotopyGroupSphereAddEquiv b x

end StableAdams.ArithmeticFractureSquare.Serre
