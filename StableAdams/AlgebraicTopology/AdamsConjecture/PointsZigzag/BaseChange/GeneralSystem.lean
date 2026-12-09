module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RigidNerveProper

@[expose] public section

/-!
# The integral-to-`ℂ`-form comparison of complex points is an isomorphism

For a simplicial `ℤ`-scheme `X` in the domain `CT`, the comparison `bcNat` from the `ℂ`-points
`X(ℂ)` to the discrete complex points of the base change `X_ℂ` is bijective in every degree
(`bcNat_bijective`), hence an isomorphism of simplicial sets (`isIso_bcNatG`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 8000000

variable {P' : GradedPermCat (Over specC)} {P : GradedPermCat (Over ZB)} (β : BCHom πZ P' P)
  (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom πZ)
  (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom πZ)

variable {β}

variable (β)

variable (hpt' : P'.BasepointFixed) (hpt : P.BasepointFixed)

/-! ### The points bridge -/

instance isIso_bcNatG (X : CT.FullSubcategory) : IsIso (bcNat.app X) := by
  have : ∀ s, IsIso ((bcNat.app X).app s) := fun s => (isIso_iff_bijective _).mpr (bcNat_bijective _ s)
  exact NatIso.isIso_of_isIso_app _

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

end StableAdams.ArithmeticFractureSquare.PointNerve
