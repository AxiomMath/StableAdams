module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.Concatenation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized sphere concatenation on simplices

At universe `0`, write `Sₙ = PointedSSet.circle.smashPow (Fin n)` for the Tau Ceti sphere levels
(`S`) and `Cⁿ = powObj PtCGWH.circle (Fin n)` for the native ones (`T`). The native concatenation
`nativeAppend n m : Cⁿ ∧ Cᵐ ⟶ Cⁿ⁺ᵐ` is `powAppend ≫ powReindex finSumFinEquiv`.
`portAppend_simplex`: after `portSphereLevelHomeo`, the realized concatenation
`portAppend n m : Sₙ ⊗ Sₘ ⟶ Sₙ₊ₘ` sends the realized simplex `[x ∧ y]` at `t` to the native
concatenation of the images of the realized simplices of `x` and `y` at `t`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.SphereConcatenationCoherence

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.RealizedSmashPower StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation

/-! ### Realized pointed maps -/

/-- The realization of a pointed simplicial map, on the retained pointed models. -/
noncomputable abbrev realMap {X X' : PointedSSet.{0}} (f : X ⟶ X') :
    |toSSet.obj (PointedSSet.toSimplicialPointed.obj X)| →
      |toSSet.obj (PointedSSet.toSimplicialPointed.obj X')| :=
  SSet.toTop.map (toSSet.map (PointedSSet.toSimplicialPointed.map f))

/-! ### The concatenations -/

/-- The native concatenation `Cⁿ ∧ Cᵐ ⟶ Cⁿ⁺ᵐ` of `TopSp`. -/
noncomputable abbrev nativeAppend (n m : ℕ) :
    powObj PtCGWH.circle.{0} (Fin n) ⊗ powObj PtCGWH.circle.{0} (Fin m) ⟶
      powObj PtCGWH.circle.{0} (Fin (n + m)) :=
  powAppend PtCGWH.circle.{0} (Fin n) (Fin m) ≫ powReindex PtCGWH.circle.{0} finSumFinEquiv

/-- The Tau Ceti sphere level `Sₙ`. -/
noncomputable abbrev S (n : ℕ) : PointedSSet.{0} := PointedSSet.circle.smashPow (Fin n)

/-- The native sphere level `Cⁿ`. -/
noncomputable abbrev T (n : ℕ) : PtCGWH.{0} := powObj PtCGWH.circle.{0} (Fin n)

/-! ### Realized forms -/

/-- The realized concatenation on a simplex `[x ∧ y]`, after `portSphereLevelHomeo`. -/
theorem portAppend_simplex (n m : ℕ) {j : ℕ} (x : (S n).right.obj (op ⦋j⦌))
    (y : (S m).right.obj (op ⦋j⦌)) (t : stdSimplex ℝ (Fin (j + 1))) :
    portSphereLevelHomeo (n + m)
        (simplex ((portAppend n m).right.app (op ⦋j⦌) (PointedSSet.smashMk x y)) t) =
      nativeAppend n m
        (sm (portSphereLevelHomeo n (simplex x t)) (portSphereLevelHomeo m (simplex y t))) := by
  have h := port_sphere_concatenation n m
    (simplex (K := (S n ⊗ S m).right) (PointedSSet.smashMk x y) t)
  rw [simplex_naturality] at h
  rw [h]
  erw [portSmashHomeo_simplex]
  rw [topSmashHomeo_kpair]
  erw [portSphereLevelHomeo'_simplex n x t, portSphereLevelHomeo'_simplex m y t]

end StableAdams.SectionedFibrationClassification.SphereConcatenationCoherence
