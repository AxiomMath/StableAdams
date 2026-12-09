module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.SingletonProjection
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapLocalization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

/-!
# The realized square of the actual bundle projections

The strict square of the actual bundle projections `qE : E(I, S) → B_I` and
`qE1 : E(i_s, 1) → B_{i_s}` with the realized coordinate projection `dE` of `d_s` and the realized
base map `dB` of `dBase s` commutes (`proj_e`, from `proj_hp`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

attribute [local instance] ptCatTop

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n)

/-- The actual bundle projection `E(I, S) → B_I` as a morphism of `PtCat`. -/
abbrev qE : PtCat.of (Ept n I S) ⟶ PtCat.of (Bpt n I) := (rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)

/-- The target projection `E(i_s, 1) → B_{i_s}`. -/
abbrev qE1 : PtCat.of (Ept 1 (singI (I := I) s) Finset.univ) ⟶ PtCat.of (Bpt 1 (singI (I := I) s)) :=
  (rigidUntwist 1 (singI (I := I) s) Finset.univ).pPt (y₀ 1 (singI (I := I) s)) (bpt 1 (singI (I := I) s) Finset.univ)

/-- The actual coordinate projection `d_s`, realized. -/
abbrev dE : PtCat.of (Ept n I S) ⟶ PtCat.of (Ept 1 (singI (I := I) s) Finset.univ) :=
  realPt (rigidProjGL (I := I) S s) (projGL_bpt S s)

/-- The actual base map `dBase s`, realized. -/
abbrev dB : PtCat.of (Bpt n I) ⟶ PtCat.of (Bpt 1 (singI (I := I) s)) := realPt (dBase (I := I) s) (dBase_y₀ s)

theorem proj_e : qE (I := I) S ≫ dB (I := I) s = dE (I := I) S s ≫ qE1 (I := I) s := (proj_hp S s).symm

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
