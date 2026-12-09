module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.FracturePullback.HomotopyCartesian
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

/-!
# The literal `𝒫_p` square of the actual rigid bundle in `SR` form

**`isOrdHC_PU_rigid`**: for the actual rigid bundle (`rigidGL n I S`, universe-one lift) and an enumeration
`s : Fin k ≃ S` (the empty family included), the literal `𝒫_p` square of `SR = Sing |·|` of the rigid retractions
`rigidRetrGL S ∅`, `rigidRetrGL univ ∅`, the singleton projections `rigidProjGL S (s r)` and the base maps
`dBase (s r)` is homotopy cartesian. This is `isOrdHomotopyCartesian_PU_proj`, read in `SR` form.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) {k : ℕ} (s : Fin k ≃ {t // t ∈ S})

theorem rigid_e (t : Fin n) :
    SR.map (SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := I) S t)) ≫
        SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := I) t) Finset.univ ∅)) =
      SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := I) S ∅)) ≫
        SR.map (SSet.uliftFunctor.{1, 0}.map (dBase (I := I) t)) := by
  rw [← SR.map_comp, ← SR.map_comp, ← Functor.map_comp, ← Functor.map_comp, proj_d]

/-- **The literal `𝒫_p` square of the actual rigid bundle, in `SR` form, is homotopy cartesian.** -/
theorem isOrdHC_PU_rigid :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
      (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := I) S ∅)))).hom
      (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r =>
        (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := I) (s r).1) Finset.univ ∅)))).hom)
      (ContinuousMap.pi fun r => (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := I) S (s r).1)))).hom)
      (ContinuousMap.pi fun r => (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (dBase (I := I) (s r).1)))).hom)
      (pair_square _ _ (PUMap_hsq p _ _ _ _ fun r => rigid_e S (s r).1)) :=
  isOrdHomotopyCartesian_PU_proj p S s

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
