module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clause (2) of the componentwise `p`-localization as a topological square

**`clause2HC_componentwisePLocalization_iff`**: for any Γ-space with rigid sections `A`, grade `I`, rigid subset `S` and singleton
projections `ds` (any finite family, the empty family included), clause (2) of `componentwisePLocalization p A`
(`SecU.Clause2HC`, a homotopy-cartesian square of simplicial sets) holds iff the topological square of the literal
`𝒫_p`-maps

`𝒫_p |E_I^S| --(𝒫_p |d_t|)_t--> ∏_t 𝒫_p |E^{d_t S}|` over `𝒫_p |E_I^0| --(𝒫_p |d_t|)_t--> ∏_t 𝒫_p |E^{d_t 0}|`

(vertical maps the literal retractions `rretr`, `tgtRetr`, all through `SR = Sing |·|`) is homotopy cartesian in the
ordinary sense. The sections and maps of `componentwisePLocalization` are literally `𝒫_p SR` of those of `A` (`componentwisePLocalization_sec`,
`componentwisePLocalization_sec_map`); the bridge is `isHomotopyCartesian_pU_iff`.
-/

open CategoryTheory Limits MonoidalCategory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u}) {n k : ℕ} (I : Vec n) (S : RS n)
  (ds : Fin k → (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))

theorem lift_tgtRetr_SR (t : Fin k) :
    SR.map (A.X.lift (ds t) I S) ≫ SR.map (tgtRetr A.X (ds t) I S) =
      SR.map (rretr A.X I S) ≫ SR.map (A.X.lift (ds t) I (zeroRS n)) := by
  rw [← SR.map_comp, ← SR.map_comp]
  congr 1
  exact (A.X.lift_lower (ds t) I (zeroRS_le n S)).symm

/-- **Clause (2) of `componentwisePLocalization p A` is the ordinary homotopy-cartesianness of the literal `𝒫_p` square.** -/
theorem clause2HC_componentwisePLocalization_iff :
    Clause2HC (componentwisePLocalization p A).X I S ds ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian (PUMap p (SR.map (rretr A.X I S))).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun t => (PUMap p (SR.map (tgtRetr A.X (ds t) I S))).hom)
        (ContinuousMap.pi fun t => (PUMap p (SR.map (A.X.lift (ds t) I S))).hom)
        (ContinuousMap.pi fun t => (PUMap p (SR.map (A.X.lift (ds t) I (zeroRS n)))).hom)
        (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.pair_square _ _
          (PUMap_hsq p _ _ _ _ (lift_tgtRetr_SR A I S ds))) :=
  isHomotopyCartesian_pU_iff p (SR.map (rretr A.X I S)) (fun t => SR.map (tgtRetr A.X (ds t) I S))
    (fun t => SR.map (A.X.lift (ds t) I S)) (fun t => SR.map (A.X.lift (ds t) I (zeroRS n)))
    (lift_tgtRetr_SR A I S ds)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
