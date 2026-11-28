module

public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianPairing
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.FracturePullback.SingletonProjection
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapLocalization
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ArithmeticFracture
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.FracturePullback.ProductHomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

/-!
# The literal `𝒫_p` product projection square of the actual bundle is homotopy cartesian

For the actual bundle `E(I, S) → B_I` and an enumeration `s : Fin k ≃ S` (the empty family included), the strict
square of spaces

`𝒫_p E(I,S) --(𝒫_p d_{s_r})_r--> ∏_r 𝒫_p E(i_{s_r}, 1)` over `𝒫_p B_I --(𝒫_p dBase_{s_r})_r--> ∏_r 𝒫_p B_{i_{s_r}}`

(literal `PUMap (Sing -)` maps, vertical maps the projections and their product) is homotopy cartesian in the ordinary
sense (`RestrictedEndRoofComparison.IsOrdHomotopyCartesian`, every base point): **`isOrdHomotopyCartesian_PU_proj`**. Inputs: `weq_hofibPair_PU_proj` at the unit point, simple connectivity of `𝒫_p B_I` (`simplyConnected_PU`), and
`isOrdHomotopyCartesian_of_pair` (connected-base transport). Nothing is assumed.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

attribute [local instance] ptCatTop

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) {k : ℕ} (s : Fin k ≃ {t // t ∈ S})

theorem pc_PU_Bpt : PathConnectedSpace (PUp p (singX (PtCat.of (Bpt n I)))) := by
  have h : SimplyConnectedSpace (PUp p (singX (Bpt n I))) :=
    simplyConnected_PU p (singX (Bpt n I)) (sx₀ (Bpt n I)) (sing_h0 (Bpt n I)) (sing_h1 (Bpt n I))
      (sing_fg (Bpt n I) (fgπ_Bpt n I))
  have h2 : SimplyConnectedSpace (PUp p (singX (PtCat.of (Bpt n I)))) := h
  exact SimplyConnectedSpace.instPathConnectedSpace

/-- **The literal `𝒫_p` product projection square of the actual bundle is homotopy cartesian.** -/
theorem isOrdHomotopyCartesian_PU_proj :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian (PUMap p (sg (qE (I := I) S))).hom
      (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (sg (qE1 (I := I) (s r).1))).hom)
      (ContinuousMap.pi fun r => (PUMap p (sg (dE (I := I) S (s r).1))).hom)
      (ContinuousMap.pi fun r => (PUMap p (sg (dB (I := I) (s r).1))).hom)
      (pair_square _ _ fun r => PUMap_square p _ _ _ _ (sg_square _ _ _ _ (proj_e (I := I) S (s r).1))) := by
  have := pc_PU_Bpt p (I := I)
  exact isOrdHomotopyCartesian_of_pair _ _ _ _ (weq_hofibPair_PU_proj p S s)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
