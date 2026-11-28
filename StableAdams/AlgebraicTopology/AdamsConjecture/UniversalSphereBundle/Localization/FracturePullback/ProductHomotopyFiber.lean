module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.FracturePullback.SingletonProjection
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapLocalization
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyFiberPairing
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ArithmeticFracture
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductHomotopyFiber
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapPairing
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

/-!
# The literal `𝒫_p` product fibre map of the actual bundle projection

For the actual bundle `E(I, S) → B_I`, an enumeration `s : Fin k ≃ S` (the empty family included) and the actual
singleton projection squares `E(I, S) → E(i_{s_r}, 1)` over `dBase (s r)` (`proj_hp`):

* **`weq_hofibPair_PU_proj`**: the pairing `hofib(𝒫_p E(I,S) → 𝒫_p B_I) → ∏_r hofib(𝒫_p E(i_{s_r},1) → 𝒫_p B_{i_{s_r}})`
  of the fibre maps of the literal `PUMap (Sing -)` squares, over the unit point, is a cubical weak equivalence.
  Proof: the localized statement `weq_lsHofibPair` at `L = SP p`, transported along the shared-source comparison
  zigzag (`weq_hofibPair_PU_sing_iff_loc`), with simple connectivity and finitely generated `π_{k+2}` of the actual
  bundles (`sc_Ept`, `sc_Bpt`, `fgπ_Ept`, `fgπ_Bpt`). Nothing is assumed.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

attribute [local instance] ptCatTop

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) {k : ℕ} (s : Fin k ≃ {t // t ∈ S})

/-- **The literal `𝒫_p` product fibre map of the actual projection `E(I, S) → ∏_r E(i_{s_r}, 1)` is weak.** -/
theorem weq_hofibPair_PU_proj :
    IsCubicalWeakEquivalence (hofibPair (f := (PUMap p (sg (qE (I := I) S))).hom)
        (f' := fun r => (PUMap p (sg (qE1 (I := I) (s r).1))).hom)
        (fun r => (PUMap p (sg (dE (I := I) S (s r).1))).hom) (fun r => (PUMap p (sg (dB (I := I) (s r).1))).hom)
        (fun r => PUMap_square p _ _ _ _ (sg_square _ _ _ _ (proj_e (I := I) S (s r).1)))
        (fun r => (rfl : (PUMap p (sg (dB (I := I) (s r).1))).hom
          ((thetaPU p (singX (PtCat.of (Bpt n I)))).hom
            (StableAdams.ArithmeticFractureSquare.BKCompleteness.realPt (singX (PtCat.of (Bpt n I))) (sx₀ (PtCat.of (Bpt n I))))) = _))) :=
  (weq_hofibPair_PU_sing_iff_loc p (qE (I := I) S) (fun r => qE1 (I := I) (s r).1) (fun r => dE (I := I) S (s r).1)
    (fun r => dB (I := I) (s r).1) (fun r => proj_e (I := I) S (s r).1) (fgπ_Ept n I S) (fgπ_Bpt n I)
    (fun r => fgπ_Ept 1 (singI (I := I) (s r).1) Finset.univ) (fun r => fgπ_Bpt 1 (singI (I := I) (s r).1))).2
    (weq_lsHofibPair S s (SP p))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
