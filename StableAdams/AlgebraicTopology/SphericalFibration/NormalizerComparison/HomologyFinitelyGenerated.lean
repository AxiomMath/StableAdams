module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.FinitelyGeneratedHomology
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CoefficientHomologyInvariance
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLIntegralHomology
import StableAdams.Topology.Sphere.HomologySimplyConnected
import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradeZero
import StableAdams.AlgebraicTopology.SingularHomology.ULift
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral finite generation of the singleton sphere-action factors

For the factor action `fGL i b` (`GL_i` acting on the right, by the existing inverse action, on the factor set
`sphSet i b ⊆ 𝕊^i`):

* `fgm_sphSet`: every integral homology group of `Sing (sphSet i b)` is finitely generated.
  - `b = false`: the factor set is the singleton `{∞}`.
  - `b = true`: the factor set is all of `𝕊^i`. For `i = 0` this is the prescribed point `PUnit`; for `i > 0` it is
    the stereographic `csHomeo : CS (Fin i) ≃ₜ S^{2i}` with the integral `fgm_sphere`.
* **`fgm_fGL`**: every integral homology group of the actual action nerve `(fGL i b).actionCat.singNerve` is
  finitely generated. Inputs: `fgm_actionBar` with the integral `fgm_BGL i` and `fgm_sphSet`, and the path
  connectedness of `MatrixUnits i`.
* `finite_singH_ulift_iff`: for `K : SSet.{0}`, `Module.Finite ℤ (singH (ULift ℤ) |ULift K| k) ↔ FGM H_k(K; ℤ)`.
  The proof uses `Module.Finite.iff_addGroup_fg`, `fg_singH_iff_mathlibH`, the weak unit
  `ULift K → Sing |ULift K|` (homology invariance) and `fgm_ulift_iff`.
* **`finite_singH_fGL`**: the exact target. For all `i b k`, normalized `singH (ULift.{1} ℤ)` of the realization of
  the universe-one ULift of `(fGL i b).actionCat.singNerve` is a finite `ℤ`-module.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial Metric Module StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- The positive-rank sphere has finitely generated integral homology. -/
theorem fgm_sphT_succ (k q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of (SphT (k + 1)))).homology intCoeff q) := by
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin (k + 1)) + 1))) = 2 * (k + 1) + 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin]
  exact fgm_of_homeo (csHomeo (Fin (k + 1)))
    (fgm_sphere hF (by omega)) q

/-- **Finitely generated integral homology of a factor set.** -/
theorem fgm_sphSet (i : ℕ) (b : Bool) (q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of (sphSet i b))).homology intCoeff q) := by
  cases b with
  | false =>
    have : Unique (sphSet i false) := Set.uniqueSingleton (sphBase i)
    exact fgm_of_unique _ q
  | true =>
    have e : sphSet i true = Set.univ := rfl
    let h : sphSet i true ≃ₜ SphT i := (Homeomorph.setCongr e).trans (Homeomorph.Set.univ (SphT i))
    refine fgm_of_homeo h (fun q' => ?_) q
    rcases i with _ | k
    · exact fgm_of_unique _ q'
    · exact fgm_sphT_succ k q'

/-- **Finitely generated integral homology of the actual factor action nerve.** -/
theorem fgm_fGL (i : ℕ) (b : Bool) (n : ℕ) :
    FGM ((fGL i b).actionCat.singNerve.homology intCoeff n) :=
  fgm_actionBar (fGL i b) (continuous_fGL i b) (fgm_BGL i) (fgm_sphSet i b) n

/-- The integral coefficient/universe/realization bridge for an arbitrary `K : SSet.{0}`. -/
theorem finite_singH_ulift_iff (K : SSet.{0}) (k : ℕ) :
    Module.Finite ℤ (singH (ULift.{1} ℤ) (TopCat.of (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj K))) k) ↔
      FGM (K.homology intCoeff k) := by
  refine (Module.Finite.iff_addGroup_fg).trans ?_
  refine (fg_singH_iff_mathlibH (ULift.{1} ℤ) _ k).trans ?_
  rw [← fgm_ulift_iff]
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms
    (ULift.{1} ℤ) _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit (SSet.uliftFunctor.{1, 0}.obj K))
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app (SSet.uliftFunctor.{1, 0}.obj K)) intCoeff1 k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  exact (fgm_iff_of_linearEquiv (asIso (SSet.homologyMap (sSetTopAdj.unit.app
    (SSet.uliftFunctor.{1, 0}.obj K)) intCoeff1 k)).toLinearEquiv).symm

/-- **The singleton integral finite-generation endpoint.** -/
theorem finite_singH_fGL : ∀ (i : ℕ) (b : Bool) (k : ℕ),
    Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
        (TopCat.of (SSet.toTop.obj
          (SSet.uliftFunctor.{1, 0}.obj
            (StableAdams.ConnectiveComplexKTheory.fGL i b).actionCat.singNerve))) k) :=
  fun i b k => (finite_singH_ulift_iff _ k).2 (fgm_fGL i b k)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
