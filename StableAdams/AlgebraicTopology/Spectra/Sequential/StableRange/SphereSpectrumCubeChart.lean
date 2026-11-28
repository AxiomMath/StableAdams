module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.SegalSphere
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.RealizedLevels
public import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cube charts of the levels of the sequential sphere spectrum

Kitchloo, proof of Theorem 5.12 (stabilization).

For the sequential spectrum `symSphere = forgetSeq.obj (𝟙_ SymmetricSpectrum)` and every `n`:

* `sphereCubeHomeomorph n : CubeSphere (n+1) ≃ₜ |symSphere.E (n+1)|`, a homeomorphism sending the
  cube base point to the realized base point (`sphereCubeHomeomorph_base`).  It is the cube–sphere
  chart `cubeSphereEuclidean`, the reflection of the Euclidean sphere moving the pole to the image
  of the realized base point, and the level homeomorphism `sphereLevelHomeo'`.
-/

open Simplicial Topology CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest TauCeti
open StableAdams.SegalSphereSpectrum.SphereCells StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- The cube sphere as the Euclidean unit sphere. -/
def cubeSphereSph (n : ℕ) : CubeSphere (n+1) ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph (n+1) :=
  (cubeSphereEuclidean n).trans Homeomorph.ulift

/-- The realized level `n+1` of the sequential sphere spectrum as the Euclidean unit sphere. -/
def symSphereLevelSph (n : ℕ) :
    |PtSSet.toSSet.obj (symSphere.E (n+1))| ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph (n+1) :=
  sphereLevelHomeo' n

/-- **Pointed cube chart of level `n+1` of the sphere spectrum, as a homeomorphism.** -/
def sphereCubeHomeomorph (n : ℕ) : CubeSphere (n+1) ≃ₜ |PtSSet.toSSet.obj (symSphere.E (n+1))| :=
  (cubeSphereSph n).trans
    ((rotateToBasepointHomeomorph (cubeSphereSph n (sphereBase (n+1)))
      (symSphereLevelSph n (symSphere.rb (n+1)))).trans (symSphereLevelSph n).symm)

theorem sphereCubeHomeomorph_base (n : ℕ) :
    sphereCubeHomeomorph n (sphereBase (n+1)) = symSphere.rb (n+1) := by
  change (symSphereLevelSph n).symm (rotateToBasepointHomeomorph _ _
    (cubeSphereSph n (sphereBase (n+1)))) = _
  rw [rotateToBasepointHomeomorph_fst]
  exact (symSphereLevelSph n).symm_apply_apply _

end StableAdams.GammaSpaceHomotopyTheory.Spectrum
