module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.UnitMap.SphereGammaSpace
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PiZero
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hurewicz map of the sphere is surjective on `π₀`

* `sphereVertex`: the nonbase vertex `1` of level `0` of the sphere spectrum (`𝕊⁰ = {0, 1}`).
* `hurew_sphereVertex`: the Hurewicz map sends it to the vertex `1 ∈ ℤ = Hℤ₀` (`vtxM 1`).
* **`stableHomotopyGroupMap_sphereToHZ_class`**: on `π₀` the class of `sphereVertex` goes to the conventional generator
  `vertexClass ℤ 1` (`stableHomotopyGroupMap_nablaMap_vertex`).
* **`surjective_stableHomotopyGroupMap_sphereToHZ`**: `π₀(sphereToHZ)` is surjective. Every class `vertexClass ℤ m` is the image of
  `m •` the sphere class (`vertexAddEquiv ℤ`).

Injectivity is not proved here.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom PtSSet

namespace StableAdams.ConnectiveComplexKTheory.HZ.Classify

open StableAdams.ConnectiveComplexKTheory.HZ

/-- The nonbase vertex of `𝕊⁰`. -/
def sphereVertex : (toSSet.obj (sphereGamma.nablaLevel 0)) _⦋0⦌ := (⟨(1 : Fin 2)⟩ : ULift.{0} (Fin 2))

theorem hurew_sphereVertex :
    (GammaSpace.nablaLevelMap hurewGamma 0).app _ sphereVertex = (vtxM (1 : ℤ) : (toSSet.obj ((gammaSpace ℤ).nablaLevel 0)) _⦋0⦌) := by
  apply Subtype.ext
  funext s
  change (hurewVec (X := FinPt.of 1) (1 : Fin 2)).1 s = (vtxM (1 : ℤ)).1 s
  fin_cases s <;> simp [hurewVec, vtxM]

/-- The stable class of the sphere vertex. -/
def sphereClass : sphereSpec.stableHomotopyGroup 0 :=
  zeroClass sphereSpec (pt0 (RealizationPiZero.vertex sphereVertex))

theorem stableHomotopyGroupMap_sphereToHZ_class : (Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom sphereClass = vertexClass ℤ 1 := by
  refine (stableHomotopyGroupMap_nablaMap_vertex hurewGamma sphereVertex).trans ?_
  rw [hurew_sphereVertex]
  rfl

/-- **`π₀(S) → π₀(Hℤ)` is surjective.** -/
theorem surjective_stableHomotopyGroupMap_sphereToHZ : Function.Surjective (Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom := by
  intro y
  obtain ⟨m, rfl⟩ := (vertexAddEquiv ℤ).surjective y
  refine ⟨m • sphereClass, ?_⟩
  rw [map_zsmul, stableHomotopyGroupMap_sphereToHZ_class, ← vertexAddEquiv_apply, ← map_zsmul, smul_eq_mul, mul_one]

end StableAdams.ConnectiveComplexKTheory.HZ.Classify
