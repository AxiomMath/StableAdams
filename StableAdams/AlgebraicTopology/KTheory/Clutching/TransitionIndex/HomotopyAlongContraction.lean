module

public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopies of families based over a contractible parameter

If a continuous family on `X × Y` takes a fixed value along one slice
and `Y` contracts to that slice, its restriction along any map into `Y`
is homotopic to the fixed value. Pointwise properties of the family hold
throughout this explicit homotopy.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

variable {X Y Z M : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace M]

/-- Replace the second parameter by a continuous map. -/
def productParameter (φ : C(Z, Y)) : C(X × Z, X × Y) :=
  ⟨fun p => (p.1, φ p.2),
    continuous_fst.prodMk (φ.continuous.comp continuous_snd)⟩

/-- Contract the second parameter while retaining the first one. -/
def contractingProductParameter (y₀ : Y) (φ : C(Z, Y))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Y)
      (ContinuousMap.const Y y₀)) :
    C(unitInterval × (X × Z), X × Y) :=
  ⟨fun p => (p.2.1, H (p.1, φ p.2.2)),
    (continuous_fst.comp continuous_snd).prodMk
      (H.continuous_toFun.comp
        (continuous_fst.prodMk
          (φ.continuous.comp (continuous_snd.comp continuous_snd))))⟩

/-- A family equal to `m₀` along one slice is homotopic to that value
after restricting its second parameter. -/
def familyHomotopyAlongContraction
    (F : C(X × Y, M)) (y₀ : Y) (m₀ : M)
    (hbase : ∀ x : X, F (x, y₀) = m₀)
    (φ : C(Z, Y))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Y)
      (ContinuousMap.const Y y₀)) :
    ContinuousMap.Homotopy (F.comp (productParameter φ))
      (ContinuousMap.const (X × Z) m₀) where
  toContinuousMap := F.comp (contractingProductParameter y₀ φ H)
  map_zero_left p := by
    change F (p.1, H (0, φ p.2)) = F (p.1, φ p.2)
    simp
  map_one_left p := by
    change F (p.1, H (1, φ p.2)) = m₀
    simpa using hbase p.1

/-- Any pointwise property of the original family holds at each point
of its contracted homotopy. -/
theorem familyHomotopyAlongContraction_property
    (F : C(X × Y, M)) (y₀ : Y) (m₀ : M)
    (hbase : ∀ x : X, F (x, y₀) = m₀)
    (φ : C(Z, Y))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Y)
      (ContinuousMap.const Y y₀))
    (P : M → Prop) (hP : ∀ p : X × Y, P (F p))
    (t : unitInterval) (p : X × Z) :
    P (familyHomotopyAlongContraction F y₀ m₀ hbase φ H (t, p)) :=
  hP _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
