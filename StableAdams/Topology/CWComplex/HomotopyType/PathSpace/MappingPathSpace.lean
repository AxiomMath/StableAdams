module

public import StableAdams.Topology.CWComplex.Classical.MapToKification
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MetricRealizationTriad
import StableAdams.Topology.Homotopy.Cube.UnitInterval
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping-path total space and the kification comparison

* `shrink`, `mappingPathHomotopyEquiv`: the ordinary mapping-path total space `M_f`
  (`PathModels.mappingPath`) deformation retracts onto `X` by the constant-path inclusion and the
  shrinking homotopy `(t, (x, γ)) ↦ (x, s ↦ γ (t s))`, which fixes constant paths
  (`shrink_const`).
* `hasCWType_mappingPath`, `hasPointedCWType_mappingPath`: CW type of `M_f` by homotopy transport,
  pointed by the point NDR theorem and the well-pointed bridge.
* `kifyId_comp_kifyMap`: the continuous identity `ε : kT → T` commutes literally with every
  continuous map, in particular with the
  strict-square maps `Serre.mappingPathMap`, `Serre.pathFiberMap`.
-/

open Set Topology unitInterval
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.MappingPathCW

/-! ### The total space deformation -/

section Total

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The shrinking homotopy `(t, (x, γ)) ↦ (x, s ↦ γ (t s))` from `const ∘ pr` to the identity of
`M_f`. -/
def shrink (f : C(X, Y)) :
    ContinuousMap.Homotopy ((mappingPathConst f).comp (mappingPathPr f))
      (ContinuousMap.id (mappingPath f)) where
  toFun p := ⟨(p.2.1.1, ⟨fun s => p.2.1.2 (p.1 * s), by fun_prop⟩), by
    change p.2.1.2 (p.1 * 0) = f p.2.1.1
    rw [mul_zero]
    exact p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_snd).fst.prodMk ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.snd).snd.prodMk
        (continuous_fst.fst.mul continuous_snd))
  map_zero_left q := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
    change q.1.2 (0 * s) = f q.1.1
    rw [zero_mul]
    exact q.2
  map_one_left q := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
    change q.1.2 (1 * s) = q.1.2 s
    rw [one_mul]

/-- The shrinking homotopy fixes the constant paths. -/
theorem shrink_const (f : C(X, Y)) (t : I) (x : X) :
    shrink f (t, mappingPathConst f x) = mappingPathConst f x := rfl

/-- The ordinary mapping-path total space is homotopy equivalent to `X`, by the constant-path
inclusion with inverse the projection. -/
def mappingPathHomotopyEquiv (f : C(X, Y)) : ContinuousMap.HomotopyEquiv X (mappingPath f) where
  toFun := mappingPathConst f
  invFun := mappingPathPr f
  left_inv := by
    rw [mappingPathPr_comp_const]
  right_inv := ⟨shrink f⟩

/-- `M_f` has Hausdorff CW type whenever `X` does. -/
theorem hasCWType_mappingPath (f : C(X, Y)) (hX : HasCWType X) : HasCWType (mappingPath f) :=
  MetricTriadPathCW.hasCWType_of_homotopyEquiv (mappingPathHomotopyEquiv f).symm hX

/-- `M_f` has pointed Hausdorff CW type at `(x₀, const_{y₀})`. -/
theorem hasPointedCWType_mappingPath {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hY : IsClosedHEP.{u} ({y₀} : Set Y))
    (hXc : HasCWType X) : HasPointedCWType (mappingPath f) (mappingPathBase f hf) :=
  PointedCWHomotopyType.hasPointedCWType_of_hasCWType (isClosedHEP_mappingPath_base hf hX hY)
    (hasCWType_mappingPath f hXc)

end Total

/-! ### The kification comparison -/

section Kify

/-- **Naturality of the identity comparison.** `ε ∘ k(φ) = φ ∘ ε` for every continuous map
`φ`, literally (no choice is involved). -/
theorem kifyId_comp_kifyMap {A : Type u} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (φ : C(A, B)) : (kifyId.{u} (Y := B)).comp (kifyMap.{u} φ) = φ.comp (kifyId.{u} (Y := A)) :=
  rfl

end Kify

end StableAdams.ArithmeticFractureSquare.MappingPathCW
