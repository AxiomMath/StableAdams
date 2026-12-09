module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.Homotopy.MappingPathSpace.ContractedSerrePullback
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.HomotopyFiber
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.Topology.Homotopy.Cube.UnitInterval
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The based path fibration `Ω X → P_* X → X`

For a pointed space `(X, x₀)`:

* `pathsFrom x₀ = P_* X = {γ : I → X | γ 0 = x₀}` (compact-open topology), pointed at the constant
  path, with the endpoint map `endpoint x₀ : γ ↦ γ 1`;
* `mappingPathHomeomorph`: `P_* X → X` is literally the mapping-path replacement
  `PathModels.mappingPath (const PUnit x₀) → X` of the inclusion of the point, so it is a Serre
  fibration (`isSerreFibration_endpoint`);
* `contraction`: the contraction `γ ↦ (t ↦ γ ((1 - s) t))`, a homotopy from the identity to the
  constant map at the constant path, relative to the constant path; hence `P_* X` is contractible;
* `Loops x₀`, the actual fiber of `endpoint x₀` over `x₀`, consists of the loops at `x₀`, and is
  the path fiber `pathFiber (const PUnit x₀) x₀` (`pathFiberHomeomorph`);
* `hasPointedCWType_loops`: if `x₀` is well-pointed and `X` has CW type, the fiber has pointed
  CW type (the mapping-path CW interface `MappingPathCW.hasPointedCWType_pathFiber`).

The contraction is continuous in the ordinary compact-open topology of
`C(I, X)` (the convention of the mapping-path models `PathModels.mappingPath`, on which
the CW interface is stated), by the exponential law for the locally compact interval; the
compact-test (`k`-ified) topology is not needed for this model.
-/

open Set Topology TauCeti StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.NDR
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.EMPathFibration

set_option linter.unusedSectionVars false

section Paths

variable {X : Type u} [TopologicalSpace X]

/-- **`P_* X`**: the paths starting at the base point, `{γ : I → X | γ 0 = x₀}`. -/
def pathsFrom (x₀ : X) : Set C(I, X) := {γ | γ 0 = x₀}

/-- The base point of `P_* X`: the constant path. -/
def pathsFromBase (x₀ : X) : pathsFrom x₀ := ⟨ContinuousMap.const I x₀, rfl⟩

/-- **The endpoint map** `P_* X → X`, `γ ↦ γ 1`. -/
def endpoint (x₀ : X) : C(pathsFrom x₀, X) :=
  ⟨fun γ => γ.1 1, (continuous_eval_const 1).comp continuous_subtype_val⟩

@[simp]
theorem endpoint_apply (x₀ : X) (γ : pathsFrom x₀) : endpoint x₀ γ = γ.1 1 := rfl

/-- **The endpoint map is the mapping-path replacement of the inclusion of the point**:
`M(* → X) = {(*, γ) | γ 0 = x₀} ≃ₜ P_* X`, forgetting the point. -/
def mappingPathHomeomorph (x₀ : X) :
    mappingPath (ContinuousMap.const PUnit.{u + 1} x₀) ≃ₜ pathsFrom x₀ where
  toFun q := ⟨q.1.2, q.2⟩
  invFun γ := ⟨(PUnit.unit, γ.1), γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

theorem mappingPathHomeomorph_apply (x₀ : X)
    (q : mappingPath (ContinuousMap.const PUnit.{u + 1} x₀)) :
    (mappingPathHomeomorph x₀ q).1 = q.1.2 := rfl

theorem endpoint_mappingPathHomeomorph (x₀ : X)
    (q : mappingPath (ContinuousMap.const PUnit.{u + 1} x₀)) :
    endpoint x₀ (mappingPathHomeomorph x₀ q) = endpointMap _ q := rfl

/-- **`P_* X → X` is a Serre fibration.** -/
theorem isSerreFibration_endpoint (x₀ : X) : IsSerreFibration (endpoint x₀) :=
  isSerreFibration_of_homeomorph (isSerreFibration_endpointMap _) (mappingPathHomeomorph x₀)
    (endpoint_mappingPathHomeomorph x₀)

/-- The contraction formula `(s, γ) ↦ (t ↦ γ ((1 - s) t))`. -/
def contractionMap (x₀ : X) : C((I × pathsFrom x₀) × I, X) :=
  ⟨fun z => z.1.2.1 (σ z.1.1 * z.2), by fun_prop⟩

theorem contractionMap_mem (x₀ : X) (q : I × pathsFrom x₀) :
    (contractionMap x₀).curry q ∈ pathsFrom x₀ := by
  change q.2.1 (σ q.1 * 0) = x₀
  rw [mul_zero]; exact q.2.2

/-- **The contraction of `P_* X`**: `γ ↦ (t ↦ γ ((1 - s) t))` for `s` from `0` to `1`, a homotopy
from the identity to the constant map at the constant path which fixes the constant path. -/
def contraction (x₀ : X) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (pathsFrom x₀))
      (ContinuousMap.const (pathsFrom x₀) (pathsFromBase x₀)) {pathsFromBase x₀} where
  toFun q := ⟨(contractionMap x₀).curry q, contractionMap_mem x₀ q⟩
  continuous_toFun := (contractionMap x₀).curry.continuous.subtype_mk (contractionMap_mem x₀)
  map_zero_left γ := Subtype.ext (ContinuousMap.ext fun t => by
    change γ.1 (σ 0 * t) = γ.1 t
    rw [unitInterval.symm_zero, one_mul])
  map_one_left γ := Subtype.ext (ContinuousMap.ext fun t => by
    change γ.1 (σ 1 * t) = x₀
    rw [unitInterval.symm_one, zero_mul]; exact γ.2)
  prop' s γ hγ := by
    rw [mem_singleton_iff] at hγ
    subst hγ
    rfl

theorem contraction_apply (x₀ : X) (s : I) (γ : pathsFrom x₀) (t : I) :
    (contraction x₀ (s, γ)).1 t = γ.1 (σ s * t) := rfl

/-- **`P_* X` is contractible.** -/
theorem contractibleSpace_pathsFrom (x₀ : X) : ContractibleSpace (pathsFrom x₀) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨(contraction x₀).toHomotopy⟩⟩

/-- **`ΩX`**: the actual fiber of the endpoint map over the base point. -/
abbrev Loops (x₀ : X) : Set (pathsFrom x₀) := fiber (endpoint x₀) x₀

/-- The base point of `ΩX`, the constant loop. -/
def loopBase (x₀ : X) : Loops x₀ := ⟨pathsFromBase x₀, rfl⟩

/-- The fiber is the path fiber `P(* → X; x₀)` of the inclusion of the point. -/
def pathFiberHomeomorph (x₀ : X) :
    pathFiber (ContinuousMap.const PUnit.{u + 1} x₀) x₀ ≃ₜ Loops x₀ where
  toFun q := ⟨⟨q.1.2, q.2.1⟩, q.2.2⟩
  invFun γ := ⟨(PUnit.unit, γ.1.1), γ.1.2, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem pathFiberHomeomorph_base (x₀ : X) :
    pathFiberHomeomorph x₀
      (pathFiberBase (ContinuousMap.const PUnit.{u + 1} x₀) (x₀ := PUnit.unit) rfl) =
      loopBase x₀ := rfl

/-- **The fiber has pointed CW type** when `x₀` is well-pointed and `X` has CW type (the
mapping-path/CW interface). -/
theorem hasPointedCWType_loops {x₀ : X} (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hXc : HasCWType X) : HasPointedCWType (Loops x₀) (loopBase x₀) :=
  hasPointedCWType_of_homeomorph
    (MappingPathCW.hasPointedCWType_pathFiber (f := ContinuousMap.const PUnit.{u + 1} x₀)
      (x₀ := PUnit.unit) rfl (CWCat.isClosedHEP_singleton_univ (W := PUnit.{u + 1}) _) hX
      (PostnikovTower.hasCWType_of_cwComplex_univ PUnit.{u + 1}) hXc)
    (pathFiberHomeomorph x₀) (pathFiberHomeomorph_base x₀)

end Paths

end StableAdams.ArithmeticFractureSquare.EMPathFibration
