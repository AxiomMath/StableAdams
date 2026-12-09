module

public import StableAdams.Topology.Homotopy.MappingPathSpace.BasedPathFibration
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The loop-space shift from the based path fibration

The loop-space shift gives
`π_i Ω K ≅ π_{i+1} K` for positive `i`, while path components correspond to `π_1 K`.

The shift is the connecting map `StableAdams.ArithmeticFractureSquare.Serre.fibBoundary` of the exact homotopy sequence of
the Serre fibration `endpoint x₀ : P_* X → X`, which is bijective because the total space is
contractible. Also: the Whitehead step for an arbitrary Hausdorff CW source.
-/

open Set Topology TauCeti StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.NDR
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.EMPathFibration

set_option linter.unusedSectionVars false

/-- The homotopy groups of the one-point space vanish. -/
instance subsingleton_homotopyGroup_unit (n : ℕ) : Subsingleton (HomotopyGroup (Fin n) Unit ()) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ =>
    congrArg _ (GenLoop.ext γ δ fun _ => Subsingleton.elim _ _)⟩

/-- **The homotopy groups of a contractible space vanish**, at every point. -/
theorem subsingleton_homotopyGroup_of_contractible {E : Type u} [TopologicalSpace E]
    [ContractibleSpace E] (e : E) (n : ℕ) : Subsingleton (HomotopyGroup (Fin n) E e) :=
  ((isCubicalWeakEquivalence_toUnit_of_contractible E).2.2 n e).1.subsingleton

section Shift

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

instance contractibleSpace_pathsFrom' : ContractibleSpace (pathsFrom x₀) :=
  contractibleSpace_pathsFrom x₀

theorem subsingleton_homotopyGroup_pathsFrom (γ : pathsFrom x₀) (n : ℕ) :
    Subsingleton (HomotopyGroup (Fin n) (pathsFrom x₀) γ) :=
  subsingleton_homotopyGroup_of_contractible γ n

/-- **Vanishing in `ΩX` from vanishing in `X`**: if `π_{i+1}(X, x₀) = 0` then `π_i(ΩX) = 0` at the
constant loop (for `i = 0`: `ΩX` has one path component through the constant loop). -/
theorem subsingleton_homotopyGroup_loops_of (i : ℕ)
    (h : Subsingleton (HomotopyGroup (Fin (i + 1)) X x₀)) :
    Subsingleton (HomotopyGroup (Fin i) (Loops x₀) (loopBase x₀)) := by
  have := subsingleton_homotopyGroup_pathsFrom x₀ (loopBase x₀).1 i
  exact subsingleton_fiber_of_injective_of_surjective (isSerreFibration_endpoint x₀)
    (loopBase x₀) i (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩)

/-- **The loop-space shift** `π_{j+2}(X, x₀) →* π_{j+1}(ΩX, const)`: the connecting homomorphism
of the based path fibration. -/
def loopBoundary (j : ℕ) :
    HomotopyGroup (Fin (j + 2)) X x₀ →* HomotopyGroup (Fin (j + 1)) (Loops x₀) (loopBase x₀) :=
  fibBoundaryHom (isSerreFibration_endpoint x₀) (loopBase x₀) j

theorem loopBoundary_apply (j : ℕ) (g : HomotopyGroup (Fin (j + 2)) X x₀) :
    loopBoundary x₀ j g = fibBoundary (isSerreFibration_endpoint x₀) (loopBase x₀) (j + 1) g :=
  rfl

/-- **The loop-space shift is bijective** (the total space `P_* X` is contractible). -/
theorem bijective_loopBoundary (j : ℕ) : Function.Bijective (loopBoundary x₀ j) := by
  have hp := isSerreFibration_endpoint x₀
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, fun c => ?_⟩
  · have h1 : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j + 2)) (endpoint x₀)
        (fiber_spec (loopBase x₀))) := by
      rw [range_map_eq_fibBoundary_preimage hp]
      change loopBoundary x₀ j g = _
      rw [hg, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
    obtain ⟨α, rfl⟩ := h1
    have := subsingleton_homotopyGroup_pathsFrom x₀ (loopBase x₀).1 (j + 2)
    rw [Subsingleton.elim α ⟦GenLoop.const⟧, ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
    exact congrArg (fun γ => (⟦γ⟧ : HomotopyGroup (Fin (j + 2)) X x₀))
      (StableAdams.CubicalRelativeHomotopy.GenLoop.map_const (N := Fin (j + 2)) (x := (loopBase x₀).1) (endpoint x₀)
        (fiber_spec (loopBase x₀)))
  · have h : c ∈ Set.range (fibBoundary hp (loopBase x₀) (j + 1)) := by
      rw [range_fibBoundary_eq]
      have := subsingleton_homotopyGroup_pathsFrom x₀
        (fiberIncl (endpoint x₀) x₀ (loopBase x₀)) (j + 1)
      exact Subsingleton.elim _ _
    exact h

/-- **`π_{j+1}(ΩX) ≃* π_{j+2}(X)`**, the inverse of the loop-space shift. -/
def loopShift (j : ℕ) :
    HomotopyGroup (Fin (j + 1)) (Loops x₀) (loopBase x₀) ≃* HomotopyGroup (Fin (j + 2)) X x₀ :=
  (MulEquiv.ofBijective (loopBoundary x₀ j) (bijective_loopBoundary x₀ j)).symm

end Shift

/-! ### Whitehead for a Hausdorff CW source -/

section Whitehead

variable {W : Type u} [TopologicalSpace W] [T2Space W] [Topology.CWComplex (univ : Set W)]
  {Y : Type u} [TopologicalSpace Y] {w₀ : W} {y₀ : Y}

/-- **Pointed homotopy equivalence from a weak equivalence**: a based weak homotopy equivalence
`F : W → Y` from a Hausdorff CW complex to a space of pointed CW type is the forward map of a based
homotopy equivalence. (Generalizes `HigherEM.exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence`
from `K(A, n)` to any Hausdorff CW source; same proof.) -/
theorem exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence_cw (F : C(W, Y))
    (hF : F w₀ = y₀) (hw : F.IsWeakHomotopyEquivalence) (hY : HasPointedCWType Y y₀) :
    ∃ e : BasedHomotopyEquiv W Y w₀ y₀, e.toFun = F := by
  obtain ⟨B, tB, hB2, cB, b₀, ⟨E⟩⟩ := hY
  let EH : ContinuousMap.HomotopyEquiv Y B :=
    { toFun := E.toFun, invFun := E.invFun, left_inv := ⟨E.left.toHomotopy⟩,
      right_inv := ⟨E.right.toHomotopy⟩ }
  have hφ : (E.toFun.comp F).IsWeakHomotopyEquivalence :=
    (ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence EH).comp hw
  have hφb : E.toFun.comp F w₀ = b₀ := by
    change E.toFun (F w₀) = b₀
    rw [hF, E.map_base]
  obtain ⟨Φ, hΦ⟩ := exists_basedHomotopyEquiv_of_homotopyEquiv
    (CWCat.isClosedHEP_singleton_univ w₀) (CWCat.isClosedHEP_singleton_univ b₀) (E.toFun.comp F)
    hφb hφ.homotopyEquiv hφ.homotopyEquiv_toFun
  let Ψ := Φ.trans E.symm
  have H : F.HomotopyRel Ψ.toFun {w₀} :=
    ((homotopyRelPrecomp E.left F (T := {w₀}) (by
      rintro d rfl
      exact hF)).symm).cast (ContinuousMap.id_comp F) (by
        change (E.invFun.comp E.toFun).comp F = E.invFun.comp Φ.toFun
        rw [hΦ]
        rfl)
  exact ⟨HigherEM.basedOfHomotopyRel Ψ F hF H, rfl⟩

end Whitehead

end StableAdams.ArithmeticFractureSquare.EMPathFibration
