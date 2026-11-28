module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Homotopy.Product

@[expose] public section

/-!
# Homotopy groups of products

For a family of pointed spaces
`(X i, x i)` the coordinate projections induce a bijection
`π_N(∏ i, X i, x) ≃ ∏ i, π_N(X i, x i)` (`piHomotopyGroupEquiv`): a based cube in the product is a
tuple of based cubes and a homotopy rel boundary in the product is a tuple of such homotopies.
The family need not be finite. The bijection is natural in families of based maps
(`piHomotopyGroupEquiv_map`).
-/

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Serre

universe uι uN uX uY u

section Pi

variable {ι : Type uι} {N : Type uN} (X : ι → Type uX) [∀ i, TopologicalSpace (X i)]
  (x : ∀ i, X i)

/-- The coordinate projection `∏ j, X j → X i`. -/
def piProj (i : ι) : C(∀ j, X j, X i) := ⟨fun f => f i, continuous_apply i⟩

@[simp] theorem piProj_apply (i : ι) (f : ∀ j, X j) : piProj X i f = f i := rfl

/-- Generalized loops in a product are tuples of generalized loops. -/
def piGenLoopEquiv : Ω^ N (∀ i, X i) x ≃ ∀ i, Ω^ N (X i) (x i) where
  toFun p i := StableAdams.CubicalRelativeHomotopy.GenLoop.map (piProj X i) rfl p
  invFun q := ⟨ContinuousMap.pi fun i => (q i : C(I^N, X i)), fun t ht =>
    funext fun i => GenLoop.boundary (q i) t ht⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem piGenLoopEquiv_apply (p : Ω^ N (∀ i, X i) x) (i : ι) :
    piGenLoopEquiv X x p i = StableAdams.CubicalRelativeHomotopy.GenLoop.map (piProj X i) rfl p := rfl

/-- Two generalized loops in a product are homotopic rel boundary iff all their coordinates are. -/
theorem genLoop_homotopic_pi_iff (p q : Ω^ N (∀ i, X i) x) :
    GenLoop.Homotopic p q ↔
      ∀ i, GenLoop.Homotopic (piGenLoopEquiv X x p i) (piGenLoopEquiv X x q i) := by
  refine ⟨fun h i => StableAdams.CubicalRelativeHomotopy.GenLoop.map_homotopic h (piProj X i) rfl, fun h => ?_⟩
  exact ⟨ContinuousMap.HomotopyRel.pi fun i => (h i).some⟩

/-- **Homotopy groups of a product.** The coordinate projections induce a bijection
`π_N(∏ i, X i) ≃ ∏ i, π_N(X i)`, for an arbitrary family and an arbitrary index type `N`. -/
def piHomotopyGroupEquiv (N : Type uN) :
    HomotopyGroup N (∀ i, X i) x ≃ ∀ i, HomotopyGroup N (X i) (x i) where
  toFun a i := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (piProj X i) rfl a
  invFun b := Quotient.lift (fun q => (⟦(piGenLoopEquiv X x).symm q⟧ : HomotopyGroup N _ x))
    (fun q q' h => Quotient.sound ((genLoop_homotopic_pi_iff X x _ _).2 h))
    (Quotient.choice b)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      change Quotient.lift _ _ (Quotient.choice fun i => ⟦piGenLoopEquiv X x p i⟧) = _
      rw [Quotient.choice_eq]
      rfl
  right_inv b := by
    induction b using Quotient.induction_on_pi with
    | h q =>
      funext i
      have h : (Quotient.choice fun i => (⟦q i⟧ : HomotopyGroup N (X i) (x i))) = ⟦q⟧ :=
        Quotient.choice_eq q
      change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (piProj X i) rfl
        (Quotient.lift _ _ (Quotient.choice fun i => (⟦q i⟧ : HomotopyGroup N (X i) (x i)))) = _
      rw [h]
      rfl

theorem piHomotopyGroupEquiv_apply (a : HomotopyGroup N (∀ i, X i) x) (i : ι) :
    piHomotopyGroupEquiv X x N a i = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (piProj X i) rfl a := rfl

@[simp] theorem piHomotopyGroupEquiv_mk (p : Ω^ N (∀ i, X i) x) :
    piHomotopyGroupEquiv X x N ⟦p⟧ = fun i => ⟦piGenLoopEquiv X x p i⟧ := rfl

/-! ### Naturality in based maps -/

variable {X x}
variable {Y : ι → Type uY} [∀ i, TopologicalSpace (Y i)] {y : ∀ i, Y i}

/-- The product map `∏ i, X i → ∏ i, Y i` of a family of maps. -/
def piMap (f : ∀ i, C(X i, Y i)) : C(∀ i, X i, ∀ i, Y i) :=
  ContinuousMap.pi fun i => (f i).comp (piProj X i)

@[simp] theorem piMap_apply (f : ∀ i, C(X i, Y i)) (a : ∀ i, X i) (i : ι) :
    piMap f a i = f i (a i) := rfl

/-- Naturality of the product isomorphism in a family of based maps. -/
theorem piHomotopyGroupEquiv_map (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i (x i) = y i)
    (a : HomotopyGroup N (∀ i, X i) x) :
    piHomotopyGroupEquiv Y y N (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (piMap f) (funext hf) a) =
      fun i => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (f i) (hf i) (piHomotopyGroupEquiv X x N a i) := by
  induction a using Quotient.inductionOn with
  | h p => rfl

variable (X x)

end Pi

end StableAdams.ArithmeticFractureSquare.Serre
