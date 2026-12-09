module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.FibrationProjection
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Category.CompactlyGenerated
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.Whitehead

noncomputable section

universe u

namespace StableAdams.FiberQuotientStableEquivalence

theorem cg_terminal_elements {T : CompactlyGenerated.{u, u}}
    (hT : IsTerminal T) (t₀ t : T) : t = t₀ := by
  have h := hT.hom_ext (𝟙 T) (CompactlyGenerated.ofHom (ContinuousMap.const T t₀))
  exact congrArg (fun f : T ⟶ T ↦ ConcreteCategory.hom f t) h

theorem cg_pullback_range {P E T B : CompactlyGenerated.{u, u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (h : IsPullback i t p b) (hT : IsTerminal T) (t₀ : T) :
    Set.range (ConcreteCategory.hom i) =
      StableAdams.ArithmeticFractureSquare.Serre.fiber (show C(E, B) from ConcreteCategory.hom p)
        (ConcreteCategory.hom b t₀) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hw := congrArg (fun f : P ⟶ B ↦ ConcreteCategory.hom f y) h.w
    change ConcreteCategory.hom p (ConcreteCategory.hom i y) =
      ConcreteCategory.hom b (ConcreteCategory.hom t y) at hw
    change ConcreteCategory.hom p (ConcreteCategory.hom i y) = ConcreteCategory.hom b t₀
    rw [hw, cg_terminal_elements hT t₀ (ConcreteCategory.hom t y)]
  · intro hx
    let c : T ⟶ E := CompactlyGenerated.ofHom (ContinuousMap.const T x)
    have hc : c ≫ p = (𝟙 T) ≫ b := by
      ext z
      change ConcreteCategory.hom p x = ConcreteCategory.hom b z
      rw [cg_terminal_elements hT t₀ z]
      exact hx
    refine ⟨ConcreteCategory.hom (h.lift c (𝟙 T) hc) t₀, ?_⟩
    exact congrArg (fun f : T ⟶ E ↦ ConcreteCategory.hom f t₀) (h.lift_fst c (𝟙 T) hc)

theorem realized_pullback_range {P E T B : SSet.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (h : IsPullback i t p b) (hT : IsTerminal T) (t₀ : |T|) :
    Set.range (SSet.toTop.map i).hom =
      fiber (SSet.toTop.map p).hom (SSet.toTop.map b t₀) := by
  exact cg_pullback_range _ _ _ _ (h.map StableAdams.GammaSpaceHomotopyTheory.CGLimits.realCG)
    (hT.isTerminalObj StableAdams.GammaSpaceHomotopyTheory.CGLimits.realCG _) t₀


section PairTransport

universe v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (q : C(X, Y)) (y : Y) (A : Set X) (hA : A = fiber q y) (a : A)

def subsetProjectLoop {n : ℕ} (z : RelGenLoop n X A a) : Ω^ (Fin n) Y y :=
  ⟨q.comp z.val, fun w hw ↦ by
    exact (Set.ext_iff.mp hA (z.val w)).mp (z.property.1 w hw)⟩

def projectMulEquivOfEq (hq : IsSerreFibration q) (n : ℕ) :
    RelHomotopyGroup (n + 2) X A a ≃* HomotopyGroup (Fin (n + 2)) Y y := by
  subst A
  exact projectMulEquiv q a hq n

@[simp]
theorem projectMulEquivOfEq_mk (hq : IsSerreFibration q) (n : ℕ)
    (z : RelGenLoop (n + 2) X A a) :
    projectMulEquivOfEq q y A hA a hq n ⟦z⟧ = ⟦subsetProjectLoop q y A hA a z⟧ := by
  subst A
  rfl

@[simp]
theorem subsetProjectLoop_apply {n : ℕ} (z : RelGenLoop n X A a) (w : I^Fin n) :
    subsetProjectLoop q y A hA a z w = q (z.val w) := rfl

end PairTransport

end StableAdams.FiberQuotientStableEquivalence
