module

public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty

@[expose] public section

/-!
# Products and the `k`-product test for weak equivalences

* `isWeak_comp`, `isWeak_of_homotopyEquiv`, `isWeak_of_homeomorph`: composites, homotopy
  equivalences and homeomorphisms;
* **`isWeak_piMap`**: a product (any index type, in particular finite and empty) of weak
  equivalences, with the ordinary product topology;
* **`isWeak_kifyMap_iff`**, **`isWeak_kifyMap_piMap`**: the same for `k`-ified spaces, in particular
  finite CGWH (`k`-product) products;
* `isWeak_prodMap`: binary products.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

universe u v w

namespace StableAdams.SimplicialSpaceRealization

theorem isWeak_comp {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} (hg : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (g.comp f) :=
  hg.comp hf

/-- **Ordinary homotopy equivalences are weak equivalences**. -/
theorem isWeak_of_homotopyEquiv {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence e.toFun :=
  StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e

theorem isWeak_of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (e : C(X, Y)) :=
  isWeak_of_homotopyEquiv e.toHomotopyEquiv

/-! ### Products -/

section Pi

variable {ι : Type*} {X : ι → Type u} {Y : ι → Type v} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)]

/-- **Products of weak equivalences are weak equivalences** (any index type). -/
theorem isWeak_piMap (f : ∀ i, C(X i, Y i)) (hf : ∀ i, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f i)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (ContinuousMap.piMap f) := by
  refine isWeak_of_clp fun k g a hga => ?_
  have hc := fun i => clp_of_isWeak (hf i) k ((ContinuousMap.eval i).comp g)
    ((ContinuousMap.eval i).comp a) fun s => congrFun (hga s) i
  choose h H hh using hc
  refine ⟨ContinuousMap.pi h,
    { toFun := fun q i => H i q
      continuous_toFun := continuous_pi fun i => (H i).continuous
      map_zero_left := fun y => funext fun i => (H i).apply_zero y
      map_one_left := fun y => funext fun i => (H i).apply_one y
      prop' := fun t y hy => funext fun i => (H i).prop' t y hy }, fun s => funext fun i => hh i s⟩

end Pi

theorem isWeak_prodMap {X : Type*} {X' : Type*} {Y : Type*} {Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {f : C(X, Y)} {f' : C(X', Y')}
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f) (hf' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f') :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.prodMap f') := by
  refine isWeak_of_clp fun k g a hga => ?_
  obtain ⟨h, H, hh⟩ := clp_of_isWeak hf k (ContinuousMap.fst.comp g) (ContinuousMap.fst.comp a)
    fun s => congrArg Prod.fst (hga s)
  obtain ⟨h', H', hh'⟩ := clp_of_isWeak hf' k (ContinuousMap.snd.comp g) (ContinuousMap.snd.comp a)
    fun s => congrArg Prod.snd (hga s)
  refine ⟨h.prodMk h',
    { toFun := fun q => (H q, H' q)
      continuous_toFun := H.continuous.prodMk H'.continuous
      map_zero_left := fun y => Prod.ext (H.apply_zero y) (H'.apply_zero y)
      map_one_left := fun y => Prod.ext (H.apply_one y) (H'.apply_one y)
      prop' := fun t y hy => Prod.ext (H.prop' t y hy) (H'.prop' t y hy) },
    fun s => Prod.ext (hh s) (hh' s)⟩

/-! ### The `k`-product test -/

/-- **Weak equivalences are unchanged by `k`-ification.** -/
theorem isWeak_kifyMap_iff {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kifyMap.{u} p) ↔ StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence p := by
  rw [isWeak_iff_cubical, isWeak_iff_cubical]
  exact isCubicalWeakEquivalence_kifyMap_iff

/-- **Finite (any) `k`-products of weak equivalences are weak equivalences.** -/
theorem isWeak_kifyMap_piMap {ι : Type*} {X : ι → Type v} {Y : ι → Type w}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] (f : ∀ i, C(X i, Y i))
    (hf : ∀ i, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f i)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kifyMap.{u} (ContinuousMap.piMap f)) :=
  (isWeak_kifyMap_iff _).2 (isWeak_piMap f hf)

end StableAdams.SimplicialSpaceRealization
