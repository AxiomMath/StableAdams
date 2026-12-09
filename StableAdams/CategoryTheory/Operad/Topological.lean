module

public import StableAdams.Topology.Category.CGWH.Colimits
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.CategoryTheory.Operad.Permutation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Native topological operads

Conventions in the category `CGWH` (`TopModel`):

* `car X`, `und f`: the underlying space of an object and the underlying continuous map of a
  morphism; `MapSp`: the compact-test mapping space `[X, Y]ₖ`;
* `mkT Y`, `hm f`: the object of `CGWH` given by a Hausdorff compactly generated space, and the
  morphism given by a continuous map of such spaces;
* `TopOperad`: a native unital symmetric operad in `CGWH`: spaces `P(r)` for all `r ≥ 0`, with a
  unital symmetric operad structure on the underlying sets, continuous right `Σ_r`-actions and
  continuous structure maps out of `k`-products.
-/

open CategoryTheory Limits MorphismProperty Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.OpCells

open StableAdams.GammaSpaceHomotopyTheory.TopModel StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-! ### Underlying spaces, maps and mapping spaces -/

/-- The underlying space of a `CGWH` object. -/
abbrev car (X : CGWH.{u}) : Type u := cgwhToTop.obj X

/-- The underlying continuous map. -/
abbrev und {X Y : CGWH.{u}} (f : X ⟶ Y) : C(car X, car Y) := (cgwhToTop.map f).hom

/-- The compact-test mapping space `[X, Y]ₖ`. -/
abbrev MapSp (X Y : CGWH.{u}) : Type u := StableAdams.ArithmeticFractureSquare.CompactTest.kHom.{u} (car X) (car Y)

/-- A `CGWH` map from a continuous map of Hausdorff compactly generated spaces. -/
abbrev hm {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Y]
    [UCompactlyGeneratedSpace.{u} Z] [T2Space Y] [T2Space Z] (f : C(Y, Z)) :
    CGWH.mk Y isWeakHausdorff_of_t2 ⟶ CGWH.mk Z isWeakHausdorff_of_t2 :=
  ObjectProperty.homMk (CompactlyGenerated.ofHom f)

/-- `CGWH.mk` of a Hausdorff compactly generated space. -/
abbrev mkT (Y : Type u) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] [T2Space Y] :
    CGWH.{u} := CGWH.mk Y isWeakHausdorff_of_t2

/-! ### Native operads -/

/-- The discrete topology on `Σ_n`. -/
scoped instance permTop (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

scoped instance (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SetOperad

/-- **A native unital symmetric operad in `CGWH`**: spaces `P(r)` (all `r ≥ 0`, full `P(0)`),
a unital symmetric operad structure on the underlying sets, continuous right `Σ_r`-actions and
structure maps continuous out of the `k`-products `P(k) ×ₖ ∏ₐ P(nₐ)`. -/
structure TopOperad where
  O : ℕ → CGWH.{u}
  str : Str fun r => car (O r)
  continuous_act : ∀ (r : ℕ) (σ : Equiv.Perm (Fin r)), Continuous fun x : car (O r) => str.act x σ
  continuous_comp : ∀ (k : ℕ) (n : Fin k → ℕ),
    Continuous fun p : KSpace (car (O k) × ∀ a, car (O (n a))) => str.comp n p.1 p.2

end StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.OpCells
