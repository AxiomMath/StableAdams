module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
public import StableAdams.Topology.Grassmannian.Infinite
public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryRankGrading
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Separation.Connected
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Special
import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.UnitaryBarCoproduct
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.FiniteProductRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-zero fibres of the block-sum Γ-space are contractible

* generic: `subsingleton_obj_of_isTerminal`, **`isIso_toPt`** (a levelwise singleton simplicial set is the point),
  **`weak_iff_contractible`** (a map to a levelwise singleton is weak iff the source is weakly contractible);
* **`subsingleton_singBar_U0`**: the singular bar of the trivial group `U(0)` is levelwise a singleton
  (`singBarIsoOfMulEquiv`, `singBar PUnit` terminal);
* **`fib_one_zero_unique`**: the rank-zero fibre of `KGeom(𝟏)` is levelwise a singleton
  (`kgeomOneIso`, `rank_kgeomOne`); **`contractible_fib_rankHom_zero`**: every rank-zero fibre of `KGeom(X)` is weakly
  contractible (fibrewise specialness);
* `fib_locRank_zero_unique`: the rank-zero fibres of a componentwise localization `A_L` are
  levelwise singletons.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

section Generic

/-- The simplices of a terminal simplicial set form a subsingleton. -/
theorem subsingleton_obj_of_isTerminal {G : SSet.{u}} (hG : IsTerminal G) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (G.obj K) := by
  obtain ⟨⟨m⟩⟩ := K
  constructor
  intro x y
  have h := hG.hom_ext (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
  simpa using congrArg SSet.yonedaEquiv h

/-- **A levelwise singleton is the point.** -/
theorem isIso_toPt (G : SSet.{u}) (hs : ∀ K, Subsingleton (G.obj K)) (hn : ∀ K, Nonempty (G.obj K)) :
    IsIso (SSet.stdSimplex.isTerminalObj₀.from G) := by
  refine isIso_of_bij _ fun K => ⟨fun x y _ => (hs K).elim x y, fun z => ?_⟩
  obtain ⟨x⟩ := hn K
  exact ⟨x, (subsingleton_obj_of_isTerminal SSet.stdSimplex.isTerminalObj₀ K).elim _ _⟩

/-- **A map to a levelwise singleton is weak iff its source is weakly contractible.** -/
theorem weak_iff_contractible {F G : SSet.{u}} (f : F ⟶ G) (hs : ∀ K, Subsingleton (G.obj K))
    (hn : ∀ K, Nonempty (G.obj K)) : SSetW.IsWeakEquivalence f ↔ IsWeaklyContractible F := by
  have := isIso_toPt G hs hn
  have e : f ≫ SSet.stdSimplex.isTerminalObj₀.from G = SSet.stdSimplex.isTerminalObj₀.from F :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  constructor
  · intro hf
    unfold IsWeaklyContractible
    rw [← e]
    exact hf.comp (SSetW.isWeakEquivalence_of_isIso _)
  · intro hF
    unfold IsWeaklyContractible at hF
    rw [← e] at hF
    exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) hF

end Generic

/-! ### The rank-zero fibres of `KGeom` -/

instance : Unique (UG (Fin 0)) where
  default := 1
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- **The singular bar of the trivial unitary group is levelwise a singleton.** -/
theorem subsingleton_singBar_U0 (K : SimplexCategoryᵒᵖ) : Subsingleton ((singBar (UG (Fin 0))).obj K) := by
  let e : UG (Fin 0) ≃* PUnit.{1} := MulEquiv.ofUnique
  let i := singBarIsoOfMulEquiv e (continuous_of_discreteTopology) (continuous_of_discreteTopology)
  constructor
  intro x y
  apply (show Function.Injective (i.hom.app K) from fun a b h => by
    have := congrArg (i.inv.app K) h
    simpa using this)
  exact Subsingleton.elim _ _

/-- **The rank-zero fibre of `KGeom(𝟏)` is levelwise a singleton.** -/
theorem fib_one_zero_unique (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((fib rankHom (FinPt.of 1) (zv _)).obj K) ∧ Nonempty ((fib rankHom (FinPt.of 1) (zv _)).obj K) := by
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨_, rk_point rankHom (FinPt.of 1) K⟩⟩⟩
  obtain ⟨⟨m⟩⟩ := K
  have hidx : ∀ z : (fib rankHom (FinPt.of 1) (zv _)).obj (op ⦋m⦌), (kgeomOneIso.hom.app (op ⦋m⦌) z.1).1 = 0 := by
    intro z
    rw [← rank_kgeomOne]
    exact congrArg (fun v : Vec ℕ (FinPt.of 1) => v.1 1) z.2
  have key : kgeomOneIso.hom.app (op ⦋m⦌) x.1 = kgeomOneIso.hom.app (op ⦋m⦌) y.1 := by
    have hx := hidx x
    have hy := hidx y
    revert hx hy
    generalize kgeomOneIso.hom.app (op ⦋m⦌) x.1 = p
    generalize kgeomOneIso.hom.app (op ⦋m⦌) y.1 = q
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    intro hi hj
    change i = 0 at hi
    change j = 0 at hj
    subst hi
    subst hj
    have := subsingleton_singBar_U0 (op ⦋m⦌)
    rw [Subsingleton.elim a b]
  exact Subtype.ext ((mono_iff_injective (kgeomOneIso.hom.app (op ⦋m⦌))).1 inferInstance key)

/-- **Every rank-zero fibre of `KGeom(X)` is weakly contractible.** -/
theorem contractible_fib_rankHom_zero (X : FinPt) : IsWeaklyContractible (fib rankHom X (zv X)) := by
  obtain ⟨n⟩ := X
  have hseg := segFib_KGeom_weak n (zv _)
  have hfac : ∀ K (w : Vec ℕ (FinPt.of 1)), w = zv _ → Subsingleton ((fib rankHom (FinPt.of 1) w).obj K) := by
    rintro K w rfl
    exact (fib_one_zero_unique K).1
  have hs : ∀ K, Subsingleton ((piFib rankHom n (zv _)).obj K) := fun K =>
    ⟨fun x y => funext fun j => (hfac K _ (push_zv (FinPt.proj n j))).elim (x j) (y j)⟩
  have hn : ∀ K, Nonempty ((piFib rankHom n (zv _)).obj K) := fun K =>
    ⟨fun j => ⟨_, (rk_point rankHom (FinPt.of 1) K).trans (push_zv _).symm⟩⟩
  have hc := (weak_iff_contractible (segFib rankHom n (zv _)) hs hn).1 hseg
  exact hc

/-! ### The rank-zero fibres of `A_L` -/

variable {M : Type u} [AddCommMonoid M] {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) {L : SSet.{u} ⥤ SSet.{u}}
  (η : 𝟭 SSet.{u} ⟶ L)

/-- The rank-zero fibres of `A_L` are levelwise singletons. -/
theorem fib_locRank_zero_unique (X : FinPt) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((fib (locRank r L) X (zv X)).obj K) ∧ Nonempty ((fib (locRank r L) X (zv X)).obj K) :=
  ⟨⟨fun x y => Subtype.ext ((eq_none_of_zero L r rfl x).trans (eq_none_of_zero L r rfl y).symm)⟩,
    ⟨⟨Option.none, rfl⟩⟩⟩

end StableAdams.AlgebraicPermutativeCategories.RankLocal
