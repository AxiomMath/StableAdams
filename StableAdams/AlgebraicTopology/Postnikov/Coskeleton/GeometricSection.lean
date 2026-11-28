module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Combinatorial and topological homotopy groups of a Kan complex

For a Kan complex `K` with vertex `x`, let `|K| = SSet.toTop.obj K` with realized vertex
`|x| = StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex x`.

* `piTopMap K n x : π_n(K, x) ⟶ π_n(|K|, |x|)` is the combinatorial-to-topological map: the
  Milnor unit `K ⟶ Sing |K|` (`bijective_mapπ_unit`) followed by the singular–cubical
  comparison `singularCubicalEquiv`. `bijective_piTopMap` shows it is bijective, for every `n`.
* `homotopyGroupMap_comp_piTopMap`: it is natural in maps of Kan complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor KanCx
open scoped Topology.Homotopy

namespace StableAdams.EtaleHomotopyType

namespace Postnikov

open RealizationPiZero SingularCube

/-- The unit at a vertex lands at the singular vertex of its realization. -/
lemma unit_app_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    (sSetTopAdj.unit.app K).app _ x = y0 (vertex x) :=
  (TopCat.toSSetObj₀Equiv.symm_apply_apply _).symm

/-- The unit at a vertex, after a map, lands at the singular vertex of the realized image. -/
lemma unit_nat_vertex {K L : SSet.{u}} (u : K ⟶ L) (x : K _⦋0⦌) :
    (u ≫ sSetTopAdj.unit.app L).app _ x = y0 ((SSet.toTop.map u) (vertex x)) :=
  (congrArg (fun g => g.app _ x) (sSetTopAdj.unit.naturality u)).trans
    (congrArg ((TopCat.toSSet.map (SSet.toTop.map u)).app _) (unit_app_vertex K x))

/-- **The combinatorial-to-topological homotopy group map** of a Kan complex. -/
def piTopMap (K : SSet.{u}) [KanComplex K] (n : ℕ) (x : K _⦋0⦌) :
    KanCx.π K n x → HomotopyGroup (Fin n) (SSet.toTop.obj K) (vertex x) :=
  singularCubicalEquiv ∘ KanCx.mapπ (n := n) (sSetTopAdj.unit.app K) (unit_app_vertex K x)

/-- **Combinatorial and topological homotopy groups of a Kan complex agree.** -/
theorem bijective_piTopMap (K : SSet.{u}) [KanComplex K] (n : ℕ) (x : K _⦋0⦌) :
    Function.Bijective (piTopMap K n x) :=
  singularCubicalEquiv.bijective.comp
    ((bijective_mapπ_iff_of_eq _ rfl (unit_app_vertex K x)).1 (bijective_mapπ_unit n K x))

lemma mapπ_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {f g : X ⟶ Y} (h : f = g) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (hf : f.app _ x = y) (hg : g.app _ x = y) (n : ℕ) (a : KanCx.π X n x) :
    KanCx.mapπ (n := n) f hf a = KanCx.mapπ (n := n) g hg a := by
  subst h; rfl

/-- **Naturality of the comparison** in maps of Kan complexes. -/
theorem homotopyGroupMap_comp_piTopMap {K L : SSet.{u}} [KanComplex K] [KanComplex L] (u : K ⟶ L)
    (n : ℕ) (x : K _⦋0⦌) (a : KanCx.π K n x) :
    homotopyGroupMap (Fin n) (SSet.toTop.map u).hom (vertex x) (piTopMap K n x a) =
      singularCubicalEquiv (KanCx.mapπ (n := n) (u ≫ sSetTopAdj.unit.app L)
        (unit_nat_vertex u x) a) := by
  rw [piTopMap, Function.comp_apply, ← singularCubicalEquiv_naturality]
  congr 1
  rw [mapπ_comp_apply _ _ (unit_app_vertex K x) (y0_map (SSet.toTop.map u))
    ((congrArg ((TopCat.toSSet.map (SSet.toTop.map u)).app _) (unit_app_vertex K x)))]
  exact mapπ_congr (sSetTopAdj.unit.naturality u).symm _ _ n a

end Postnikov

end StableAdams.EtaleHomotopyType
