module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.HomotopyClassQuotient
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.PiZeroPiOne
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invariance of bijectivity of `π_n(g, -)` within a component

For a map `g : Y ⟶ Z` of Kan complexes, bijectivity of `mapπ g n y` depends only on the component
of `y` (`bijective_riou_mapπ_of_π₀`).  This replaces Riou's fundamental-groupoid action
(`TopCatModelCategory/SSet/FundamentalGroupoidAction.lean`, `W.bijective_of_iso`) in the
2-out-of-3 property of `W`; the proof goes through the realization: Milnor's theorem for the units
(`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.bijective_mapπ_unit`), the singular–cubical comparison
(`StableAdams.GammaSpaceHomotopyTheory.SingularCube.singularCubicalEquiv_naturality`) and the change of base point along paths
(`StableAdams.GammaSpaceHomotopyTheory.bijective_homotopyGroupMap_of_path`).
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Riou

open SSet

variable {X Y Z : SSet.{u}}

/-- Riou's `mapπ` and the project's `KanCx.mapπ` have the same bijectivity. -/
lemma bijective_riou_iff_kanCx [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (n : ℕ)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y) :
    Function.Bijective (mapπ f n x y h) ↔ Function.Bijective (KanCx.mapπ (n := n) f h) :=
  (bijective_iff_of_conj (KanCx.piHomotopyEquiv X n x) (KanCx.piHomotopyEquiv Y n y)
    (fun a => KanCx.piHomotopyEquiv_naturality f h a)).symm

lemma kanCx_mapπ_congr {f f' : X ⟶ Y} (hff' : f = f') {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : f.app _ x = y) (h' : f'.app _ x = y) {n : ℕ} [KanComplex X] [KanComplex Y] :
    KanCx.mapπ (n := n) f h = KanCx.mapπ (n := n) f' h' := by
  subst hff'; rfl

/-- Conjugation by the units: bijectivity of `π_n(g, v)` agrees with that of
`π_n(Sing |g|, η v)`. -/
lemma bijective_kanCx_iff_sing [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ)
    (v : Y _⦋0⦌) :
    Function.Bijective (KanCx.mapπ (n := n) g (rfl : g.app _ v = _)) ↔
      Function.Bijective (KanCx.mapπ (n := n) (TopCat.toSSet.map (SSet.toTop.map g))
        (rfl : (TopCat.toSSet.map (SSet.toTop.map g)).app _ ((sSetTopAdj.unit.app Y).app _ v) =
          _)) := by
  have hY := KanQuillen.Milnor.bijective_mapπ_unit n Y v
  have hZ := KanQuillen.Milnor.bijective_mapπ_unit n Z (g.app _ v)
  have hnat : g ≫ sSetTopAdj.unit.app Z =
      sSetTopAdj.unit.app Y ≫ TopCat.toSSet.map (SSet.toTop.map g) :=
    sSetTopAdj.unit.naturality g
  have hv : (TopCat.toSSet.map (SSet.toTop.map g)).app _ ((sSetTopAdj.unit.app Y).app _ v) =
      (sSetTopAdj.unit.app Z).app _ (g.app _ v) :=
    by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌)) v
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply] at this
      exact this.symm
  have e₁ : (KanCx.mapπ (n := n) (sSetTopAdj.unit.app Z) rfl) ∘
      (KanCx.mapπ (n := n) g (rfl : g.app _ v = _)) =
      (KanCx.mapπ (n := n) (TopCat.toSSet.map (SSet.toTop.map g)) hv) ∘
        (KanCx.mapπ (n := n) (sSetTopAdj.unit.app Y) (rfl : _ = (sSetTopAdj.unit.app Y).app _ v)) := by
    funext a
    simp only [Function.comp_apply, KanCx.mapπ_comp]
    exact congrFun (kanCx_mapπ_congr hnat _ _) a
  rw [KanQuillen.Milnor.bijective_mapπ_iff_of_eq _ rfl hv]
  constructor
  · intro hg
    have := hZ.comp hg
    rw [e₁] at this
    exact (Function.Bijective.of_comp_iff _ hY).1 this
  · intro hG
    have := hG.comp hY
    rw [← e₁] at this
    exact (Function.Bijective.of_comp_iff' hZ _).1 this

/-- For a continuous map `G`, bijectivity of `π_n(Sing G, w)` is that of the cubical map. -/
lemma bijective_kanCx_sing_iff {T T' : TopCat.{u}} (G : T ⟶ T') (n : ℕ)
    (w : (TopCat.toSSet.obj T) _⦋0⦌) :
    Function.Bijective (KanCx.mapπ (n := n) (TopCat.toSSet.map G)
        (rfl : (TopCat.toSSet.map G).app _ w = _)) ↔
      Function.Bijective (homotopyGroupMap (Fin n) G.hom (TopCat.toSSetObj₀Equiv w)) := by
  obtain ⟨t, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := T)).symm.surjective w
  rw [Equiv.apply_symm_apply]
  exact bijective_iff_of_conj SingularCube.singularCubicalEquiv SingularCube.singularCubicalEquiv
    (SingularCube.singularCubicalEquiv_naturality G)

/-- **Base point invariance**: bijectivity of `π_n(g, y)` only depends on the component of `y`. -/
theorem bijective_kanCx_of_π₀ [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ)
    {y y' : Y _⦋0⦌} (hyy' : π₀.mk y = π₀.mk y')
    (hb : Function.Bijective (KanCx.mapπ (n := n) g (rfl : g.app _ y = _))) :
    Function.Bijective (KanCx.mapπ (n := n) g (rfl : g.app _ y' = _)) := by
  rw [bijective_kanCx_iff_sing, bijective_kanCx_sing_iff] at hb ⊢
  have hj : ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y)) =
      ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y')) := by
    rw [← singularPiZeroEquiv_mk, ← singularPiZeroEquiv_mk, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk,
      hyy']
  have hJ : Joined (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y))
      (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y')) := Quotient.exact hj
  exact StableAdams.GammaSpaceHomotopyTheory.bijective_homotopyGroupMap_of_path n _ hJ.somePath hb

/-- The same for Riou's `mapπ`. -/
theorem bijective_riou_mapπ_of_π₀ [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ)
    {y y' : Y _⦋0⦌} (hyy' : π₀.mk y = π₀.mk y')
    (hb : Function.Bijective (mapπ g n y _ rfl)) :
    Function.Bijective (mapπ g n y' _ rfl) := by
  rw [bijective_riou_iff_kanCx] at hb ⊢
  exact bijective_kanCx_of_π₀ g n hyy' hb

end StableAdams.GammaSpaceHomotopyTheory.Models.Riou
