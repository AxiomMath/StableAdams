module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointBijective
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Injectivity and surjectivity of `KanCx.mapπ` only depend on the component of the base point

For a map `g : Y ⟶ Z` of Kan complexes (arbitrary universe) and vertices `y, y'` in the same component,
the maps `KanCx.mapπ (n := n) g` at `y` and at `y'` are **conjugate** by bijections (`conj_mapπ_of_π₀`). Hence
injectivity and surjectivity transfer (`injective_mapπ_of_π₀`, `surjective_mapπ_of_π₀`).

The conjugacy is assembled along the bijectivity argument of
`StableAdams.GammaSpaceHomotopyTheory.Models.Riou.bijective_kanCx_of_π₀`: the Milnor units (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.bijective_mapπ_unit`),
the singular–cubical comparison (`StableAdams.GammaSpaceHomotopyTheory.SingularCube.singularCubicalEquiv_naturality`) and the change of base
point along a path (`StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp_changeBasePt`, `StableAdams.GammaSpaceHomotopyTheory.bijective_changeBasePt`). Only the
final step differs: those squares are recorded as conjugacies rather than as bijectivity equivalences.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

/-- `f'` is conjugate to `f` by bijections of the sources and of the targets. -/
def Conj {α β α' β' : Type*} (f : α → β) (f' : α' → β') : Prop :=
  ∃ (eA : α ≃ α') (eB : β ≃ β'), ∀ a, f' (eA a) = eB (f a)

namespace Conj

variable {α β α' β' α'' β'' : Type*} {f : α → β} {f' : α' → β'} {f'' : α'' → β''}

theorem refl (f : α → β) : Conj f f := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

theorem symm (h : Conj f f') : Conj f' f := by
  obtain ⟨eA, eB, h⟩ := h
  refine ⟨eA.symm, eB.symm, fun a => eB.injective ?_⟩
  rw [Equiv.apply_symm_apply, ← h, Equiv.apply_symm_apply]

theorem trans (h : Conj f f') (h' : Conj f' f'') : Conj f f'' := by
  obtain ⟨eA, eB, h⟩ := h
  obtain ⟨eA', eB', h'⟩ := h'
  exact ⟨eA.trans eA', eB.trans eB', fun a => by
    simp only [Equiv.trans_apply]
    rw [h', h]⟩

theorem of_bijective (eA : α → α') (eB : β → β') (hA : Function.Bijective eA) (hB : Function.Bijective eB)
    (h : ∀ a, f' (eA a) = eB (f a)) : Conj f f' :=
  ⟨Equiv.ofBijective eA hA, Equiv.ofBijective eB hB, h⟩

theorem eq (h : Conj f f') : ∃ (eA : α ≃ α') (eB : β ≃ β'), f' = eB ∘ f ∘ eA.symm := by
  obtain ⟨eA, eB, h⟩ := h
  exact ⟨eA, eB, funext fun a' => by rw [← eA.apply_symm_apply a', h]; simp⟩

theorem injective_iff (h : Conj f f') : Function.Injective f ↔ Function.Injective f' := by
  obtain ⟨eA, eB, rfl⟩ := h.eq
  rw [EquivLike.comp_injective, EquivLike.injective_comp]

theorem surjective_iff (h : Conj f f') : Function.Surjective f ↔ Function.Surjective f' := by
  obtain ⟨eA, eB, rfl⟩ := h.eq
  rw [EquivLike.comp_surjective, EquivLike.surjective_comp]

theorem bijective_iff (h : Conj f f') : Function.Bijective f ↔ Function.Bijective f' :=
  and_congr h.injective_iff h.surjective_iff

end Conj

open StableAdams.GammaSpaceHomotopyTheory SSet

variable {Y Z : SSet.{u}}

/-- Changing the target base point along an equality. -/
theorem conj_mapπ_of_eq [KanComplex Y] [KanComplex Z] (f : Y ⟶ Z) (n : ℕ) {y : Y _⦋0⦌} {z z' : Z _⦋0⦌}
    (h : f.app _ y = z) (h' : f.app _ y = z') :
    Conj (KanCx.mapπ (n := n) f h) (KanCx.mapπ (n := n) f h') := by
  subst h
  subst h'
  exact Conj.refl _

/-- Conjugation by the Milnor units. -/
theorem conj_unit [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ) (v : Y _⦋0⦌) :
    Conj (KanCx.mapπ (n := n) g (rfl : g.app _ v = _))
      (KanCx.mapπ (n := n) (TopCat.toSSet.map (SSet.toTop.map g))
        (rfl : (TopCat.toSSet.map (SSet.toTop.map g)).app _ ((sSetTopAdj.unit.app Y).app _ v) = _)) := by
  have hY := KanQuillen.Milnor.bijective_mapπ_unit n Y v
  have hZ := KanQuillen.Milnor.bijective_mapπ_unit n Z (g.app _ v)
  have hnat : g ≫ sSetTopAdj.unit.app Z = sSetTopAdj.unit.app Y ≫ TopCat.toSSet.map (SSet.toTop.map g) :=
    sSetTopAdj.unit.naturality g
  have hv : (TopCat.toSSet.map (SSet.toTop.map g)).app _ ((sSetTopAdj.unit.app Y).app _ v) =
      (sSetTopAdj.unit.app Z).app _ (g.app _ v) := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌)) v
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this.symm
  have e₁ : ∀ a, (KanCx.mapπ (n := n) (TopCat.toSSet.map (SSet.toTop.map g)) hv)
      (KanCx.mapπ (n := n) (sSetTopAdj.unit.app Y) (rfl : _ = (sSetTopAdj.unit.app Y).app _ v) a) =
      (KanCx.mapπ (n := n) (sSetTopAdj.unit.app Z) rfl) (KanCx.mapπ (n := n) g (rfl : g.app _ v = _) a) := by
    intro a
    simp only [KanCx.mapπ_comp]
    exact (congrFun (Models.Riou.kanCx_mapπ_congr hnat _ _) a).symm
  exact (Conj.of_bijective _ _ hY hZ e₁).trans (conj_mapπ_of_eq _ n hv rfl)

/-- Conjugation by the singular–cubical comparison. -/
theorem conj_sing {T T' : TopCat.{u}} (G : T ⟶ T') (n : ℕ) (w : (TopCat.toSSet.obj T) _⦋0⦌) :
    Conj (KanCx.mapπ (n := n) (TopCat.toSSet.map G) (rfl : (TopCat.toSSet.map G).app _ w = _))
      (homotopyGroupMap (Fin n) G.hom (TopCat.toSSetObj₀Equiv w)) := by
  obtain ⟨t, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := T)).symm.surjective w
  rw [Equiv.apply_symm_apply]
  exact ⟨SingularCube.singularCubicalEquiv (t := t),
    (SingularCube.singularCubicalEquiv (t := G t) : KanCx.π (TopCat.toSSet.obj T') n (SingularCube.y0 (G t)) ≃ _),
    fun a => (SingularCube.singularCubicalEquiv_naturality G a).symm⟩

/-- Conjugation by the change of base point along a path. -/
theorem conj_path {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] (n : ℕ) (g : C(X, X'))
    {x₀ x₁ : X} (p : Path x₀ x₁) :
    Conj (homotopyGroupMap (Fin n) g x₀) (homotopyGroupMap (Fin n) g x₁) :=
  Conj.of_bijective (changeBasePt n p) (changeBasePt n (p.map g.continuous)) (bijective_changeBasePt n p)
    (bijective_changeBasePt n _) (fun a => congrFun (homotopyGroupMap_comp_changeBasePt n g p) a)

/-- **Base point conjugacy**: within a component, the maps `π_n(g, y)` are conjugate by bijections. -/
theorem conj_mapπ_of_π₀ [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ) {y y' : Y _⦋0⦌}
    (hyy' : π₀.mk y = π₀.mk y') :
    Conj (KanCx.mapπ (n := n) g (rfl : g.app _ y = _)) (KanCx.mapπ (n := n) g (rfl : g.app _ y' = _)) := by
  have hj : ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y)) =
      ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y')) := by
    rw [← singularPiZeroEquiv_mk, ← singularPiZeroEquiv_mk, ← SSet.mapπ₀_mk,
      ← SSet.mapπ₀_mk, hyy']
  have hJ : Joined (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y))
      (TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app _ y')) := Quotient.exact hj
  exact (conj_unit g n y).trans ((conj_sing _ n _).trans ((conj_path n _ hJ.somePath).trans
    ((conj_sing _ n _).symm.trans (conj_unit g n y').symm)))

theorem injective_mapπ_of_π₀ [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ) {y y' : Y _⦋0⦌}
    (hyy' : π₀.mk y = π₀.mk y') (h : Function.Injective (KanCx.mapπ (n := n) g (rfl : g.app _ y = _))) :
    Function.Injective (KanCx.mapπ (n := n) g (rfl : g.app _ y' = _)) :=
  (conj_mapπ_of_π₀ g n hyy').injective_iff.1 h

theorem surjective_mapπ_of_π₀ [KanComplex Y] [KanComplex Z] (g : Y ⟶ Z) (n : ℕ) {y y' : Y _⦋0⦌}
    (hyy' : π₀.mk y = π₀.mk y') (h : Function.Surjective (KanCx.mapπ (n := n) g (rfl : g.app _ y = _))) :
    Function.Surjective (KanCx.mapπ (n := n) g (rfl : g.app _ y' = _)) :=
  (conj_mapπ_of_π₀ g n hyy').surjective_iff.1 h

end StableAdams.ConnectiveComplexKTheory.Connectivity
