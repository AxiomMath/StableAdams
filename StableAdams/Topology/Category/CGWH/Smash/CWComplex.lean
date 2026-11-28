module

public import StableAdams.Topology.CWComplex.Classical.CGWHProduct
public import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.Topology.CWComplex.Classical.Collapse
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.Topology.CWComplex.Classical.CollapseQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The smash of zero-cell-pointed CW complexes is a collapsed CW k-product

For Hausdorff CW complexes `A`, `B` (structures on `univ`) pointed by `0`-cells `a₀`, `b₀`, the
topological smash `TopSmash a₀ b₀ = k(A × B)/(A ∨ B)` of this library (the ordinary quotient of
the k-product by the wedge relation, `StableAdams.GammaSpaceHomotopyTheory.TopSmash`) is *exactly* the collapse of the
coordinate wedge subcomplex `wedge` of the CW k-product `k(∏_{b : Bool} Y b)`
(`StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct`, with `Y true = A`, `Y false = B`), along the explicit
homeomorphism `k(∏ Y) ≅ k(A × B)`: `smashMap` is a collapse of `wedge` (`isCollapse_smashMap`).
Hence `TopSmash a₀ b₀` is Hausdorff, compactly generated and weak Hausdorff (no weak Hausdorff
reflection) and carries the CW structure `smashCW` with the smash basepoint as the new `0`-cell.
-/

open Topology Set Metric

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash

open Topology.RelCWComplex StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

/-! ### The two-factor family -/

/-- The family `Bool → Type`, `true ↦ A`, `false ↦ B`. -/
def Y2 (A B : Type u) : Bool → Type u
  | true => A
  | false => B

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

instance instTop : ∀ b, TopologicalSpace (Y2 A B b)
  | true => ‹TopologicalSpace A›
  | false => ‹TopologicalSpace B›

instance instT2 [T2Space A] [T2Space B] : ∀ b, T2Space (Y2 A B b)
  | true => ‹T2Space A›
  | false => ‹T2Space B›

/-- The CW structures of the two factors. -/
@[instance_reducible]
def instCW [CWComplex (univ : Set A)] [CWComplex (univ : Set B)] :
    ∀ b, CWComplex (univ : Set (Y2 A B b))
  | true => ‹CWComplex (univ : Set A)›
  | false => ‹CWComplex (univ : Set B)›

/-- `∏_{b} Y b ≅ A × B`. -/
def piHomeo : (∀ b, Y2 A B b) ≃ₜ A × B where
  toFun y := (y true, y false)
  invFun p b := match b with
    | true => p.1
    | false => p.2
  left_inv y := by
    funext b
    cases b <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply true).prodMk (continuous_apply false)
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact continuous_snd
    · exact continuous_fst

/-- Kification of a homeomorphism. -/
def kHomeo {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    KSpace Y ≃ₜ KSpace Z where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  continuous_toFun := by
    refine continuous_from_compactlyGenerated (X := Y) _ fun S h => ?_
    exact continuous_toKSpace_compHaus S ⟨_, e.continuous.comp h.continuous⟩
  continuous_invFun := by
    refine continuous_from_compactlyGenerated (X := Z) _ fun S h => ?_
    exact continuous_toKSpace_compHaus S ⟨_, e.symm.continuous.comp h.continuous⟩

/-! ### The coordinate wedge subcomplex -/

section Wedge

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]

/-- A `0`-cell, as a subcomplex. -/
def pointSub (z₀ : Z) (c : cell (univ : Set Z) 0) (hc : closedCell 0 c = {z₀}) :
    Subcomplex (univ : Set Z) :=
  CWComplex.Subcomplex.mk' _ {z₀}
    (fun n => {x | (⟨n, x⟩ : Σ m, cell (univ : Set Z) m) = ⟨0, c⟩})
    (by
      rintro n ⟨x, hx⟩
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      exact hc.le)
    (by
      apply Subset.antisymm
      · simp only [iUnion_subset_iff]
        rintro n ⟨x, hx⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
        obtain rfl := eq_of_heq h
        rw [← hc]
        exact openCell_subset_closedCell _ _
      · rintro _ rfl
        simp only [mem_iUnion]
        refine ⟨0, ⟨c, rfl⟩, ?_⟩
        rw [openCell_zero_eq_singleton]
        rw [closedCell_zero_eq_singleton] at hc
        exact hc.symm ▸ rfl)

lemma coe_pointSub (z₀ : Z) (c : cell (univ : Set Z) 0) (hc : closedCell 0 c = {z₀}) :
    (pointSub z₀ c hc : Set Z) = {z₀} := rfl

end Wedge

variable [T2Space A] [T2Space B] [CWComplex (univ : Set A)] [CWComplex (univ : Set B)]

attribute [local instance] instCW

variable (a₀ : A) (ca : cell (univ : Set A) 0) (hca : closedCell 0 ca = {a₀})
  (b₀ : B) (cb : cell (univ : Set B) 0) (hcb : closedCell 0 cb = {b₀})

/-- The factor subcomplexes of `{a₀} × B`. -/
def leftFactors : ∀ b, Subcomplex (univ : Set (Y2 A B b))
  | true => pointSub a₀ ca hca
  | false => ⊤

/-- The factor subcomplexes of `A × {b₀}`. -/
def rightFactors : ∀ b, Subcomplex (univ : Set (Y2 A B b))
  | true => ⊤
  | false => pointSub b₀ cb hcb

/-- **The coordinate wedge** `{a₀} × B ∪ A × {b₀}`, a subcomplex of the CW k-product. -/
def wedge : Subcomplex (univ : Set (P (Y2 A B))) :=
  prodSubcomplex (leftFactors a₀ ca hca) ⊔ prodSubcomplex (rightFactors b₀ cb hcb)

lemma mem_wedge_iff (y : P (Y2 A B)) :
    y ∈ (wedge a₀ ca hca b₀ cb hcb : Set (P (Y2 A B))) ↔
      (show ∀ b, Y2 A B b from y) true = a₀ ∨ (show ∀ b, Y2 A B b from y) false = b₀ := by
  change y ∈ ((prodSubcomplex (leftFactors a₀ ca hca) ⊔
    prodSubcomplex (rightFactors b₀ cb hcb) : Subcomplex _) : Set (P (Y2 A B))) ↔ _
  rw [StableAdams.ArithmeticFractureSquare.CWCylinder.Subcomplex.coe_sup', coe_prodSubcomplex, coe_prodSubcomplex]
  simp only [mem_union, mem_preimage, mem_univ_pi]
  constructor
  · rintro (h | h)
    · exact Or.inl (h true)
    · exact Or.inr (h false)
  · rintro (h | h)
    · refine Or.inl fun b => ?_
      cases b
      · exact mem_univ _
      · exact h
    · refine Or.inr fun b => ?_
      cases b
      · exact h
      · exact mem_univ _

lemma wedge_nonempty : ((wedge a₀ ca hca b₀ cb hcb : Set (P (Y2 A B)))).Nonempty := by
  refine ⟨(show P (Y2 A B) from (piHomeo (A := A) (B := B)).symm (a₀, b₀)), ?_⟩
  rw [mem_wedge_iff]
  exact Or.inl rfl

/-! ### The smash as a collapse -/

/-- The quotient map `k(∏ Y) ⊇ univ → A ∧ B`. -/
def smashMap : ↥(univ : Set (P (Y2 A B))) → TopSmash a₀ b₀ :=
  fun y => TopSmash.mk (kHomeo piHomeo y.1)

lemma kHomeo_apply (y : P (Y2 A B)) :
    (show A × B from kHomeo (piHomeo (A := A) (B := B)) y) =
      ((show ∀ b, Y2 A B b from y) true, (show ∀ b, Y2 A B b from y) false) := rfl

/-- **The smash is the collapse of the coordinate wedge.** -/
theorem isCollapse_smashMap :
    IsCollapse (wedge a₀ ca hca b₀ cb hcb) (smashMap a₀ b₀) where
  isQuotientMap := by
    have h1 : IsQuotientMap (TopSmash.mk (a₀ := a₀) (b₀ := b₀)) := isQuotientMap_quot_mk
    exact h1.comp ((kHomeo piHomeo).isQuotientMap.comp
      (Homeomorph.Set.univ (P (Y2 A B))).isQuotientMap)
  eq_iff y z := by
    have hw : ∀ y : P (Y2 A B), ((show A × B from kHomeo (piHomeo (A := A) (B := B)) y).1 = a₀ ∨
        (show A × B from kHomeo (piHomeo (A := A) (B := B)) y).2 = b₀) ↔
        y ∈ (wedge a₀ ca hca b₀ cb hcb : Set (P (Y2 A B))) := fun y => by
      rw [mem_wedge_iff]
      rfl
    constructor
    · intro h
      have h' := Quot.eqvGen_exact h
      clear h
      suffices ∀ p q, Relation.EqvGen (topWedgeRel a₀ b₀) p q → p = q ∨
          ((((show A × B from p).1 = a₀ ∨ (show A × B from p).2 = b₀)) ∧
            ((show A × B from q).1 = a₀ ∨ (show A × B from q).2 = b₀)) by
        rcases this _ _ h' with h | ⟨h1, h2⟩
        · left
          exact Subtype.ext ((kHomeo piHomeo).injective h)
        · exact Or.inr ⟨(hw y.1).1 h1, (hw z.1).1 h2⟩
      intro p q hpq
      induction hpq with
      | rel x y hxy => exact Or.inr hxy
      | refl x => exact Or.inl rfl
      | symm x y _ ih =>
        rcases ih with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨h3, h4⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h4⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · exact Quot.sound ⟨(hw y.1).2 h1, (hw z.1).2 h2⟩

/-- **The CW structure on the smash**: the cells of the CW k-product outside the coordinate
wedge, and the basepoint as the new `0`-cell. -/
@[instance_reducible]
def smashCW : CWComplex (univ : Set (TopSmash a₀ b₀)) :=
  cwComplex (isCollapse_smashMap a₀ ca hca b₀ cb hcb) (wedge_nonempty a₀ ca hca b₀ cb hcb)

include ca hca cb hcb in
/-- **The smash of zero-cell-pointed Hausdorff CW complexes is Hausdorff.** -/
theorem t2Space_smash : T2Space (TopSmash a₀ b₀) :=
  CWCollapse.t2Space (isCollapse_smashMap a₀ ca hca b₀ cb hcb)

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash
