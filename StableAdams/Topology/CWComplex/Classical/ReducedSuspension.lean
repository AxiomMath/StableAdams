module

public import StableAdams.Topology.Category.CGWH.LoopSpace
public import StableAdams.Topology.CWComplex.Classical.Cylinder
public import StableAdams.Topology.CWComplex.Classical.Collapse
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.CWComplex.Classical.CollapseQuotient
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The CW structure of the ordered reduced suspension

For a pointed
Hausdorff CW complex `X` (a CW structure on `univ`) whose basepoint `x₀` is a `0`-cell `c₀`:

* `Susp x₀ = (I ×_k X)/((∂I × X) ∪ (I × {x₀}))`: the actual ordinary quotient of the CGWH
  product `k(I × X)` (interval coordinate first) collapsing the stated union;
* `isCollapse_suspMap`: through the homeomorphism `X × I ≃ₜ k(I × X)` of the product-cell
  cylinder `X × I` (two vertices and one edge of `I`, `StableAdams.ArithmeticFractureSquare.CWCylinder`) the quotient map
  collapses exactly the subcomplex `collSub = X × ∂I ∪ {x₀} × I`;
* `suspCW`: the resulting CW structure; `Susp x₀` is Hausdorff, compactly generated and weak
  Hausdorff (`t2Space_susp`, …); its only `0`-cell is the collapsed point `Susp.pt`
  (`suspCellZeroUnique`, `closedCell_suspPtCell`), and its `(a+1)`-cells are the products
  `int(I) × e` for the nonbasepoint `a`-cells `e` of `X` (`suspCellSuccEquiv`,
  `openCell_susp_succ`, `closedCell_susp_succ`).
-/

open Topology Set Metric unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

open Topology.RelCWComplex StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

section Model

variable {X : Type u} [TopologicalSpace X]

/-- The collapsed set `(∂I × X) ∪ (I × {x₀})` of `I × X`. -/
def InColl (x₀ : X) (p : I × X) : Prop := (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = x₀

/-- The collapse relation on the CGWH product `k(I × X)`. -/
def suspRel (x₀ : X) (p q : KSpace (I × X)) : Prop :=
  InColl x₀ (show I × X from p) ∧ InColl x₀ (show I × X from q)

/-- **The reduced suspension** `Σ X = (I ×_k X)/((∂I × X) ∪ (I × {x₀}))`. -/
def Susp (x₀ : X) : Type u := Quot (suspRel x₀)

instance (x₀ : X) : TopologicalSpace (Susp x₀) :=
  inferInstanceAs (TopologicalSpace (Quot (suspRel x₀)))

/-- The quotient map `k(I × X) → Σ X`. -/
def Susp.mk (x₀ : X) (p : KSpace (I × X)) : Susp x₀ := Quot.mk _ p

/-- The basepoint of `Σ X`, the collapsed point. -/
def Susp.pt (x₀ : X) : Susp x₀ := Susp.mk x₀ (show KSpace (I × X) from (0, x₀))

lemma Susp.continuous_mk (x₀ : X) : Continuous (Susp.mk x₀) := continuous_quot_mk

lemma Susp.isQuotientMap_mk (x₀ : X) : IsQuotientMap (Susp.mk x₀) := isQuotientMap_quot_mk

lemma Susp.mk_eq_pt {x₀ : X} {p : KSpace (I × X)} (hp : InColl x₀ (show I × X from p)) :
    Susp.mk x₀ p = Susp.pt x₀ :=
  Quot.sound ⟨hp, Or.inl (Or.inl rfl)⟩

/-- The suspension of a based map `f : (X, x₀) → (X', x₀')`, `[t, x] ↦ [t, f x]`. -/
def Susp.map {X' : Type u} [TopologicalSpace X'] {x₀ : X} {x₀' : X'} (f : C(X, X'))
    (hf : f x₀ = x₀') : C(Susp x₀, Susp x₀') where
  toFun := Quot.lift (fun p => Susp.mk x₀' (ProperModelDerivedPullback.kMap1 (ContinuousMap.prodMap
      (ContinuousMap.id I) f) p)) (by
    rintro p q ⟨hp, hq⟩
    refine Quot.sound ⟨?_, ?_⟩
    · rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr ((congrArg f h).trans hf)
    · rcases hq with h | h
      · exact Or.inl h
      · exact Or.inr ((congrArg f h).trans hf))
  continuous_toFun := continuous_quot_lift _
    ((Susp.continuous_mk x₀').comp (ProperModelDerivedPullback.continuous_kMap1 _))

lemma Susp.map_mk {X' : Type u} [TopologicalSpace X'] {x₀ : X} {x₀' : X'} (f : C(X, X'))
    (hf : f x₀ = x₀') (t : I) (x : X) :
    Susp.map f hf (Susp.mk x₀ (show KSpace (I × X) from (t, x))) =
      Susp.mk x₀' (show KSpace (I × X') from (t, f x)) := rfl

lemma Susp.map_pt {X' : Type u} [TopologicalSpace X'] {x₀ : X} {x₀' : X'} (f : C(X, X'))
    (hf : f x₀ = x₀') : Susp.map f hf (Susp.pt x₀) = Susp.pt x₀' := by
  change Susp.mk x₀' (show KSpace (I × X') from (0, f x₀)) = _
  rw [hf]
  rfl

lemma Susp.mk_surjective (x₀ : X) : Function.Surjective (Susp.mk x₀) :=
  Quot.mk_surjective

end Model

/-! ### The cylinder and the collapsed subcomplex -/

section CW

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (x₀ : X) (c₀ : cell (univ : Set X) 0) (hc₀ : closedCell 0 c₀ = {x₀})

/-- The product-cell cylinder `X × I`. -/
abbrev Cyl (X : Type u) [TopologicalSpace X] : Set (X × I) := (univ : Set X) ×ˢ (univ : Set I)

include hc₀ in
lemma openCell_c₀ : openCell (C := (univ : Set X)) 0 c₀ = {x₀} := by
  rw [openCell_zero_eq_singleton]
  rw [closedCell_zero_eq_singleton] at hc₀
  exact hc₀

/-- **The collapsed subcomplex** `(X × ∂I) ∪ ({x₀} × I)` of the cylinder, spanned by the cells
`e × {0}`, `e × {1}` and `c₀ × e'`. -/
def collSub : CWComplex.Subcomplex (Cyl X) :=
  prodSubcomplex (univ : Set X) (fun e k => k.isSome ∨ e = ⟨0, c₀⟩)
    {p | InColl x₀ (p.2, p.1)}
    (fun ⟨x, t⟩ => by
      simp only [mem_ofPred_eq, InColl]
      constructor
      · rintro (ht | hx)
        · obtain ⟨e, hx⟩ := (mem_complex_iff (A := (univ : Set X)) x).1 (mem_univ x)
          rcases ht with rfl | rfl
          · exact ⟨e, some false, Or.inl rfl, hx, rfl⟩
          · exact ⟨e, some true, Or.inl rfl, hx, rfl⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_kindSet ▸ mem_univ t)
          refine ⟨⟨0, c₀⟩, k, Or.inr rfl, ?_, hk⟩
          rw [openCell_c₀ x₀ c₀ hc₀]
          exact hx
      · rintro ⟨e, k, hR, hx, ht⟩
        rcases hR with hk | rfl
        · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hk
          left
          cases b
          · exact Or.inl ht
          · exact Or.inr ht
        · right
          rw [openCell_c₀ x₀ c₀ hc₀] at hx
          exact hx)
    (by
      rintro e k (hk | rfl) ⟨x, t⟩ ⟨hx, ht⟩
      · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hk
        left
        cases b
        · exact Or.inl ht
        · exact Or.inr ht
      · right
        rw [hc₀] at hx
        exact hx)

lemma mem_collSub_iff (p : X × I) :
    p ∈ (collSub x₀ c₀ hc₀ : Set (X × I)) ↔ InColl x₀ (p.2, p.1) := Iff.rfl

lemma collSub_I (n : ℕ) :
    (collSub x₀ c₀ hc₀).I n = {c | (kind c).isSome ∨ base c = ⟨0, c₀⟩} := rfl

lemma collSub_nonempty : ((collSub x₀ c₀ hc₀ : Set (X × I))).Nonempty :=
  ⟨(x₀, 0), Or.inr rfl⟩

instance uCG_cyl : UCompactlyGeneratedSpace.{u} (Cyl X) :=
  uCompactlyGeneratedSpace_complex (C := Cyl X)

/-- The homeomorphism `X × I ≃ₜ k(I × X)` (the cylinder is compactly generated). -/
def cylHomeo : (Cyl X) ≃ₜ KSpace (I × X) where
  toFun c := (show I × X from (c.1.2, c.1.1))
  invFun p := ⟨((show I × X from p).2, (show I × X from p).1), mem_univ _, mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toKSpace _ (continuous_swap.comp continuous_subtype_val)
  continuous_invFun := (continuous_swap.comp (continuous_ofKSpace (I × X))).subtype_mk _

/-- The quotient map from the cylinder, `(x, t) ↦ [t, x]`. -/
def suspMap : Cyl X → Susp x₀ := fun c => Susp.mk x₀ (cylHomeo c)

lemma suspMap_apply (c : Cyl X) :
    suspMap x₀ c = Susp.mk x₀ (show KSpace (I × X) from (c.1.2, c.1.1)) := rfl

/-- **The suspension is the collapse of `collSub`.** -/
theorem isCollapse_suspMap : IsCollapse (collSub x₀ c₀ hc₀) (suspMap x₀) where
  isQuotientMap := (Susp.isQuotientMap_mk x₀).comp cylHomeo.isQuotientMap
  eq_iff y z := by
    constructor
    · intro h
      have h' := Quot.eqvGen_exact h
      clear h
      suffices ∀ p q, Relation.EqvGen (suspRel x₀) p q → p = q ∨
          (InColl x₀ (show I × X from p) ∧ InColl x₀ (show I × X from q)) by
        rcases this _ _ h' with h | ⟨h1, h2⟩
        · left
          exact cylHomeo.injective h
        · exact Or.inr ⟨h1, h2⟩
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
      · exact Quot.sound ⟨h1, h2⟩

lemma pt_suspMap : pt (suspMap x₀) (collSub_nonempty x₀ c₀ hc₀) = Susp.pt x₀ := by
  have h := map_eq_pt (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
    (a := ⟨(x₀, 0), mem_univ _, mem_univ _⟩) (Or.inr rfl)
  exact h.symm

/-- **The CW structure on the reduced suspension**: the cylinder cells outside `collSub`, and the
collapsed point as the new `0`-cell. -/
@[instance_reducible]
def suspCW : CWComplex (univ : Set (Susp x₀)) :=
  cwComplex (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)

include c₀ hc₀ in
/-- **The reduced suspension is Hausdorff.** -/
theorem t2Space_susp : T2Space (Susp x₀) := StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse.t2Space (isCollapse_suspMap x₀ c₀ hc₀)

/-! ### The cells -/

/-- The new `0`-cell, the collapsed point. -/
def suspPtCell : letI := suspCW x₀ c₀ hc₀; cell (univ : Set (Susp x₀)) 0 :=
  Sum.inr ⟨⟨rfl⟩⟩

theorem closedCell_suspPtCell :
    letI := suspCW x₀ c₀ hc₀
    closedCell (C := (univ : Set (Susp x₀))) 0 (suspPtCell x₀ c₀ hc₀) = {Susp.pt x₀} := by
  rw [← pt_suspMap x₀ c₀ hc₀]
  exact closedCell_inr (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)

/-- **The collapsed point is the only `0`-cell.** -/
@[instance_reducible]
def suspCellZeroUnique : letI := suspCW x₀ c₀ hc₀; Unique (cell (univ : Set (Susp x₀)) 0) where
  default := suspPtCell x₀ c₀ hc₀
  uniq c := by
    rcases c with ⟨c, hc⟩ | ⟨⟨h⟩⟩
    · exfalso
      apply hc
      rcases c with ⟨j, b⟩ | e
      · exact Or.inl rfl
      · exact PEmpty.elim e
    · rfl

/-- The old cells of dimension `a + 1` outside the collapsed subcomplex are the edge cells over
the nonbasepoint `a`-cells. -/
def oldCellSuccEquiv (a : ℕ) :
    {c : cell (Cyl X) (a + 1) // c ∉ (collSub x₀ c₀ hc₀).I (a + 1)} ≃
      {j : cell (univ : Set X) a // (⟨a, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩} where
  toFun c := match c with
    | ⟨.inl (j, b), hc⟩ => absurd (Or.inl rfl) hc
    | ⟨.inr j, hc⟩ => ⟨j, fun h => hc (Or.inr h)⟩
  invFun j := ⟨.inr j.1, by
    rintro (h | h)
    · exact absurd h (by simp [kind])
    · exact j.2 h⟩
  left_inv c := by
    rcases c with ⟨⟨j, b⟩ | j, hc⟩
    · exact absurd (Or.inl rfl) hc
    · rfl
  right_inv j := rfl

/-- **The `(a+1)`-cells of `Σ X` are indexed by the nonbasepoint `a`-cells of `X`.** -/
def suspCellSuccEquiv (a : ℕ) :
    letI := suspCW x₀ c₀ hc₀
    cell (univ : Set (Susp x₀)) (a + 1) ≃
      {j : cell (univ : Set X) a // (⟨a, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩} :=
  haveI : IsEmpty (ULift.{u} (PLift (a + 1 = 0))) := ⟨fun h => Nat.succ_ne_zero a h.down.down⟩
  (Equiv.sumEmpty _ _).trans (oldCellSuccEquiv x₀ c₀ hc₀ a)

/-- The suspended cell of a nonbasepoint `a`-cell `e` of `X`. -/
def suspCell {a : ℕ}
    (j : {j : cell (univ : Set X) a // (⟨a, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩}) :
    letI := suspCW x₀ c₀ hc₀; cell (univ : Set (Susp x₀)) (a + 1) :=
  (suspCellSuccEquiv x₀ c₀ hc₀ a).symm j

/-- **The open `(a+1)`-cell over `e` is `int(I) × e`.** -/
theorem openCell_susp_succ {a : ℕ}
    (j : {j : cell (univ : Set X) a // (⟨a, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩}) :
    letI := suspCW x₀ c₀ hc₀
    openCell (C := (univ : Set (Susp x₀))) (a + 1) (suspCell x₀ c₀ hc₀ j) =
      (fun p : I × X => Susp.mk x₀ p) '' (openI ×ˢ openCell (C := (univ : Set X)) a j.1) := by
  letI := suspCW x₀ c₀ hc₀
  have h := openCell_inl (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
    ((oldCellSuccEquiv x₀ c₀ hc₀ a).symm j)
  change openCell (C := (univ : Set (Susp x₀))) (a + 1)
    (Sum.inl ((oldCellSuccEquiv x₀ c₀ hc₀ a).symm j)) = _
  refine h.trans ?_
  change suspMap x₀ '' (Subtype.val ⁻¹' openCell (C := Cyl X) (a + 1) (Sum.inr j.1)) = _
  rw [openCell_prod_inr]
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c.1.2, c.1.1), ⟨hc.2, hc.1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.2, p.1), mem_univ _, mem_univ _⟩, ⟨hp.2, hp.1⟩, rfl⟩

/-- **The closed `(a+1)`-cell over `e` is `I × ē`.** -/
theorem closedCell_susp_succ {a : ℕ}
    (j : {j : cell (univ : Set X) a // (⟨a, j⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨0, c₀⟩}) :
    letI := suspCW x₀ c₀ hc₀
    closedCell (C := (univ : Set (Susp x₀))) (a + 1) (suspCell x₀ c₀ hc₀ j) =
      (fun p : I × X => Susp.mk x₀ p) '' (univ ×ˢ closedCell (C := (univ : Set X)) a j.1) := by
  letI := suspCW x₀ c₀ hc₀
  have h := closedCell_inl (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
    ((oldCellSuccEquiv x₀ c₀ hc₀ a).symm j)
  change closedCell (C := (univ : Set (Susp x₀))) (a + 1)
    (Sum.inl ((oldCellSuccEquiv x₀ c₀ hc₀ a).symm j)) = _
  refine h.trans ?_
  change suspMap x₀ '' (Subtype.val ⁻¹' closedCell (C := Cyl X) (a + 1) (Sum.inr j.1)) = _
  rw [closedCell_prod_inr]
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c.1.2, c.1.1), ⟨hc.2, hc.1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.2, p.1), mem_univ _, mem_univ _⟩, ⟨hp.2, hp.1⟩, rfl⟩

end CW

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp
