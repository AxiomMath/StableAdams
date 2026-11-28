module

public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The product cylinder `X ⊗ Δ[1]` and weak invariance under simplicial homotopy

For every simplicial set `X`:
* the endpoint inclusions `ι₀ ι₁ : X ⟶ X ⊗ Δ[1]` are anodyne extensions, hence weak equivalences;
* the projection `fst : X ⊗ Δ[1] ⟶ X` is a weak equivalence;
* `X ⊗ Δ[1]` with `ι₀, ι₁, fst` is a (good) cylinder for the Kan–Quillen weak equivalences
  (`SSetW.weakEquivalences`, geometric realization is a weak homotopy equivalence) and the
  Kan–Quillen cofibrations (monomorphisms);
* for `H : X ⊗ Δ[1] ⟶ Y`, `ι₀ ≫ H` is a weak equivalence iff `ι₁ ≫ H` is; the same holds along
  finite zigzags of such homotopies (`Relation.EqvGen`). No fibrancy is assumed.

Convention: Mathlib's `SSet.ι₀ ι₁ : X ⟶ X ⊗ Δ[1]` and `SSet.Homotopy` (cylinder on the right).
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {X Y : SSet.{u}}

/-! ### Simplices of the horns `Λ[1, i]` -/

lemma hornOneOne_apply {d : ℕ} (s : (Δ[1] : SSet.{u}) _⦋d⦌) (hs : s ∈ (Λ[1, 1]).obj _)
    (k : Fin (d + 1)) : s k = 1 := by
  obtain ⟨j, hj, hjs⟩ := (mem_horn_iff_notMem_range s 1).1 hs
  have hj0 : j = 0 := by revert hj; fin_cases j <;> simp
  subst hj0
  have : s k ≠ 0 := fun h => hjs ⟨k, h⟩
  omega

lemma eq_ι₁_of_mem_hornOneOne {n : SimplexCategoryᵒᵖ} (z : (X ⊗ Δ[1] : SSet.{u}).obj n)
    (hz : z.2 ∈ (Λ[1, 1]).obj n) : z = ι₁.app n z.1 := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨d⟩ := n
  refine Prod.ext rfl (SSet.stdSimplex.ext (n := 1) (d := d) _ _ fun k => ?_)
  rw [hornOneOne_apply z.2 hz k]
  rfl

lemma ι₁_mem_hornOneOne {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (ι₁.app n x).2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨d⟩ := n
  refine (mem_horn_iff_notMem_range _ 1).2 ⟨0, by decide, ?_⟩
  rintro ⟨k, hk⟩
  have : (ι₁.app _ x).2 k = 1 := rfl
  rw [this] at hk
  exact absurd hk (by decide)

/-! ### The endpoints are anodyne -/

/-- `X ⊗ Λ[1, i]` as a subcomplex of `X ⊗ Δ[1]` (the pushout product of `∅ ↪ X` and
`Λ[1, i] ↪ Δ[1]`). -/
abbrev endSub (X : SSet.{u}) (i : Fin 2) : (X ⊗ Δ[1]).Subcomplex :=
  (⊥ : X.Subcomplex).unionProd Λ[1, i]

lemma anodyneExtensions_endSub (X : SSet.{u}) (i : Fin 2) : anodyneExtensions (endSub X i).ι :=
  anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι i)

lemma mem_endSub_iff (i : Fin 2) {n : SimplexCategoryᵒᵖ} (z : (X ⊗ Δ[1] : SSet.{u}).obj n) :
    z ∈ (endSub X i).obj n ↔ z.2 ∈ (Λ[1, i]).obj n := by
  constructor
  · intro h
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact h
    · simp at h
  · intro h
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)

/-- **The endpoint `ι₀ : X ⟶ X ⊗ Δ[1]` is anodyne.** -/
theorem anodyneExtensions_ι₀ (X : SSet.{u}) : anodyneExtensions (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  have hmem : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), ι₀.app n x ∈ (endSub X 0).obj n :=
    fun n x => (mem_endSub_iff 0 _).2 (ι₀_mem_hornOneZero x)
  let l : X ⟶ (endSub X 0 : SSet.{u}) := Subcomplex.lift ι₀ (by
    rintro n _ ⟨x, rfl⟩; exact hmem n x)
  have hl : l ≫ (endSub X 0).ι = ι₀ := rfl
  have : IsIso l := by
    refine ⟨⟨(endSub X 0).ι ≫ fst X Δ[1], rfl, ?_⟩⟩
    ext n ⟨z, hz⟩
    apply Subtype.ext
    exact (eq_ι₀_of_mem_hornOneZero z ((mem_endSub_iff 0 z).1 hz)).symm
  rw [← hl]
  exact MorphismProperty.comp_mem _ _ _ (.of_isIso _) (anodyneExtensions_endSub X 0)

/-- **The endpoint `ι₁ : X ⟶ X ⊗ Δ[1]` is anodyne.** -/
theorem anodyneExtensions_ι₁ (X : SSet.{u}) : anodyneExtensions (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  have hmem : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), ι₁.app n x ∈ (endSub X 1).obj n :=
    fun n x => (mem_endSub_iff 1 _).2 (ι₁_mem_hornOneOne x)
  let l : X ⟶ (endSub X 1 : SSet.{u}) := Subcomplex.lift ι₁ (by
    rintro n _ ⟨x, rfl⟩; exact hmem n x)
  have hl : l ≫ (endSub X 1).ι = ι₁ := rfl
  have : IsIso l := by
    refine ⟨⟨(endSub X 1).ι ≫ fst X Δ[1], rfl, ?_⟩⟩
    ext n ⟨z, hz⟩
    apply Subtype.ext
    exact (eq_ι₁_of_mem_hornOneOne z ((mem_endSub_iff 1 z).1 hz)).symm
  rw [← hl]
  exact MorphismProperty.comp_mem _ _ _ (.of_isIso _) (anodyneExtensions_endSub X 1)

/-! ### Weak equivalences: `SSetW` form -/

theorem isWeakEquivalence_ι₀ (X : SSet.{u}) : SSetW.IsWeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) :=
  anodyneExtensions_le_weakEquivalences _ (anodyneExtensions_ι₀ X)

theorem isWeakEquivalence_ι₁ (X : SSet.{u}) : SSetW.IsWeakEquivalence (ι₁ : X ⟶ X ⊗ Δ[1]) :=
  anodyneExtensions_le_weakEquivalences _ (anodyneExtensions_ι₁ X)

/-- **The projection `X ⊗ Δ[1] ⟶ X` is a weak equivalence.** -/
theorem isWeakEquivalence_fst_stdSimplexOne (X : SSet.{u}) :
    SSetW.IsWeakEquivalence (fst X Δ[1]) :=
  SSetW.IsWeakEquivalence.of_comp_right (isWeakEquivalence_ι₀ X)
    (by rw [ι₀_fst]; exact SSetW.isWeakEquivalence_id X)

/-! ### Weak equivalences: model-category (`WeakEquivalence`) form -/

instance weakEquivalence_ι₀ (X : SSet.{u}) : WeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) :=
  (weakEquivalence_iff _).2 (isWeakEquivalence_ι₀ X)

instance weakEquivalence_ι₁ (X : SSet.{u}) : WeakEquivalence (ι₁ : X ⟶ X ⊗ Δ[1]) :=
  (weakEquivalence_iff _).2 (isWeakEquivalence_ι₁ X)

instance weakEquivalence_fst_stdSimplexOne (X : SSet.{u}) : WeakEquivalence (fst X Δ[1]) :=
  (weakEquivalence_iff _).2 (isWeakEquivalence_fst_stdSimplexOne X)

/-! ### The product cylinder -/

/-- **The product cylinder** `X ⊗ Δ[1]` with endpoints `ι₀, ι₁` and projection `fst`, a cylinder
for the Kan–Quillen weak equivalences. -/
noncomputable def productCylinder (X : SSet.{u}) : Cylinder X where
  I := X ⊗ Δ[1]
  i₀ := ι₀
  i₁ := ι₁
  π := fst X Δ[1]

@[simp] lemma productCylinder_I (X : SSet.{u}) : (productCylinder X).I = X ⊗ Δ[1] := rfl
@[simp] lemma productCylinder_i₀ (X : SSet.{u}) : (productCylinder X).i₀ = ι₀ := rfl
@[simp] lemma productCylinder_i₁ (X : SSet.{u}) : (productCylinder X).i₁ = ι₁ := rfl
@[simp] lemma productCylinder_π (X : SSet.{u}) : (productCylinder X).π = fst X Δ[1] := rfl

/-- The joint endpoint map `X ⨿ X ⟶ X ⊗ Δ[1]` is a monomorphism. -/
instance mono_productCylinder_i (X : SSet.{u}) : Mono (productCylinder X).i := by
  suffices ∀ n, Function.Injective ((productCylinder X).i.app n) by
    have : ∀ n, Mono ((productCylinder X).i.app n) := fun n => (mono_iff_injective _).2 (this n)
    exact NatTrans.mono_of_mono_app _
  intro n
  let G := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  have hc := isColimitOfHasBinaryCoproductOfPreservesColimit G X X
  obtain ⟨hl, hr, hlr⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨hc⟩
  have hinl : ∀ x, (productCylinder X).i.app n ((coprod.inl : X ⟶ X ⨿ X).app n x) =
      ι₀.app n x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (productCylinder X).inl_i n) x
  have hinr : ∀ x, (productCylinder X).i.app n ((coprod.inr : X ⟶ X ⨿ X).app n x) =
      ι₁.app n x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (productCylinder X).inr_i n) x
  have hcover : ∀ a : (X ⨿ X : SSet.{u}).obj n,
      (∃ x, (coprod.inl : X ⟶ X ⨿ X).app n x = a) ∨
        ∃ x, (coprod.inr : X ⟶ X ⨿ X).app n x = a := by
    intro a
    have : a ∈ Set.range (G.map (coprod.inl : X ⟶ X ⨿ X)) ∪
        Set.range (G.map (coprod.inr : X ⟶ X ⨿ X)) := by
      exact (Set.eq_univ_iff_forall.1 (Set.top_eq_univ ▸ hlr.sup_eq_top)) a
    exact this
  have hne : ∀ x y : X.obj n, ι₀.app n x ≠ ι₁.app n y := by
    induction n using Opposite.rec with | op n => ?_
    obtain ⟨d⟩ := n
    intro x y h
    have e0 : (ι₀.app _ x).2 0 = 0 := rfl
    have e1 : (ι₁.app _ y).2 0 = 1 := rfl
    rw [h, e1] at e0
    exact absurd e0 (by decide)
  intro a b hab
  rcases hcover a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hcover b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [hinl, hinl] at hab
    exact congrArg _ (congrArg Prod.fst hab)
  · rw [hinl, hinr] at hab; exact absurd hab (hne x y)
  · rw [hinr, hinl] at hab; exact absurd hab.symm (hne y x)
  · rw [hinr, hinr] at hab
    exact congrArg _ (congrArg Prod.fst hab)

/-- The joint endpoint map is a Kan–Quillen cofibration: the product cylinder is good. -/
instance productCylinder_isGood (X : SSet.{u}) : (productCylinder X).IsGood where
  cofibration_i := cofibration_of_mono _

/-! ### Weak invariance under a product-cylinder homotopy -/

instance : (weakEquivalences SSet.{u}).ContainsIdentities :=
  ⟨fun A => SSetW.isWeakEquivalence_id A⟩

/-- A map `H : X ⊗ Δ[1] ⟶ Y` as a left homotopy for the product cylinder. -/
def leftHomotopyOfHom (H : X ⊗ Δ[1] ⟶ Y) :
    (productCylinder X).LeftHomotopy (ι₀ ≫ H) (ι₁ ≫ H) where
  h := H
  h₀ := rfl
  h₁ := rfl

theorem weakEquivalence_iff_of_homotopy' (H : X ⊗ Δ[1] ⟶ Y) :
    WeakEquivalence (ι₀ ≫ H) ↔ WeakEquivalence (ι₁ ≫ H) :=
  (leftHomotopyOfHom H).weakEquivalence_iff

/-- **Weak invariance**: the endpoints of a simplicial homotopy are simultaneously weak
equivalences. -/
theorem weakEquivalence_iff_of_homotopy (H : X ⊗ Δ[1] ⟶ Y) :
    SSetW.IsWeakEquivalence (ι₀ ≫ H) ↔ SSetW.IsWeakEquivalence (ι₁ ≫ H) := by
  rw [← weakEquivalence_iff, ← weakEquivalence_iff]
  exact weakEquivalence_iff_of_homotopy' H

theorem weakEquivalence_iff_of_homotopy_of_eq (H : X ⊗ Δ[1] ⟶ Y) {f g : X ⟶ Y}
    (hf : ι₀ ≫ H = f) (hg : ι₁ ≫ H = g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  subst hf hg; exact weakEquivalence_iff_of_homotopy H

/-- The same statement for Mathlib's `SSet.Homotopy f g`. -/
theorem SSetHomotopy.isWeakEquivalence_iff {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g :=
  weakEquivalence_iff_of_homotopy_of_eq H.h H.h₀ H.h₁

/-! ### Finite zigzags -/

/-- One elementary product-cylinder homotopy from `f` to `g`. -/
def CylHomotopic (X Y : SSet.{u}) (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g

/-- `f` and `g` are connected by a finite zigzag of product-cylinder homotopies. -/
def ZigzagHomotopic (X Y : SSet.{u}) : (X ⟶ Y) → (X ⟶ Y) → Prop :=
  Relation.EqvGen (CylHomotopic X Y)

lemma CylHomotopic.isWeakEquivalence_iff {f g : X ⟶ Y} (h : CylHomotopic X Y f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  obtain ⟨H, hf, hg⟩ := h
  exact weakEquivalence_iff_of_homotopy_of_eq H hf hg

/-- **Weak invariance along finite zigzags** of product-cylinder homotopies. -/
theorem ZigzagHomotopic.isWeakEquivalence_iff {f g : X ⟶ Y} (h : ZigzagHomotopic X Y f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  induction h with
  | rel _ _ h => exact h.isWeakEquivalence_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Package -/

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
