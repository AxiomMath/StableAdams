module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.Presentable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Countable symmetric spectra are `μ`-presentable for every uncountable regular `μ`

Ingredients (generic where possible):
* `under_colimit_cases`: every simplex of a colimit of pointed simplicial sets is the basepoint
  or comes from a stage;
* countability of smash products and Day products of countable symmetric sequences
  (pointwise left Kan extension colimit over countably many indices);
* `functor_isCardinalPresentable`: a functor on a small category with `< κ` arrows whose values
  are `κ`-presentable is `κ`-presentable (bounding countably many stages);
* `mod_isCardinalPresentable`: a module whose underlying object and its free action source are
  `κ`-presentable is `κ`-presentable.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial Cardinal

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor MonoidalCategory.ExternalProduct

/-! ### Simplices of colimits of pointed simplicial sets -/

section colim

variable {J : Type} [SmallCategory J] {F : J ⥤ PointedSSet.{0}} {c : Cocone F} (hc : IsColimit c)

/-- The subcomplex of simplices that are the basepoint or come from a stage. -/
def stageSub : c.pt.right.Subcomplex where
  obj n := {x | x = c.pt.point n ∨ ∃ (j : J) (y : (F.obj j).right.obj n),
    (c.ι.app j).right.app n y = x}
  map f := by
    rintro x (rfl | ⟨j, y, rfl⟩)
    · exact Or.inl (c.pt.map_point f)
    · exact Or.inr ⟨j, (F.obj j).right.map f y, NatTrans.naturality_apply _ _ _⟩

include hc in
/-- Every simplex of a colimit of pointed simplicial sets is the basepoint or comes from a
stage. -/
theorem under_colimit_cases (n : SimplexCategoryᵒᵖ) (x : c.pt.right.obj n) :
    x = c.pt.point n ∨ ∃ (j : J) (y : (F.obj j).right.obj n), (c.ι.app j).right.app n y = x := by
  let S := stageSub (c := c)
  have h0 : SSet.Subcomplex.range c.pt.hom ≤ S := by
    rintro m _ ⟨a, rfl⟩
    exact Or.inl (PointedSSet.hom_app c.pt m a)
  have hj : ∀ j, SSet.Subcomplex.range (c.ι.app j).right ≤ S := by
    rintro j m _ ⟨y, rfl⟩
    exact Or.inr ⟨j, y, rfl⟩
  let P : PointedSSet.{0} := Under.mk (SSet.Subcomplex.lift c.pt.hom h0)
  let leg (j : J) : F.obj j ⟶ P := Under.homMk (SSet.Subcomplex.lift (c.ι.app j).right (hj j))
    (by
      rw [← cancel_mono S.ι]
      change (F.obj j).hom ≫ (c.ι.app j).right = c.pt.hom
      exact Under.w (c.ι.app j))
  let c' : Cocone F :=
    { pt := P
      ι :=
        { app := leg
          naturality j j' g := by
            apply Under.UnderMorphism.ext
            rw [← cancel_mono S.ι]
            change (F.map g).right ≫ (c.ι.app j').right = (c.ι.app j).right ≫ 𝟙 _
            rw [← Under.comp_right, c.w g, Category.comp_id] } }
  let incl : P ⟶ c.pt := Under.homMk S.ι rfl
  have hr : hc.desc c' ≫ incl = 𝟙 c.pt := hc.hom_ext fun j => by
    rw [← Category.assoc, hc.fac, Category.comp_id]
    apply Under.UnderMorphism.ext
    rfl
  have hx : (hc.desc c' ≫ incl).right.app n x = x := by rw [hr]; rfl
  rw [← hx]
  exact ((hc.desc c').right.app n x).2

end colim

/-! ### Countable pointed simplicial sets -/

/-- A pointed simplicial set with countably many simplices in each degree. -/
def PCount (X : PointedSSet.{0}) : Prop := ∀ n : SimplexCategoryᵒᵖ, Countable (X.right.obj n)

theorem PCount.of_colimit {J : Type} [SmallCategory J] [Countable J] {F : J ⥤ PointedSSet.{0}}
    {c : Cocone F} (hc : IsColimit c) (h : ∀ j, PCount (F.obj j)) : PCount c.pt := by
  intro n
  have hcov : (Set.univ : Set (c.pt.right.obj n)) ⊆ {c.pt.point n} ∪
      ⋃ j, Set.range ((c.ι.app j).right.app n) := by
    intro x _
    rcases under_colimit_cases hc n x with hx | ⟨j, y, hy⟩
    · exact Or.inl hx
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, y, hy⟩)
  have : (Set.univ : Set (c.pt.right.obj n)).Countable := by
    refine Set.Countable.mono hcov (Set.Countable.union (Set.countable_singleton _) ?_)
    exact Set.countable_iUnion fun j => by
      have := h j n
      exact Set.countable_range _
  exact Set.countable_univ_iff.1 this

theorem PCount.smash {X Y : PointedSSet.{0}} (hX : PCount X) (hY : PCount Y) :
    PCount (X ⊗ Y) := by
  intro n
  have := hX n
  have := hY n
  exact Function.Surjective.countable (f := fun p : X.right.obj n × Y.right.obj n =>
    PointedSSet.smashMk p.1 p.2) fun z => by
      obtain ⟨p, rfl⟩ := PointedSSet.smashMk_surjective z
      exact ⟨p, rfl⟩

theorem PCount.of_finite (X : PointedSSet.{0}) [PFin X] : PCount X := fun _ => inferInstance

/-! ### Countability of the finite-bijection indexing -/

instance : Countable FiniteBijection :=
  Function.Injective.countable (f := FiniteBijection.len) fun a b h => FiniteBijection.ext h

instance (a b : FiniteBijection) : Finite (a ⟶ b) :=
  Finite.of_injective (fun f : a ⟶ b => (f.toEquiv : Fin a.len ≃ Fin b.len))
    fun f g h => FiniteBijection.Hom.ext h

instance (m : FiniteBijection) : Countable (CostructuredArrow (tensor FiniteBijection) m) :=
  Function.Injective.countable (f := fun X : CostructuredArrow (tensor FiniteBijection) m =>
    (⟨X.left, X.hom⟩ : Σ p : FiniteBijection × FiniteBijection, (tensor FiniteBijection).obj p ⟶ m))
    fun X Y h => by
      obtain ⟨l, ⟨⟨⟩⟩, f⟩ := X
      obtain ⟨l', ⟨⟨⟩⟩, f'⟩ := Y
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases eq_of_heq h
      rfl

/-- Symmetric sequences with countably many simplices in every level and degree. -/
def SeqCount (X : SymmetricSequence.{0}) : Prop := ∀ b : FiniteBijection, PCount (X.functor.obj b)

open LawfulDayConvolutionMonoidalCategoryStruct in
theorem SeqCount.tensor {X Y : SymmetricSequence.{0}} (hX : SeqCount X) (hY : SeqCount Y) :
    SeqCount (X ⊗ Y) := fun m =>
  PCount.of_colimit (isPointwiseLeftKanExtensionConvolutionExtensionUnit X Y m)
    (fun j => (hX j.left.1).smash (hY j.left.2))

theorem sphere_seqCount : SeqCount SymmetricSequence.sphere := by
  intro b n
  have : Countable (PointedSSet.circle.right.obj n) :=
    PCount.of_finite PointedSSet.circle n
  change Countable ((PointedSSet.circle.smashPow (Fin b.len)).right.obj n)
  have hcov : (Set.univ : Set ((PointedSSet.circle.smashPow (Fin b.len)).right.obj n)) ⊆
      {(PointedSSet.circle.smashPow (Fin b.len)).point n} ∪
        Set.range (fun g : Fin b.len → PointedSSet.circle.right.obj n =>
          PointedSSet.smashPowMk g) := by
    intro z _
    induction z using PointedSSet.smashPowMk_induction with
    | point => exact Or.inl rfl
    | mk g => exact Or.inr ⟨g, rfl⟩
  exact Set.countable_univ_iff.1
    (Set.Countable.mono hcov ((Set.countable_singleton _).union (Set.countable_range _)))

/-! ### Presentability -/

section pres

variable (μ : Cardinal.{0}) [Fact μ.IsRegular] (hμ : ℵ₀ < μ)

include hμ in
theorem pcount_isCardinalPresentable (X : PointedSSet.{0}) (hX : PCount X) :
    IsCardinalPresentable X μ := by
  have : IsCardinalPresentable (Δ[0] : SSet.{0}) μ := KanFill.stdSimplex_isCardinalPresentable μ _
  have : IsCardinalPresentable X.right μ := by
    refine KanFill.isCardinalPresentable_of_size_lt hμ X.right (lt_of_le_of_lt ?_ hμ)
    have : ∀ k : ℕ, Countable (X.right _⦋k⦌) := fun k => hX _
    exact Cardinal.mk_le_aleph0
  exact under_isCardinalPresentable μ X

end pres

end StableAdams.SectionedFibrationClassification.SymSp
