module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.Tactic.Continuity
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Basic

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2), file `StacksDraft/CategoryTheory/Sites/Hypercovering/CechOfCovering.lean`. -/

/-!
# Powers of formal coproducts and coskeletality of the Čech object

## Main results

* `powerUniqueIso`, with `powerUniqueIso_hom` and `isIso_powerπ`: the `α`-fold power of a formal
  coproduct for a one-element index type `α` is that formal coproduct, the isomorphism being the
  projection `FormalCoproduct.powerπ`.
* `cech_isCoskeletal`: the Čech object `FormalCoproduct.cech` of any formal coproduct of objects
  over `X` is `0`-coskeletal. Its degree-`n` term is the `(n + 1)`-fold power of the formal
  coproduct, and a morphism `V ⟶ A.cech` is determined by its composite `V_0 ⟶ A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe w v u

namespace Stacks.CategoryTheory.Hypercovering

section Truncated

private lemma trunc0_eq (x y : SimplexCategory.Truncated 0) : x = y := by
  apply ObjectProperty.FullSubcategory.ext
  rw [← SimplexCategory.mk_len x.obj, ← SimplexCategory.mk_len y.obj,
    Nat.le_zero.mp x.2, Nat.le_zero.mp y.2]

private instance : Subsingleton (SimplexCategory.Truncated 0) := ⟨trunc0_eq⟩

/-- The unique object of the zero-truncated simplex category. -/
private def zeroObj : SimplexCategory.Truncated 0 := ⟨SimplexCategory.mk 0, by simp⟩

private instance (x y : SimplexCategory.Truncated 0) : Subsingleton (x.1 ⟶ y.1) := ⟨by
  intro f g
  apply SimplexCategory.Hom.ext
  ext k
  have hy : y.1.len = 0 := by have := y.2; omega
  have hf := (f.toOrderHom k).isLt
  have hg := (g.toOrderHom k).isLt
  omega⟩

private instance (x y : SimplexCategory.Truncated 0) : Subsingleton (x ⟶ y) := ⟨by
  intro f g
  apply ObjectProperty.hom_ext
  exact Subsingleton.elim _ _⟩

end Truncated

section Power

variable {D : Type u} [Category.{v} D]

/-- The `α`-fold power of a formal coproduct, for a one-element index type `α`, is the formal
coproduct itself: its index type `α → A.I` is `A.I`, and its component at `i` is a product of
one copy of `A.obj (i default)`. -/
noncomputable def powerUniqueIso (A : FormalCoproduct.{w} D) (α : Type) [Unique α]
    [HasProductsOfShape α D] : A.power α ≅ A :=
  FormalCoproduct.isoOfComponents (Equiv.funUnique α A.I) fun i ↦ productUniqueIso (A.obj ∘ i)

/-- The isomorphism `powerUniqueIso` is the projection `FormalCoproduct.powerπ` of the unique
index. -/
theorem powerUniqueIso_hom (A : FormalCoproduct.{w} D) (α : Type) [Unique α]
    [HasProductsOfShape α D] :
    (powerUniqueIso A α).hom = A.powerπ (default : α) := by
  apply FormalCoproduct.hom_ext rfl
  intro i
  simp [powerUniqueIso]

/-- The projection of the `α`-fold power of a formal coproduct onto the unique index of a
one-element index type `α` is an isomorphism. -/
instance isIso_powerπ (A : FormalCoproduct.{w} D) (α : Type) [Unique α]
    [HasProductsOfShape α D] (a : α) : IsIso (A.powerπ a) := by
  obtain rfl : a = default := Subsingleton.elim _ _
  rw [← powerUniqueIso_hom A α]
  infer_instance

end Power

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

section Singleton

/-- A natural transformation whose postcomposition is bijective on morphisms out of every functor
exhibits its source as a right Kan extension. -/
private lemma isRightKanExtension_of_bijective {A B D : Type*}
    [Category A] [Category B] [Category D] (L : A ⥤ B) (F : A ⥤ D)
    (F' : B ⥤ D) (α : L ⋙ F' ⟶ F)
    (hα : ∀ G : B ⥤ D,
      Function.Bijective (fun φ : G ⟶ F' ↦ Functor.whiskerLeft L φ ≫ α)) :
    F'.IsRightKanExtension α where
  nonempty_isUniversal := ⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk ((Equiv.ofBijective _ (hα E.left)).symm E.hom)
      ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom))
    fun E φ ↦ CostructuredArrow.hom_ext _ _ <| (hα E.left).injective <|
      (CostructuredArrow.w φ).trans
        ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom).symm⟩

/-- The Čech object of a formal coproduct of objects over `X` is `0`-coskeletal: a morphism into
it is the same datum as a morphism of its degree-zero term, because its degree-`n` term is the
`(n + 1)`-fold power of the formal coproduct. -/
theorem cech_isCoskeletal {X : C}
    (A : FormalCoproduct.{w} (Over X))
    [HasFiniteProducts (Over X)] :
    A.cech.IsCoskeletal 0 := by
  let : HasFiniteLimits (FormalCoproduct.{w} (Over X)) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  let K := A.cech
  let π : ∀ n : ℕ, Fin (n + 1) → (K.obj (op ⦋n⦌) ⟶ A) :=
    fun _ i ↦ A.powerπ i
  have hU : ∀ n : ℕ, IsLimit (Fan.mk (K.obj (op ⦋n⦌)) (π n)) := by
    intro n
    simpa [K, π, FormalCoproduct.cech, FormalCoproduct.powerFan] using
      (A.isLimitPowerFan (Fin (n + 1)))
  have hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      K.map φ.op ≫ π n i = π m (φ.toOrderHom i) := by
    intro n m φ i
    dsimp [π, K]
    simp
  have hbij (V : SimplicialObject (FormalCoproduct.{w} (Over X))) :
      Function.Bijective (fun g : V ⟶ K ↦ g.app (op ⦋0⦌) ≫ π 0 0) :=
    SimplicialObject.bijective_app_zero_comp_π π hU hπ V
  change K.IsCoskeletal 0
  rw [SimplicialObject.isCoskeletal_iff]
  let L := (SimplexCategory.Truncated.inclusion 0).op
  let α : L ⋙ K ⟶ L ⋙ K := 𝟙 _
  have : IsIso (π 0 0) := by
    dsimp [π]
    exact isIso_powerπ A (Fin 1) 0
  have hα (V : SimplicialObject (FormalCoproduct.{w} (Over X))) :
      Function.Bijective (fun g : V ⟶ K ↦ Functor.whiskerLeft L g ≫ α) := by
    constructor
    · intro g h hEq
      apply (hbij V).injective
      have h0 := congrArg (fun η ↦ η.app (op zeroObj)) hEq
      simpa [L, α, zeroObj] using congrArg (fun q ↦ q ≫ π 0 0) h0
    · intro η
      let x := η.app (op zeroObj) ≫ π 0 0
      let p := (hbij V).surjective x
      let g := p.choose
      have hg : g.app (op ⦋0⦌) ≫ π 0 0 = η.app (op zeroObj) ≫ π 0 0 := by
        change p.choose.app (op ⦋0⦌) ≫ π 0 0 = x
        exact p.choose_spec
      have hg0 : g.app (op ⦋0⦌) = η.app (op zeroObj) := (cancel_mono (π 0 0)).1 hg
      refine ⟨g, ?_⟩
      apply NatTrans.ext
      funext z
      have hz : z = op zeroObj := Subsingleton.elim _ _
      subst z
      simpa [L, α, zeroObj] using hg0
  have := isRightKanExtension_of_bijective L (L ⋙ K) K α hα
  exact inferInstance

end Singleton

end Stacks.CategoryTheory.Hypercovering

end
