module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Continuity
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Cech nerve of a surjection of sets is a trivial Kan fibration
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace StableAdams.AlgebraicPermutativeCategories

variable {A B : Type u} (f : A → B)

/-- The Cech nerve of a map of sets: `n`-simplices are `(n+1)`-tuples with equal images. -/
def cechSSet : SSet.{u} where
  obj n := {a : Fin (n.unop.len + 1) → A // ∀ i j, f (a i) = f (a j)}
  map α := ↾fun a => ⟨a.1 ∘ α.unop.toOrderHom, fun _ _ => a.2 _ _⟩

/-- The constant simplicial set on `B`. -/
abbrev constSSet (B : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj B

/-- The augmentation of the Cech nerve to the constant simplicial set. -/
def cechAug : cechSSet f ⟶ constSSet B where
  app n := ↾fun a => f (a.1 0)
  naturality m n α := by
    ext a
    exact (a.2 _ _)

lemma const_app_eq {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ constSSet B) (m : SimplexCategoryᵒᵖ)
    (τ : (Δ[n] : SSet.{u}).obj m) :
    b.app m τ = b.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 _)) := by
  have h : τ = (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv τ).op
      (stdSimplex.objEquiv.symm (𝟙 _)) := by
    rw [stdSimplex.map_apply]
    simp
  rw [h, NatTrans.naturality_apply]
  rfl

/-- The vertex `i` of `∂Δ[n+1]`. -/
def boundaryVertex {k : ℕ} (i : Fin (k + 2)) : (∂Δ[k + 1] : SSet.{u}).obj (op ⦋0⦌) :=
  ⟨stdSimplex.const (k + 1) i _, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨if i = 0 then 1 else 0, ?_⟩
    rintro ⟨j, hj⟩
    have hc : (stdSimplex.const (k + 1) i (op ⦋0⦌)) j = i := rfl
    rw [hc] at hj
    split_ifs at hj with h
    · exact absurd (hj.symm.trans h) (by simp)
    · exact h hj⟩

/-- The augmentation of the Cech
nerve of a surjection is a trivial Kan fibration, i.e. has the right lifting property with
respect to all boundary inclusions `∂Δ[n] ⟶ Δ[n]`. -/
theorem cechAug_trivialFibration (hf : Function.Surjective f) :
    modelCategoryQuillen.I.rlp (cechAug f) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  have hb := const_app_eq b
  obtain _ | k := n
  · obtain ⟨a₀, ha₀⟩ := hf (b.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
    let x : (cechSSet f).obj (op ⦋0⦌) := ⟨fun _ => a₀, fun _ _ => rfl⟩
    exact ⟨⟨{ l := yonedaEquiv.symm x
              fac_left := by ext
              fac_right := by
                ext m τ
                show f a₀ = b.app m τ
                rw [hb]
                exact ha₀ }⟩⟩
  · let a : Fin (k + 2) → A := fun i => (t.app (op ⦋0⦌) (boundaryVertex i)).1 0
    have hfa : ∀ i, f (a i) = b.app (op ⦋k + 1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) := by
      intro i
      have := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) (boundaryVertex i)
      simp only [comp_app] at this
      exact this.trans (hb _ _)
    let x : (cechSSet f).obj (op ⦋k + 1⦌) := ⟨a, fun i j => (hfa i).trans (hfa j).symm⟩
    refine ⟨⟨{ l := yonedaEquiv.symm x, fac_left := ?_, fac_right := ?_ }⟩⟩
    · refine NatTrans.ext (funext fun m => ?_)
      ext ⟨σ, hσ⟩
      apply Subtype.ext
      funext j
      let g : ⦋0⦌ ⟶ m.unop := SimplexCategory.const _ _ j
      have hv : (∂Δ[k + 1] : SSet.{u}).map g.op ⟨σ, hσ⟩ =
          boundaryVertex (stdSimplex.asOrderHom σ j) := by
        apply Subtype.ext
        apply stdSimplex.objEquiv.injective
        ext : 3
        rfl
      have := NatTrans.naturality_apply t g.op ⟨σ, hσ⟩
      rw [hv] at this
      exact congrArg (fun z : (cechSSet f).obj (op ⦋0⦌) => z.1 0) this
    · ext m τ
      show f (a _) = b.app m τ
      rw [hb]
      exact hfa _

end StableAdams.AlgebraicPermutativeCategories
