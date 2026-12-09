module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.TruncatedMatchingObject
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Lifting into truncated coskeleta, and matching maps over a base map

For an `n`-truncated simplicial object `V` of `Sch/X`, a family of maps `l β : T ⟶ V_b` indexed by
`β : [b] ⟶ [m]` (`b ≤ n`) and natural in `β` lifts uniquely to `T ⟶ (cosk_n V)_m` (`liftCosk`,
`liftCosk_π`).

For `f : Y ⟶ X`, an `n`-truncated `V` over `Y`, an `n`-truncated `V'` over `X` and a family of
scheme maps `φ_b : V_b ⟶ V'_b` over `f`, natural in `b`, the induced *matching map over `f`* is
`Mf φ : (cosk_n V)_m ⟶ (cosk_n V')_m` on underlying schemes, with `Mf_π`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace TruncMatching

variable {X : Scheme.{u}} {n : ℕ} (V : SimplicialObject.Truncated (Over X) n)

/-- **Lifting into the truncated coskeleton.** -/
def liftCosk {T : Over X} {m : SimplexCategory}
    (l : ∀ (b : SimplexCategory) (hb : b.len ≤ n), (b ⟶ m) → (T ⟶ tObj V hb))
    (hl : ∀ (b b' : SimplexCategory) (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b')
      (β : b' ⟶ m), l b hb (t ≫ β) = l b' hb' β ≫ tMap V hb hb' t) :
    T ⟶ (coskV V).obj (op m) :=
  limit.lift (StructuredArrow.proj (op m) (SimplexCategory.Truncated.inclusion n).op ⋙ V)
    ⟨T, { app := fun j => (l j.right.unop.obj j.right.unop.property j.hom.unop : T ⟶ V.obj j.right)
          naturality := by
            rintro j j' ⟨⟨⟨⟩⟩, ⟨g⟩, hg⟩
            dsimp at hg ⊢
            rw [Category.id_comp]
            have hβ : j'.hom.unop = g.hom ≫ j.hom.unop := by
              have := congrArg Quiver.Hom.unop hg
              simpa using this
            rw [hβ, hl]
            rfl }⟩ ≫
    ((SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit V (op m)).inv

@[reassoc (attr := simp)]
lemma liftCosk_π {T : Over X} {m : SimplexCategory}
    (l : ∀ (b : SimplexCategory) (hb : b.len ≤ n), (b ⟶ m) → (T ⟶ tObj V hb))
    (hl : ∀ (b b' : SimplexCategory) (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b')
      (β : b' ⟶ m), l b hb (t ≫ β) = l b' hb' β ≫ tMap V hb hb' t)
    {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) :
    liftCosk V l hl ≫ π V hb β = l b hb β := by
  rw [liftCosk, Category.assoc]
  have := (SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit_inv_π V (op m)
    (StructuredArrow.mk (Y := op ⟨b, hb⟩)
      (show op m ⟶ (SimplexCategory.Truncated.inclusion n).op.obj (op ⟨b, hb⟩) from β.op))
  erw [this]
  exact limit.lift_π _ _

end TruncMatching

namespace TruncMatching

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {n : ℕ} {V : SimplicialObject.Truncated (Over Y) n}
  {V' : SimplicialObject.Truncated (Over X) n}
  (φ : ∀ (b : SimplexCategory) (hb : b.len ≤ n), (tObj V hb).left ⟶ (tObj V' hb).left)
  (hφ : ∀ (b : SimplexCategory) (hb : b.len ≤ n), φ b hb ≫ (tObj V' hb).hom = (tObj V hb).hom ≫ f)
  (hnat : ∀ (b b' : SimplexCategory) (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b'),
    (tMap V hb hb' t).left ≫ φ b hb = φ b' hb' ≫ (tMap V' hb hb' t).left)

/-- **The matching map over `f`** on underlying schemes. -/
def Mf (m : SimplexCategory) : ((coskV V).obj (op m)).left ⟶ ((coskV V').obj (op m)).left :=
  (liftCosk V' (T := Over.mk (((coskV V).obj (op m)).hom ≫ f))
    (fun b hb β => Over.homMk ((π V hb β).left ≫ φ b hb) (by
      change ((π V hb β).left ≫ φ b hb) ≫ (tObj V' hb).hom = ((coskV V).obj (op m)).hom ≫ f
      rw [Category.assoc, hφ, ← Category.assoc, Over.w]))
    (fun b b' hb hb' t β => by
      apply Over.OverMorphism.ext
      change (π V hb (t ≫ β)).left ≫ φ b hb = ((π V hb' β).left ≫ φ b' hb') ≫ (tMap V' hb hb' t).left
      rw [π_nat, Over.comp_left, Category.assoc, hnat, Category.assoc])).left

@[reassoc]
lemma Mf_π (m : SimplexCategory) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) :
    Mf f φ hφ hnat m ≫ (π V' hb β).left = (π V hb β).left ≫ φ b hb := by
  rw [Mf, ← Over.comp_left, liftCosk_π]
  rfl

lemma Mf_hom (m : SimplexCategory) :
    Mf f φ hφ hnat m ≫ ((coskV V').obj (op m)).hom = ((coskV V).obj (op m)).hom ≫ f :=
  Over.w (liftCosk V' (T := Over.mk (((coskV V).obj (op m)).hom ≫ f)) _ _)

end TruncMatching

end StableAdams.EtaleHomotopyType
