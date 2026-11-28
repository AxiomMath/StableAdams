module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy extension at the end point `1`

The mirror of `homotopy_extension₀`: given `f : L ⟶ E` at time `1` and a homotopy on `A` ending
at `f`, a homotopy below lifts to `ψ : L × Δ[1] ⟶ E` ending at `f` (`homotopy_extension₁`), since
`unionProd A Λ[1, 1]` is anodyne.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {E B L : SSet.{u}} {A : L.Subcomplex}

/-- `Λ[1, 1]` is the vertex `1` of `Δ[1]`. -/
lemma mem_horn₁₁ {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n) :
    s ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n ↔ ∀ k, stdSimplex.asOrderHom s k = 1 := by
  induction n using Opposite.rec with | op n => ?_
  rw [horn, Set.mem_ofPred_eq]
  constructor
  · intro h k
    by_contra hk
    apply h
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have hk0 : stdSimplex.asOrderHom s k = 0 :=
      (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) _ hk
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨k, hk0⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Or.inr rfl
  · intro h hs
    have : (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom s) ∪ {1} := by
      rw [hs]; trivial
    rcases this with ⟨k, hk⟩ | h1
    · exact absurd ((h k).symm.trans hk) (by decide)
    · exact absurd h1 (by decide)

lemma eq_ι₁_of_mem_horn {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : (X ⊗ Δ[1]).obj n)
    (hx : x.2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n) : x = ι₁.app n x.1 := by
  induction n using Opposite.rec with | op n => ?_
  refine Prod.ext rfl ?_
  apply stdSimplex.objEquiv.injective
  ext k
  have := (mem_horn₁₁ x.2).1 hx k
  exact congrArg Fin.val this

open Classical in
/-- The map on `L × Λ[1,1] ∪ A × Δ[1]` given by `f` and `hE`. -/
noncomputable def hepDesc₁ (hE : (A : SSet.{u}) ⊗ Δ[1] ⟶ E) (f : L ⟶ E)
    (h₁ : A.ι ≫ f = ι₁ ≫ hE) : ((A.unionProd Λ[1, 1] : (L ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ E where
  app n := TypeCat.ofHom fun z =>
    if h : z.1.1 ∈ A.obj n then hE.app n (⟨z.1.1, h⟩, z.1.2) else f.app n z.1.1
  naturality n m θ := by
    ext z
    change (if h : (L.map θ z.1.1) ∈ A.obj m then hE.app m (⟨L.map θ z.1.1, h⟩, _) else _) =
      E.map θ (if h : z.1.1 ∈ A.obj n then hE.app n (⟨z.1.1, h⟩, z.1.2) else f.app n z.1.1)
    by_cases hz : z.1.1 ∈ A.obj n
    · have hz' : L.map θ z.1.1 ∈ A.obj m := A.map θ hz
      simp only [dite_eq_left hz', dite_eq_left hz]
      exact ConcreteCategory.congr_hom (hE.naturality θ)
        (show ((A : SSet.{u}) ⊗ Δ[1]).obj n from (⟨z.1.1, hz⟩, z.1.2))
    · simp only [dite_eq_right hz]
      have hs : z.1.2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with h | h
        · exact h
        · exact absurd h hz
      by_cases hz' : L.map θ z.1.1 ∈ A.obj m
      · simp only [dite_eq_left hz']
        have hs' := Λ[1, 1].map θ hs
        have e := eq_ι₁_of_mem_horn (X := (A : SSet.{u}))
          (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) hs'
        change hE.app m (⟨L.map θ z.1.1, hz'⟩, (Δ[1] : SSet.{u}).map θ z.1.2) = _
        rw [e]
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) ⟨L.map θ z.1.1, hz'⟩
        refine this.symm.trans ?_
        exact ConcreteCategory.congr_hom (f.naturality θ) z.1.1
      · simp only [dite_eq_right hz']
        exact ConcreteCategory.congr_hom (f.naturality θ) z.1.1

open Classical in
/-- **Homotopy extension along a Kan fibration.** -/
theorem homotopy_extension₁ (p : E ⟶ B) [Fibration p] (hE : (A : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (f : L ⟶ E) (h₁ : A.ι ≫ f = ι₁ ≫ hE) (hB : L ⊗ Δ[1] ⟶ B) (h₂ : ι₁ ≫ hB = f ≫ p)
    (h₃ : A.ι ▷ _ ≫ hB = hE ≫ p) :
    ∃ ψ : L ⊗ Δ[1] ⟶ E, ι₁ ≫ ψ = f ∧ A.ι ▷ _ ≫ ψ = hE ∧ ψ ≫ p = hB := by
  have hU : anodyneExtensions (A.unionProd Λ[1, 1]).ι :=
    anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι (n := 1) 1)
  have := hU _ (mem_fibrations p)
  have sq : CommSq (hepDesc₁ hE f h₁) (A.unionProd Λ[1, 1]).ι p hB := ⟨by
    ext n z
    change p.app n (if h : z.1.1 ∈ A.obj n then _ else _) = hB.app n z.1
    by_cases hz : z.1.1 ∈ A.obj n
    · rw [dite_eq_left hz]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ n)
        (show ((A : SSet.{u}) ⊗ Δ[1]).obj n from (⟨z.1.1, hz⟩, z.1.2))).symm
    · rw [dite_eq_right hz]
      have hs : z.1.2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with h | h
        · exact h
        · exact absurd h hz
      rw [eq_ι₁_of_mem_horn z.1 hs]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) z.1.1).symm⟩
  have memι₁ : ∀ {n} (l : L.obj n), ι₁.app n l ∈ (A.unionProd Λ[1, 1]).obj n := fun {n} l => by
    induction n using Opposite.rec with | op n => ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((mem_horn₁₁ _).2 fun k => rfl))
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · ext n l
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, memι₁ l⟩
    refine this.trans ?_
    change (if h : l ∈ A.obj n then _ else _) = _
    split_ifs with h
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) ⟨l, h⟩).symm
    · rfl
  · ext n ⟨a, s⟩
    have hm : (A.ι ▷ Δ[1]).app n (a, s) ∈ (A.unionProd Λ[1, 1]).obj n :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, hm⟩
    refine this.trans ?_
    change (if h : a.1 ∈ A.obj n then _ else _) = _
    rw [dite_eq_left a.2]
    rfl

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
