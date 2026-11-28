module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PositiveDiagram
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Proper
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properness of the padded and positive diagrams

Both diagrams `E, D'` are
proper. For `D'`, an injection inserts internal identity columns while fixing the two end columns;
intersections of images are exactly the common selected internal columns together with these
ends. For `E`, only positive selected positions matter. The corresponding image statement
follows from properness of `λ`.

* `mem_img_Bm`, `mem_img_Am`: the images of `B α` and `A α`;
* `isProper_Dp`, `isProper_Ed`.
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

/-! ### Images under `B` -/

lemma mem_img_Bm {a b : SWordCat} (α : a ⟶ b) (p : Fin (Bw b).n) :
    p ∈ img (Bm α) ↔ p.val = 0 ∨ p.val = b.n + 1 ∨
      ∃ h : 0 < p.val ∧ p.val ≤ b.n, (⟨p.val - 1, by omega⟩ : Fin b.n) ∈ img α := by
  have hp := p.isLt; change p.val < b.n + 2 at hp
  simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    have hk := k.isLt; change k.val < a.n + 2 at hk
    change bv α.f k.val = 0 ∨ bv α.f k.val = b.n + 1 ∨ ∃ h : 0 < bv α.f k.val ∧ bv α.f k.val ≤ b.n,
      ∃ k', α.f k' = ⟨bv α.f k.val - 1, _⟩
    by_cases hm : 0 < k.val ∧ k.val ≤ a.n
    · right; right
      have hv := bv_mid α.f k.val hm
      have := (α.f ⟨k.val - 1, by omega⟩).isLt
      refine ⟨by omega, ⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only; omega
    · by_cases h0 : k.val = 0
      · left; rw [h0, bv_zero]
      · right; left; rw [show k.val = a.n + 1 by omega, bv_last]
  · rintro (h | h | ⟨hm, k, hk⟩)
    · exact ⟨⟨0, by change 0 < a.n + 2; omega⟩, Fin.ext (by
        change bv α.f 0 = p.val; rw [h, bv_zero])⟩
    · exact ⟨⟨a.n + 1, by change _ < a.n + 2; omega⟩, Fin.ext (by
        change bv α.f (a.n + 1) = p.val; rw [h, bv_last])⟩
    · refine ⟨⟨k.val + 1, by have := k.isLt; change _ < a.n + 2; omega⟩, Fin.ext ?_⟩
      change bv α.f (k.val + 1) = p.val
      rw [bv_mid _ _ (by have := k.isLt; omega)]
      have := congrArg Fin.val hk; simp only at this
      rw [show (⟨k.val + 1 - 1, _⟩ : Fin a.n) = k from Fin.ext (by simp)]; omega

lemma Bm_injective {a b : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f) :
    Function.Injective (Bm α).f := by
  intro k k' h
  have h := congrArg Fin.val h
  change bv α.f k.val = bv α.f k'.val at h
  have hk := k.isLt; have hk' := k'.isLt
  change k.val < a.n + 2 at hk; change k'.val < a.n + 2 at hk'
  apply Fin.ext
  unfold bv at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> try omega
  · have := hα (Fin.ext (by omega) : α.f ⟨k.val - 1, by omega⟩ = α.f ⟨k'.val - 1, by omega⟩)
    have := congrArg Fin.val this; simp only at this; omega

lemma img_subwordIncl (b : SWordCat) (S : Finset (Fin b.n)) : img (subwordIncl b S) = S := by
  ext p
  have := range_subwordIncl b S
  simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    have : (subwordIncl b S).f k ∈ Set.range (subwordIncl b S).f := ⟨k, rfl⟩
    rw [range_subwordIncl] at this; exact this
  · intro hp
    have : p ∈ Set.range (subwordIncl b S).f := by rw [range_subwordIncl]; exact hp
    exact this

/-- `B` preserves image intersections. -/
lemma img_Bm_inter {a₁ a₂ b : SWordCat} (α₁ : a₁ ⟶ b) (α₂ : a₂ ⟶ b) :
    img (Bm α₁) ∩ img (Bm α₂) = img (Bm (subwordIncl b (img α₁ ∩ img α₂))) := by
  ext p
  rw [Finset.mem_inter, mem_img_Bm, mem_img_Bm, mem_img_Bm, img_subwordIncl]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 | ⟨hm, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    rcases h2 with h2 | h2 | ⟨hm', h2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨hm, Finset.mem_inter.2 ⟨h1, h2⟩⟩)
  · rintro (h | h | ⟨hm, h⟩)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩
    · exact ⟨Or.inr (Or.inr ⟨hm, (Finset.mem_inter.1 h).1⟩),
        Or.inr (Or.inr ⟨hm, (Finset.mem_inter.1 h).2⟩)⟩

/-! ### Images under `A` -/

lemma mem_img_Am {a b : SWordCat} (α : a ⟶ b) (k : Fin (npos b)) :
    k ∈ img (Am α) ↔ emb b k ∈ img α := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨emb a j, Finset.mem_univ _, (emb_Am α j).symm⟩
  · intro h
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 h
    refine Finset.mem_image.2 ?_
    have hpos : a.s e = true := by rw [← α.sign e, he]; exact emb_pos b k
    obtain ⟨j, rfl⟩ := range_incA a e hpos
    refine ⟨j, Finset.mem_univ _, (emb b).injective ?_⟩
    exact (emb_Am α j).trans he

lemma Am_injective {a b : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f) :
    Function.Injective (Am α).f := by
  intro k k' h
  have h1 := congrArg (emb b) h
  exact (emb a).injective (hα ((emb_Am α k).symm.trans (h1.trans (emb_Am α k'))))

/-- `B A` preserves image intersections. -/
lemma img_BAm_inter {a₁ a₂ b : SWordCat} (α₁ : a₁ ⟶ b) (α₂ : a₂ ⟶ b) :
    img (Bm (Am α₁)) ∩ img (Bm (Am α₂)) =
      img (Bm (Am (subwordIncl b (img α₁ ∩ img α₂)))) := by
  ext p
  rw [Finset.mem_inter, mem_img_Bm, mem_img_Bm, mem_img_Bm]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 | ⟨hm, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    rcases h2 with h2 | h2 | ⟨hm', h2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨hm, (mem_img_Am _ _).2 ?_⟩)
    rw [img_subwordIncl]
    exact Finset.mem_inter.2 ⟨(mem_img_Am _ _).1 h1, (mem_img_Am _ _).1 h2⟩
  · rintro (h | h | ⟨hm, h⟩)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩
    · have h' := (mem_img_Am _ _).1 h
      rw [img_subwordIncl] at h'
      exact ⟨Or.inr (Or.inr ⟨hm, (mem_img_Am _ _).2 (Finset.mem_inter.1 h').1⟩),
        Or.inr (Or.inr ⟨hm, (mem_img_Am _ _).2 (Finset.mem_inter.1 h').2⟩)⟩

/-! ### Properness -/

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)

/-- **`D'` is proper.** -/
theorem isProper_Dp : IsProper (Dp W x y) :=
  isProper_comp (SignedWordHammockColimit.WordProper.isProper_A (W := W) (x := x) (y := y)) Bf (fun α hα => Bm_injective α hα)
    (fun α₁ α₂ _ _ => img_Bm_inter α₁ α₂)

/-- **`E` is proper.** -/
theorem isProper_Ed : IsProper (Ed W x y) :=
  isProper_comp (SignedWordHammockColimit.WordProper.isProper_A (W := W) (x := x) (y := y)) (Af ⋙ Bf)
    (fun α hα => Bm_injective _ (Am_injective α hα)) (fun α₁ α₂ _ _ => img_BAm_inter α₁ α₂)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
