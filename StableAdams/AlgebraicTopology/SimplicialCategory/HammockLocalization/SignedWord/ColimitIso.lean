module

public import Mathlib.Tactic.Continuity
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.NormalizationSurjective
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Reduction
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ChainDeterminedByWord

@[expose] public section

/-!
# The colimit of the signed-word hammock diagram is the hammock mapping object

The normalization cocone
`A_s = N Z_s(C, W; x, y) ⟶ H(C, W)(x, y)` (`SignedWordHammockColimit.WordNorm.normCocone`) is a colimit cocone of the
word diagram `A : Π ⥤ sSet` (`normCocone_isColimit`), so normalization induces an isomorphism
`colim_{s ∈ Π} A_s ≅ H(C, W)(x, y)` (`colimIso`).

Proof: colimits of simplicial sets are computed degreewise, and a
cocone of types is a colimit iff the induced map from the quotient `ColimitType` is bijective.
It is surjective because every reduced hammock is the normalization of its transpose. For
injectivity every representative `c` is identified in the colimit, by an elementary word map, with
a representative of shorter word as long as its word is not reduced: an identity column is
deleted by the injective word map omitting it, two adjacent columns of equal sign are composed by
the surjective word map merging them; both preserve the normalization. A representative whose word
is reduced is literally the transpose of that reduced word. Hence two representatives with the same
normalization are identified in the colimit.
-/

open CategoryTheory Limits Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColimIso

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordRep
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordReduce

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)
  (n : SimplexCategoryᵒᵖ)

/-- The degree-`n` part of the word diagram. -/
noncomputable abbrev Fn : SWordCat ⥤ Type (max u v) := A W x y ⋙ (evaluation _ _).obj n

lemma Fn_map {a b : SWordCat} (α : a ⟶ b) (c : (Fn W x y n).obj a) :
    (Fn W x y n).map α c = c ⋙ wordMap W α x y := rfl

/-- The normalization maps in degree `n`, as a cocone of types. -/
noncomputable def normTypes : (Fn W x y n).CoconeTypes where
  pt := (hom W x y).obj n
  ι s c := (normMap W s x y).app n c
  ι_naturality {a b} α := by
    funext c
    exact Subtype.ext (norm_word_wordMap α c)

variable {W x y n}

/-- The canonical representative of a reduced hammock: its transpose. -/
noncomputable def R (w : (hom W x y).obj n) : (Fn W x y n).ColimitType :=
  (Fn W x y n).ιColimitType (sw (exists_nw (Q := VChain W n.unop.len) w.1).choose)
    (tr (exists_nw (Q := VChain W n.unop.len) w.1).choose)

lemma normTypes_ι_map {a b : SWordCat} (α : a ⟶ b) (c : (Fn W x y n).obj a) :
    (normTypes W x y n).ι b ((Fn W x y n).map α c) = (normTypes W x y n).ι a c :=
  congrFun ((normTypes W x y n).ι_naturality α) c

/-- **Every representative is identified with the transpose of its normalization.** -/
theorem ι_eq_R : ∀ (N : ℕ) (s : SWordCat) (hs : s.n ≤ N) (c : (Fn W x y n).obj s),
    (Fn W x y n).ιColimitType s c = R ((normTypes W x y n).ι s c) := by
  intro N
  induction N with
  | zero => ?_
  | succ N ih => ?_
  all_goals intro s hs c
  all_goals by_cases hred : RelativeCategoryHammocks.Hammock.IsReduced (word (s := s) c)
  · -- reduced
    have hnorm : ((normTypes W x y n).ι s c).1 = word c := norm_of_isReduced hred
    have hu := (exists_nw (Q := VChain W n.unop.len) ((normTypes W x y n).ι s c).1).choose_spec
    have h := rep_eq_tr c _ (hu.trans (heq_of_eq hnorm))
    exact congrArg (fun z : Σ s : SWord, Fin (n.unop.len + 1) ⥤ Ham W s x y =>
      (Fn W x y n).ιColimitType z.1 z.2) h
  · -- empty word: always reduced
    exfalso
    apply hred
    have : s.n = 0 := by omega
    rw [RelativeCategoryHammocks.Hammock.isReduced_iff]
    have key : ∀ {a b a' b' : VChain W n.unop.len} (ha : a = a') (hb : b = b') (r : Path a b),
        HasRedex (r.cast ha hb) → HasRedex r := by
      intro a b a' b' ha hb r hr; subst ha hb; exact hr
    intro hr
    have hr' := key _ _ _ hr
    have : ∀ (d : ℕ) (hd : 0 + d ≤ s.n), d = 0 → ¬ HasRedex (pf c 0 d hd) := by
      rintro d hd rfl h; simp [pf, HasRedex] at h
    exact this s.n _ (by omega) hr'
  · have hnorm : ((normTypes W x y n).ι s c).1 = word c := norm_of_isReduced hred
    have hu := (exists_nw (Q := VChain W n.unop.len) ((normTypes W x y n).ι s c).1).choose_spec
    have h := rep_eq_tr c _ (hu.trans (heq_of_eq hnorm))
    exact congrArg (fun z : Σ s : SWord, Fin (n.unop.len + 1) ⥤ Ham W s x y =>
      (Fn W x y n).ιColimitType z.1 z.2) h
  · rcases hasRedex_word c hred with ⟨q, hq, hid⟩ | ⟨q, hq, hsame⟩
    · -- delete an identity column
      have e := delete_eq c q hq hid
      have h1 : (Fn W x y n).ιColimitType s c =
          (Fn W x y n).ιColimitType _ (tr (delNW c q hq hid)) := by
        rw [← (Fn W x y n).ιColimitType_map (delMap c q hq hid) (tr (delNW c q hq hid))]
        exact congrArg _ e.symm
      have h2 : (normTypes W x y n).ι s c = (normTypes W x y n).ι _ (tr (delNW c q hq hid)) := by
        rw [← normTypes_ι_map (delMap c q hq hid) (tr (delNW c q hq hid))]
        exact congrArg _ e.symm
      rw [h1, h2]
      exact ih _ (by change s.n - 1 ≤ N; omega) _
    · -- merge two adjacent columns of equal sign
      have h1 := ((Fn W x y n).ιColimitType_map (mergeMap s q hq hsame) c).symm
      have h2 := (normTypes_ι_map (mergeMap s q hq hsame) c).symm
      rw [h1, h2]
      exact ih _ (by have := mergeWord_n s q hq; omega) _

theorem desc_bijective :
    Function.Bijective ((Fn W x y n).descColimitType (normTypes W x y n)) := by
  constructor
  · intro t₁ t₂ h
    obtain ⟨s₁, c₁, rfl⟩ := (Fn W x y n).ιColimitType_jointly_surjective t₁
    obtain ⟨s₂, c₂, rfl⟩ := (Fn W x y n).ιColimitType_jointly_surjective t₂
    change (normTypes W x y n).ι s₁ c₁ = (normTypes W x y n).ι s₂ c₂ at h
    rw [ι_eq_R s₁.n s₁ le_rfl c₁, ι_eq_R s₂.n s₂ le_rfl c₂, h]
  · intro w
    obtain ⟨s, c, hc⟩ := normMap_surjective n w
    exact ⟨(Fn W x y n).ιColimitType s c, hc⟩

variable (W x y)

/-- **The normalization cocone is a colimit**: `colim_{s ∈ Π} A_s ≅ H(C, W)(x, y)`. -/
noncomputable def normCocone_isColimit : IsColimit (normCocone W x y) :=
  evaluationJointlyReflectsColimits _ fun n =>
    Nonempty.some ((Types.isColimit_iff_coconeTypesIsColimit _).2 ⟨desc_bijective (n := n)⟩)

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColimIso
