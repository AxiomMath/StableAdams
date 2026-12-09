module

public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.PathPullbackHypercover
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Base change of relative `P`-hypercoverings

Let `D` have finite limits and `P` be stable under base change.

* **`isRelPHyper_of_isPullback`**: relative `P`-hypercoverings are stable under base change along
  any map of simplicial objects. The relative matching map of the base change is a base change of
  the relative matching map, since `cosk_k` and evaluation preserve pullbacks.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open StableAdams.EtaleHomotopyType.HomRestriction

namespace StableAdams.EtaleHomotopyType

namespace PathPullback

variable {D : Type u} [Category.{v} D] [HasFiniteLimits D]

attribute [local instance] SimplicialObject.Truncated.hasPointwiseRightKanExtension_of_hasFiniteLimits

lemma Mmap_comp {U V W : SimplicialObject D} (u : U ⟶ V) (v : V ⟶ W) (k : ℕ) :
    Mmap (u ≫ v) k = Mmap u k ≫ Mmap v k := by
  change ((SimplicialObject.cosk k).map (u ≫ v)).app _ = _
  rw [Functor.map_comp]
  rfl

/-! ### Base change -/

section base

variable {W B W' B' : SimplicialObject D} {w : W ⟶ B} {w' : W' ⟶ B'} {β : B' ⟶ B} {β' : W' ⟶ W}
  (sq : IsPullback β' w' w β)

include sq in
lemma isPullback_app (x : SimplexCategoryᵒᵖ) :
    IsPullback (β'.app x) (w'.app x) (w.app x) (β.app x) :=
  sq.map ((evaluation SimplexCategoryᵒᵖ D).obj x)

include sq in
lemma isPullback_Mmap (k : ℕ) : IsPullback (Mmap β' k) (Mmap w' k) (Mmap w k) (Mmap β k) := by
  have : PreservesLimitsOfSize.{0, 0} (SimplicialObject.Truncated.cosk (C := D) k) :=
    (SimplicialObject.coskAdj (C := D) k).rightAdjoint_preservesLimits
  have : PreservesLimitsOfShape WalkingCospan (SimplicialObject.truncation (C := D) k) :=
    inferInstanceAs (PreservesLimitsOfShape _ ((Functor.whiskeringLeft _ _ _).obj _))
  exact sq.map (SimplicialObject.cosk k ⋙ (evaluation SimplexCategoryᵒᵖ D).obj (op ⦋k + 1⦌))

variable (β β' w w') (k : ℕ)

/-- The comparison `relObj w' ⟶ relObj w`. -/
def relBaseG (hc : β' ≫ w = w' ≫ β) : relObj w' k ⟶ relObj w k :=
  pullback.lift (pullback.fst _ _ ≫ β.app _) (pullback.snd _ _ ≫ Mmap β' k) (by
    have hM : Mmap β' k ≫ Mmap w k = Mmap w' k ≫ Mmap β k := by
      rw [← Mmap_comp, ← Mmap_comp, hc]
    simp only [Category.assoc]
    rw [unit_naturality β k, ← Category.assoc, pullback.condition, Category.assoc, hM])

include sq in
theorem isPullback_relBase :
    IsPullback (β'.app (op ⦋k + 1⦌)) (relMatch w' k) (relMatch w k) (relBaseG w w' β β' k sq.w) := by
  have hE := isPullback_app sq (op ⦋k + 1⦌)
  have hM := isPullback_Mmap sq k
  have hsq : β'.app (op ⦋k + 1⦌) ≫ relMatch w k = relMatch w' k ≫ relBaseG w w' β β' k sq.w := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, relMatch_fst, Category.assoc, relBaseG, pullback.lift_fst,
        relMatch_fst_assoc]
      exact hE.w
    · rw [Category.assoc, relMatch_snd, Category.assoc, relBaseG, pullback.lift_snd,
        relMatch_snd_assoc, unit_naturality]
  have cond : ∀ s : PullbackCone (relMatch w k) (relBaseG w w' β β' k sq.w),
      s.fst ≫ w.app _ = (s.snd ≫ pullback.fst _ _) ≫ β.app _ := fun s => by
    have h := congrArg (· ≫ pullback.fst _ _) s.condition
    simp only [Category.assoc, relMatch_fst, relBaseG, pullback.lift_fst] at h
    exact h.trans (Category.assoc _ _ _).symm
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hsq) (PullbackCone.IsLimit.mk hsq
    (fun s => hE.lift s.fst (s.snd ≫ pullback.fst _ _) (cond s)) ?_ ?_ ?_)
  · intro s
    exact hE.lift_fst _ _ _
  · intro s
    have e1 := hE.lift_fst s.fst (s.snd ≫ pullback.fst _ _) (cond s)
    have e2 := hE.lift_snd s.fst (s.snd ≫ pullback.fst _ _) (cond s)
    generalize hE.lift s.fst (s.snd ≫ pullback.fst _ _) (cond s) = l at e1 e2 ⊢
    change l ≫ relMatch w' k = s.snd
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, relMatch_fst, e2]
    · rw [Category.assoc, relMatch_snd]
      refine hM.hom_ext ?_ ?_
      · rw [Category.assoc, ← unit_naturality, ← Category.assoc, e1]
        have h := congrArg (· ≫ pullback.snd _ _) s.condition
        simp only [Category.assoc, relMatch_snd, relBaseG, pullback.lift_snd] at h
        rw [h, Category.assoc]
      · rw [Category.assoc, ← unit_naturality, ← Category.assoc, e2, Category.assoc,
          Category.assoc, pullback.condition]
  · intro s m h₁ h₂
    have e1 := hE.lift_fst s.fst (s.snd ≫ pullback.fst _ _) (cond s)
    have e2 := hE.lift_snd s.fst (s.snd ≫ pullback.fst _ _) (cond s)
    generalize hE.lift s.fst (s.snd ≫ pullback.fst _ _) (cond s) = l at e1 e2 ⊢
    refine hE.hom_ext ?_ ?_
    · rw [e1]
      exact h₁
    · rw [e2, ← h₂, Category.assoc, relMatch_fst]

variable {β β' w w'} (P : MorphismProperty D) [P.IsStableUnderBaseChange]

include sq in
/-- **Base changes of relative `P`-hypercoverings are relative `P`-hypercoverings.** -/
theorem isRelPHyper_of_isPullback (hw : IsRelPHyper w P) : IsRelPHyper w' P := by
  refine ⟨?_, fun k => ?_⟩
  · exact MorphismProperty.of_isPullback (isPullback_app sq (op ⦋0⦌)) hw.1
  · exact MorphismProperty.of_isPullback (isPullback_relBase w w' β β' sq k) (hw.2 k)

end base

end PathPullback

end StableAdams.EtaleHomotopyType
