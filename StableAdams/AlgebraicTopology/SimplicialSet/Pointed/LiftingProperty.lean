module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FinitelyPresentable
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Lifting properties of pointed simplicial sets against underlying classes

`PointedSSet = Under Δ[0]` (Tau Ceti model).

* `llp_ptLift_iff`: a based map `g` has the left lifting property against every based map whose
  underlying map lies in `T` iff its underlying map has the left lifting property against `T`
  (unbased lifting problems are re-based at the image of the basepoint).
* `plus_hasLiftingProperty_iff`: `K₊ → L₊` lifts against a based `q` iff `K → L` lifts against
  the underlying map of `q`.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- Based maps whose underlying simplicial map lies in `T`. -/
def ptLift (T : MorphismProperty SSet.{0}) : MorphismProperty PointedSSet.{0} :=
  fun _ _ p => T p.right

/-- **Based versus unbased left lifting.** -/
theorem llp_ptLift_iff (T : MorphismProperty SSet.{0}) {A B : PointedSSet.{0}} (g : A ⟶ B) :
    MorphismProperty.llp (ptLift T) g ↔ MorphismProperty.llp T g.right := by
  constructor
  · intro h X Y p hp
    refine ⟨fun {u v} sq => ?_⟩
    let X' : PointedSSet.{0} := Under.mk (A.hom ≫ u)
    let Y' : PointedSSet.{0} := Under.mk (A.hom ≫ u ≫ p)
    let p' : X' ⟶ Y' := Under.homMk p (by simp [X', Y'])
    let u' : A ⟶ X' := Under.homMk u rfl
    let v' : B ⟶ Y' := Under.homMk v (by
      change B.hom ≫ v = A.hom ≫ u ≫ p
      rw [sq.w, ← Under.w g, Category.assoc])
    have sq' : CommSq u' g p' v' := ⟨Under.UnderMorphism.ext sq.w⟩
    have := h _ (show ptLift T p' from hp)
    exact ⟨⟨{ l := sq'.lift.right
              fac_left := congrArg Under.Hom.right sq'.fac_left
              fac_right := congrArg Under.Hom.right sq'.fac_right }⟩⟩
  · intro h X Y p hp
    refine ⟨fun {u v} sq => ?_⟩
    have := h _ hp
    have sq0 : CommSq u.right g.right p.right v.right := ⟨by
      rw [← Under.comp_right, ← Under.comp_right, sq.w]⟩
    let l : B ⟶ X := Under.homMk sq0.lift (by
      rw [← Under.w g, Category.assoc, sq0.fac_left, Under.w u])
    exact ⟨⟨{ l := l
              fac_left := Under.UnderMorphism.ext sq0.fac_left
              fac_right := Under.UnderMorphism.ext sq0.fac_right }⟩⟩

lemma plus_map_right {K L : SSet.{0}} (j : K ⟶ L) : (plus.map j).right = coprod.map (𝟙 _) j := rfl

/-- The inclusion `K ⟶ K₊`. -/
noncomputable def inrP (K : SSet.{0}) : K ⟶ (plus.obj K).right := coprod.inr

@[reassoc]
lemma inrP_plus_map {K L : SSet.{0}} (j : K ⟶ L) : inrP K ≫ (plus.map j).right = j ≫ inrP L :=
  coprod.inr_map _ _

/-- **Disjoint basepoints and lifting.** -/
theorem plus_hasLiftingProperty_iff {K L : SSet.{0}} (j : K ⟶ L) {X Y : PointedSSet.{0}}
    (q : X ⟶ Y) : HasLiftingProperty (plus.map j) q ↔ HasLiftingProperty j q.right := by
  constructor
  · intro h
    refine ⟨fun {a b} sq => ?_⟩
    let a' : plus.obj K ⟶ X := Under.homMk (coprod.desc X.hom a) (coprod.inl_desc _ _)
    let b' : plus.obj L ⟶ Y := Under.homMk (coprod.desc Y.hom b) (coprod.inl_desc _ _)
    have sq' : CommSq a' (plus.map j) q b' := ⟨by
      apply Under.UnderMorphism.ext
      change coprod.desc X.hom a ≫ q.right = coprod.map (𝟙 _) j ≫ coprod.desc Y.hom b
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc,
          Under.w q]
      · rw [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, sq.w]⟩
    exact ⟨⟨{ l := inrP L ≫ sq'.lift.right
              fac_left := by
                have := congrArg (fun f => inrP K ≫ f.right) sq'.fac_left
                simp only [Under.comp_right, inrP_plus_map_assoc] at this
                rw [this]
                exact coprod.inr_desc _ _
              fac_right := by
                have := congrArg (fun f => inrP L ≫ f.right) sq'.fac_right
                simp only [Under.comp_right] at this
                rw [Category.assoc, this]
                exact coprod.inr_desc _ _ }⟩⟩
  · intro h
    refine ⟨fun {a b} sq => ?_⟩
    have sq0 : CommSq (inrP K ≫ a.right) j q.right (inrP L ≫ b.right) := ⟨by
      have := congrArg (fun f => inrP K ≫ f.right) sq.w
      simp only [Under.comp_right, inrP_plus_map_assoc] at this
      rw [Category.assoc, this]⟩
    let l : plus.obj L ⟶ X := Under.homMk (coprod.desc X.hom sq0.lift) (coprod.inl_desc _ _)
    exact ⟨⟨{ l := l
              fac_left := by
                apply Under.UnderMorphism.ext
                change coprod.map (𝟙 _) j ≫ coprod.desc X.hom sq0.lift = a.right
                apply coprod.hom_ext
                · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc]
                  exact (Under.w a).symm
                · rw [coprod.inr_map_assoc, coprod.inr_desc, sq0.fac_left]; rfl
              fac_right := by
                apply Under.UnderMorphism.ext
                change coprod.desc X.hom sq0.lift ≫ q.right = b.right
                apply coprod.hom_ext
                · rw [coprod.inl_desc_assoc, Under.w q]
                  exact (Under.w b).symm
                · rw [coprod.inr_desc_assoc, sq0.fac_right]; rfl }⟩⟩

end StableAdams.SectionedFibrationClassification.SymSp
