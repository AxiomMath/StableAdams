module

public import Mathlib.CategoryTheory.Presentable.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits

@[expose] public section

/-!
# Presentability of pointed simplicial sets and free symmetric spectra

* `under_isCardinalPresentable`: in `Under B`, an object is `κ`-presentable when `B` and its
  underlying object are (generic support; the comparison uses that `Under.forget` preserves
  connected, in particular `κ`-filtered, colimits).
* `plus : SSet ⥤ PointedSSet`, `K ↦ K₊ = Δ[0] ⨿ K` pointed at the left summand.
* For a finitely presentable pointed `K` (e.g. `L₊` for a finite `L`), `F_n K` is a finitely
  presentable symmetric spectrum (the right adjoint `ev_n` preserves all colimits).
-/

universe w v u

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

section Under

variable {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- An object of `Under B` is `κ`-presentable when `B` and the underlying object are. -/
theorem under_isCardinalPresentable {B : C} (X : Under B) [IsCardinalPresentable B κ]
    [IsCardinalPresentable X.right κ] : IsCardinalPresentable X κ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc => ?_
  have := isFiltered_of_isCardinalFiltered J κ
  have := IsFiltered.isConnected J
  have : PreservesColimitsOfShape J (Under.forget B) :=
    inferInstanceAs (PreservesColimitsOfShape J (StructuredArrow.proj B (𝟭 C)))
  have hc' : IsColimit ((Under.forget B).mapCocone c) := isColimitOfPreserves (Under.forget B) hc
  refine ⟨fun g => ?_, fun j f₁ f₂ hf => ?_⟩
  · obtain ⟨j, f0, hf0⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc' g.right
    obtain ⟨f, rfl⟩ : ∃ f : X.right ⟶ (F.obj j).right, f = f0 := ⟨_, rfl⟩
    have hf : f ≫ (c.ι.app j).right = g.right := hf0
    have e : (X.hom ≫ f) ≫ (c.ι.app j).right = (F.obj j).hom ≫ (c.ι.app j).right := by
      rw [Category.assoc, hf, Under.w g, Under.w (c.ι.app j)]; rfl
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc'
      (X.hom ≫ f) (F.obj j).hom e
    have ha' : (X.hom ≫ f) ≫ (F.map a).right = (F.obj j).hom ≫ (F.map a).right := ha
    refine ⟨j', Under.homMk (f ≫ (F.map a).right) ?_, ?_⟩
    · rw [← Category.assoc, ha', Under.w (F.map a)]
    · apply Under.UnderMorphism.ext
      change (f ≫ (F.map a).right) ≫ (c.ι.app j').right = g.right
      rw [Category.assoc, ← Under.comp_right, c.w a]
      exact hf
  · have e : f₁.right ≫ (c.ι.app j).right = f₂.right ≫ (c.ι.app j).right := by
      rw [← Under.comp_right, ← Under.comp_right, hf]
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc' f₁.right f₂.right e
    exact ⟨j', a, Under.UnderMorphism.ext ha⟩

end Under

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `K ↦ K₊`: the disjoint basepoint. -/
noncomputable def plus : SSet.{0} ⥤ PointedSSet.{0} where
  obj K := Under.mk (coprod.inl : Δ[0] ⟶ Δ[0] ⨿ K)
  map f := Under.homMk (coprod.map (𝟙 _) f) (by simp)
  map_id K := by apply Under.UnderMorphism.ext; simp
  map_comp f g := by apply Under.UnderMorphism.ext; simp

lemma plus_obj_right (K : SSet.{0}) : ((plus.obj K).right : SSet.{0}) = (Δ[0] ⨿ K) := rfl

/-- A pointed simplicial set whose underlying simplicial set is finitely presentable is finitely
presentable. -/
theorem pointed_isFinitelyPresentable (X : PointedSSet.{0})
    [IsFinitelyPresentable.{0} X.right] : IsFinitelyPresentable.{0} X :=
  under_isCardinalPresentable _ X

instance (K : SSet.{0}) [IsFinitelyPresentable.{0} K] :
    IsFinitelyPresentable.{0} (Δ[0] ⨿ K : SSet.{0}) := by
  apply +allowSynthFailures isCardinalPresentable_of_isColimit' _ (coprodIsCoprod _ _)
  · exact hasCardinalLT_of_finite _ _ (by rfl)
  · rintro ⟨⟨⟩ | ⟨⟩⟩ <;> dsimp <;> infer_instance

/-- `K₊` is finitely presentable for finitely presentable `K`. -/
instance plus_isFinitelyPresentable (K : SSet.{0}) [IsFinitelyPresentable.{0} K] :
    IsFinitelyPresentable.{0} (plus.obj K) :=
  have : IsFinitelyPresentable.{0} (plus.obj K).right :=
    inferInstanceAs (IsFinitelyPresentable.{0} (Δ[0] ⨿ K : SSet.{0}))
  pointed_isFinitelyPresentable _

/-- Level evaluation of spectra preserves filtered colimits. -/
instance (n : ℕ) : (evSpectrum n).IsCardinalAccessible Cardinal.aleph0.{0} := inferInstance

/-- `F_n K` is finitely presentable for finitely presentable `K`. -/
theorem freeSpectrum_isFinitelyPresentable (n : ℕ) (K : PointedSSet.{0})
    [IsFinitelyPresentable.{0} K] : IsFinitelyPresentable.{0} ((freeSpectrum n).obj K) :=
  (freeSpectrumAdj n).isCardinalPresentable_leftAdjoint_obj _ K

end StableAdams.SectionedFibrationClassification.SymSp
