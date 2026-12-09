module

public import StableAdams.AlgebraicTopology.ModelCategory.Projective
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.PreservesMono
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `L_B E` is projectively cofibrant

`∅ → E` is a monomorphism over `N B`, so `L_B(∅ → E)` is a projective cofibration; `L_B ∅` is initial since
`L_B` preserves colimits.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace ProjModel

open SSet CommaRect

variable {B : Type u} [SmallCategory B]

/-- The empty simplicial set over `N B`. -/
noncomputable abbrev emptyO : Over (nerve B) := Over.mk (initial.to (nerve B))

noncomputable def emptyO_isInitial : IsInitial (emptyO (B := B)) :=
  IsInitial.ofUniqueHom (fun Y => Over.homMk (initial.to Y.left) (initial.hom_ext _ _))
    (fun Y m => Over.OverMorphism.ext (initial.hom_ext _ _))

instance : PreservesColimitsOfShape (Discrete PEmpty.{1}) (Lfun (B := B)) := by
  have := (adj (B := B)).leftAdjoint_preservesColimits.{0, 0}
  infer_instance

/-- `L_B E` as an object of `Proj B`. -/
noncomputable def PL (E : Over (nerve B)) : Proj B := Lfun.obj E

/-- **Every `L_B E` is projectively cofibrant.** -/
theorem Lfun_isCofibrant (E : Over (nerve B)) : IsCofibrant (PL E) := by
  rw [isCofibrant_iff]
  let f₀ : emptyO (B := B) ⟶ E := emptyO_isInitial.to E
  have hf₀ : Mono f₀.left := by
    change Mono (initial.to E.left)
    infer_instance
  have hL : (Ibd (B := B)).rlp.llp (Lfun.map f₀) :=
    Lfun_llp_rlp _ _ (fun g hg => CommaRect.pushouts_le_llp_rlp _ _ (Lfun_BdO g hg)) f₀ (mono_le_BdO f₀)
  have hI : IsInitial (Lfun.obj (emptyO (B := B))) := IsInitial.isInitialObj Lfun _ emptyO_isInitial
  have e : (initial.to (PL E)) = (initialIsoIsInitial hI).hom ≫ Lfun.map f₀ := initial.hom_ext _ _
  rw [HomotopicalAlgebra.cofibration_iff, cofibrations_eq, e]
  exact (Ibd (B := B)).rlp.llp.comp_mem _ _ (llp_of_isIso _ (initialIsoIsInitial hI).hom) hL

end ProjModel

end StableAdams.SectionedFibrationClassification
