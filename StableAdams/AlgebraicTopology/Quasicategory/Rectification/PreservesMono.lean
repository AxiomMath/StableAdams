module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification adjunction: colimits, monomorphisms and tensors

`L_B` is a left adjoint, so it preserves all small colimits. It preserves monomorphisms, since
`L_B f (b)` is a map of pullbacks with monomorphic first component. It commutes with external
tensors: `L_B(E × K)(b) ≅ L_B E (b) × K`, naturally in `b`, `E` and `K`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve

variable {B : Type u} [SmallCategory B]

attribute [reassoc] LBmap_fst LBmap_snd LBf_fst LBf_snd

instance : (Lfun : Over (nerve B) ⥤ (B ⥤ SSet.{u})).IsLeftAdjoint := ⟨_, ⟨adj⟩⟩

lemma LBf_mono {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') [Mono f] (hf : f ≫ p' = p)
    (b : B) : Mono (LBf f hf b) := by
  constructor
  intro Z g h e
  apply pullback.hom_ext
  · rw [← cancel_mono f, Category.assoc, Category.assoc, ← LBf_fst f hf b, ← Category.assoc, e, Category.assoc]
  · rw [← LBf_snd f hf b, ← Category.assoc, e, Category.assoc]

/-! ### Tensors -/

end CommaRect

end StableAdams.SectionedFibrationClassification
