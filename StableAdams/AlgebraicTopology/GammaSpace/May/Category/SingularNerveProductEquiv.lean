module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.ContinuousProductEquiv
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The product equivalence after the singular nerve

The continuous forward transformation `γ : 1 ⇒ JP` gives a pointed simplicial homotopy from the
identity of `B_sing 𝒜(A)` to `B_sing J ∘ B_sing P`, while `B_sing P ∘ B_sing J` is literally the
identity. Hence `B_sing P` is a pointed homotopy equivalence with homotopy inverse `B_sing J`; no
continuous inverse family is used.
-/

open CategoryTheory Simplicial MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset Shuffle

namespace ContArrowFunctor

lemma ext' {A B : ContArrowCat.{u}} {Φ Ψ : ContArrowFunctor A B} (hob : Φ.obMap = Ψ.obMap)
    (hmor : Φ.morMap = Ψ.morMap) : Φ = Ψ := by
  cases Φ; cases Ψ
  dsimp only at hob hmor
  subst hob hmor
  rfl

end ContArrowFunctor

variable {P : PermCat.{u}} {ι : Type*}

variable {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}

section Continuous

variable {P : ContPermCat.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}

variable (P A a₀) in
/-- May's `γ` as a continuous natural transformation `1 ⇒ JP` of continuous internal functors. -/
noncomputable def gammaContNatTrans :
    ContArrowFunctor.ContNatTrans (ContArrowFunctor.id (mayContPermCat P A a₀).toContArrowCat)
      ((restrictionCont P A a₀).comp (sectionCont P A a₀)) where
  app := gammaArr
  continuous_app := gammaArr_continuous_natural.1
  src_app _ := rfl
  tgt_app _ := rfl
  naturality f := gammaArr_continuous_natural.2.2.2 f

variable (P A a₀) in
/-- `PJ = 1` as continuous internal functors. -/
theorem section_comp_restriction :
    (sectionCont P A a₀).comp (restrictionCont P A a₀) = ContArrowFunctor.id _ :=
  ContArrowFunctor.ext' (funext restriction_section_obMap) (funext restriction_section_morMap)

variable (P A a₀) in
/-- **May's product equivalence after the singular nerve**: `B_sing P ∘ B_sing J = 1` literally, and
the continuous forward transformation `γ` gives a simplicial homotopy from the identity of
`B_sing 𝒜(A)` to `B_sing J ∘ B_sing P`. No continuous inverse family is used. -/
theorem mayProduct_singular :
    (sectionCont P A a₀).singNerveMap ≫ (restrictionCont P A a₀).singNerveMap = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (𝟙 (mayContPermCat P A a₀).toContArrowCat.singNerve)
        ((restrictionCont P A a₀).singNerveMap ≫ (sectionCont P A a₀).singNerveMap)) := by
  refine ⟨?_, ?_⟩
  · rw [← ContArrowFunctor.singNerveMap_comp, section_comp_restriction, ContArrowFunctor.singNerveMap_id]
  · have H := (gammaContNatTrans P A a₀).singHomotopy
    rw [ContArrowFunctor.singNerveMap_id, ContArrowFunctor.singNerveMap_comp] at H
    exact ⟨H⟩

end Continuous

end StableAdams.SectionedFibrationClassification
