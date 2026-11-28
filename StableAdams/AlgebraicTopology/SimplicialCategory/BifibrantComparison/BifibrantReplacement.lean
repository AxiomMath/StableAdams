module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeWeakRetraction
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.BifibrantReplacement
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bifibrant replacement induces Dwyer–Kan equivalences of hammock categories

For a model category `M` with the chosen
functorial factorizations `F₁`, `F₂` of the stipulated simplicial model data (`SimplicialModelFunctionComplex.Q`,
`SimplicialModelFunctionComplex.R`) and the full inclusion `I : M_cf ⥤ M` (weak maps of `M_cf`
are those of `M`):

* `hammock_dk_of_zigzags`: a relative `Hc : M ⥤ M_cf` with weak natural maps `Q ⟶ Hc ⋙ I` and
  `Q|_{M_cf} ⟶ I ⋙ Hc` and the inclusion `I` induce Dwyer–Kan equivalences of the hammock
  simplicial categories `H(M_cf)`, `H(M)` (`MappingComplexComponents.HammockDK`: weak equivalences
  on every mapping simplicial set and equivalences of component categories). The zigzags
  `I Hc ← Q → 1_M` (via `qNat`) and `Hc I ← Q|_{M_cf} → 1` (via `qcfNat`) are applied through
  `hammock_relative_weak_retraction_equivalence`.
* `hammock_bifibrant_replacement_reduction_RQ`: the case of the prescribed replacement `C = R Q`
  (`SimplicialModelFunctionComplex.CrepCf`), with the natural maps `jQNat`, `jcfNat`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HammockRed

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.HammockDK

variable {M : Type u} [Category.{v} M] [ModelCategory M]

variable (M) in
/-- The weak maps of `M_cf`: those of `M`. -/
abbrev Wcf : MorphismProperty (Mcf M) := (weakEquivalences M).inverseImage (cfProperty M).ι

/-- The inclusion `I : M_cf ⥤ M` is relative. -/
lemma rel_ι : Wcf M ≤ (weakEquivalences M).inverseImage (cfProperty M).ι := le_rfl

variable (F₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))

lemma rel_Q : weakEquivalences M ≤ (weakEquivalences M).inverseImage (Q F₁) := by
  intro A B f hf
  have : WeakEquivalence f := (weakEquivalence_iff f).2 hf
  exact (weakEquivalence_iff _).1 (weakEquivalence_Q_map F₁ f)

lemma rel_Qcf : Wcf M ≤ (Wcf M).inverseImage (QcfFunctor F₁) := by
  intro A B f hf
  have : WeakEquivalence f.hom := (weakEquivalence_iff _).2 hf
  exact (weakEquivalence_iff _).1 (weakEquivalence_Q_map F₁ f.hom)

lemma rel_id_M : weakEquivalences M ≤ (weakEquivalences M).inverseImage (𝟭 M) := fun _ _ _ h => h

lemma rel_id_cf : Wcf M ≤ (Wcf M).inverseImage (𝟭 (Mcf M)) := fun _ _ _ h => h

/-- **Generic reduction**: any relative `Hc : M ⥤ M_cf` with weak natural maps
`Q ⟶ Hc ⋙ I` and `Q|_{M_cf} ⟶ I ⋙ Hc` gives Dwyer–Kan equivalences `H(I)`, `H(Hc)`. -/
theorem hammock_dk_of_zigzags (Hc : M ⥤ Mcf M)
    (hHc : weakEquivalences M ≤ (Wcf M).inverseImage Hc)
    (α : Q F₁ ⟶ Hc ⋙ (cfProperty M).ι) (hα : ∀ A, WeakEquivalence (α.app A))
    (β : QcfFunctor F₁ ⟶ (cfProperty M).ι ⋙ Hc) (hβ : ∀ A, WeakEquivalence (β.app A).hom) :
    (∀ X Y : Mcf M, SSetW.IsWeakEquivalence (homMap (cfProperty M).ι rel_ι X Y)) ∧
    (∀ X Y : M, SSetW.IsWeakEquivalence (homMap Hc hHc X Y)) ∧
    (pi0H (cfProperty M).ι rel_ι).IsEquivalence ∧ (pi0H Hc hHc).IsEquivalence := by
  have relIH : Wcf M ≤ (Wcf M).inverseImage ((cfProperty M).ι ⋙ Hc) :=
    fun _ _ f hf => hHc _ hf
  have relHI : weakEquivalences M ≤ (weakEquivalences M).inverseImage (Hc ⋙ (cfProperty M).ι) :=
    fun _ _ f hf => hHc f hf
  -- `H I ← Q|_{M_cf} → 1`
  have h₁ : Zig (Wcf M) ((cfProperty M).ι ⋙ Hc) (𝟭 (Mcf M)) := by
    refine Relation.EqvGen.trans _ (QcfFunctor F₁) _ (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ ⟨rel_Qcf F₁, relIH, β, fun A => ?_⟩))
      (Relation.EqvGen.rel _ _ ⟨rel_Qcf F₁, rel_id_cf, qcfNat F₁, fun A => ?_⟩)
    · exact (weakEquivalence_iff _).1 (hβ A)
    · exact (weakEquivalence_iff _).1 (weakEquivalence_qcfNat_app F₁ A)
  -- `I H ← Q → 1_M`
  have h₂ : Zig (weakEquivalences M) (Hc ⋙ (cfProperty M).ι) (𝟭 M) := by
    refine Relation.EqvGen.trans _ (Q F₁) _ (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ ⟨rel_Q F₁, relHI, α, fun A => ?_⟩))
      (Relation.EqvGen.rel _ _ ⟨rel_Q F₁, rel_id_M, qNat F₁, fun A => ?_⟩)
    · exact (weakEquivalence_iff _).1 (hα A)
    · exact (weakEquivalence_iff _).1 (weakEquivalence_qNat_app F₁ A)
  exact hammock_relative_weak_retraction_equivalence (cfProperty M).ι rel_ι Hc hHc h₁ h₂

section Prescribed

variable (F₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))

lemma rel_Crep : weakEquivalences M ≤ (Wcf M).inverseImage (CrepCf F₁ F₂) := by
  intro A B f hf
  have : WeakEquivalence f := (weakEquivalence_iff f).2 hf
  exact (weakEquivalence_iff _).1 (weakEquivalence_CrepCf_map F₁ F₂ f)

/-- **Bifibrant replacement induces Dwyer–Kan equivalences of hammock categories, prescribed replacement `C = R Q`.** -/
theorem hammock_bifibrant_replacement_reduction_RQ :
    (∀ X Y : Mcf M, SSetW.IsWeakEquivalence (homMap (cfProperty M).ι rel_ι X Y)) ∧
    (∀ X Y : M, SSetW.IsWeakEquivalence (homMap (CrepCf F₁ F₂) (rel_Crep F₁ F₂) X Y)) ∧
    (pi0H (cfProperty M).ι rel_ι).IsEquivalence ∧
    (pi0H (CrepCf F₁ F₂) (rel_Crep F₁ F₂)).IsEquivalence :=
  hammock_dk_of_zigzags F₁ _ (rel_Crep F₁ F₂) (jQNat F₁ F₂)
    (fun A => weakEquivalence_jQNat_app F₁ F₂ A) (jcfNat F₁ F₂)
    (fun A => weakEquivalence_jcfNat_app F₁ F₂ A)

end Prescribed

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HammockRed
