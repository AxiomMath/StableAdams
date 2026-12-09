module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.SphereShift
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived tensor of symmetric spectra

With `Q = cofRep` and the actual relative smash of symmetric spectra, `dT : (X, Y) ↦ Q X ∧ Q Y`
is the derived tensor, `Q f₁ ⊗ Q f₂` on maps (`dT_map`). `W2` and `W3` are the weak maps of pairs
and of triples, and products of multiplicative morphism properties are multiplicative
(`prodMult`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Simplicial Opposite

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
 StableAdams.SectionedFibrationClassification
  StableAdams.SymmetricMonoidalLocalization.StableMonoid

/-- Weak maps of pairs. -/
abbrev W2 : MorphismProperty (SymmetricSpectrum × SymmetricSpectrum) := WOmega.prod WOmega

/-- Weak maps of triples. -/
abbrev W3 : MorphismProperty (SymmetricSpectrum × SymmetricSpectrum × SymmetricSpectrum) :=
  WOmega.prod (WOmega.prod WOmega)

instance prodMult {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) [W₁.IsMultiplicative]
    [W₂.IsMultiplicative] : (W₁.prod W₂).IsMultiplicative where
  id_mem X := ⟨W₁.id_mem X.1, W₂.id_mem X.2⟩
  comp_mem f g hf hg := ⟨W₁.comp_mem _ _ hf.1 hg.1, W₂.comp_mem _ _ hf.2 hg.2⟩

/-! ### The derived tensor -/

/-- **The derived tensor** `(X, Y) ↦ Q X ∧ Q Y`. -/
def dT : SymmetricSpectrum × SymmetricSpectrum ⥤ SymmetricSpectrum where
  obj X := Q.obj X.1 ⊗ Q.obj X.2
  map f := Q.map f.1 ⊗ₘ Q.map f.2
  map_id X := by
    change Q.map (𝟙 X.1) ⊗ₘ Q.map (𝟙 X.2) = 𝟙 _
    rw [Q.map_id, Q.map_id, MonoidalCategory.id_tensorHom_id]
  map_comp f g := by
    change Q.map (f.1 ≫ g.1) ⊗ₘ Q.map (f.2 ≫ g.2) = (Q.map f.1 ⊗ₘ Q.map f.2) ≫ (Q.map g.1 ⊗ₘ Q.map g.2)
    rw [Q.map_comp, Q.map_comp, MonoidalCategory.tensorHom_comp_tensorHom]

lemma dT_map {X Y : SymmetricSpectrum × SymmetricSpectrum} (f : X ⟶ Y) :
    dT.map f = Q.map f.1 ⊗ₘ Q.map f.2 := rfl

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
