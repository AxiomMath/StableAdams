module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LaxConeSection
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LocalizedDiagram
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PushforwardComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sum diagram as a functor to `Cat` and its localization maps

* `pushCat : Fin_* ⥤ Cat`, `⟨n⟩ ↦ P⟨n⟩` with the pushforwards (strictly functorial by `push_id`, `push_comp`);
* `ellNat : N ∘ pushCat ⟶ Y_W`, the localization maps `ℓ : N P⟨n⟩ → L(P⟨n⟩, W)` (natural by
  `ell_natural`).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet MorphismProperty

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

variable (C) in
/-- **The sum diagram as a functor to `Cat`.** -/
def pushCat : CoCart.FinS.{max u v} ⥤ Cat.{v, max u v} where
  obj X := Cat.of (SObj C (ULift.down X).n)
  map f := (push f.down.1 f.down.2).toCatHom
  map_id X := Cat.Hom.ext (push_id (C := C) (n := (ULift.down X).n))
  map_comp f g := Cat.Hom.ext (push_comp f.down.1 f.down.2 g.down.1 g.down.2 (by rw [f.down.2, g.down.2]))

variable (W : MorphismProperty C) [W.IsMultiplicative] (hiso : MorphismProperty.isomorphisms C ≤ W)
  (htensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))

/-- **The localization maps** `N P⟨n⟩ → L(P⟨n⟩, W)`, natural in `Fin_*`. -/
def ellNat : NF (pushCat C) ⟶ Ydiag.{v, u} W hiso htensor where
  app X := ell (WSD (n := (ULift.down X).n) W)
  naturality _ _ f := ell_natural (push f.down.1 f.down.2) (push_rel W hiso htensor f.down.1 f.down.2)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
