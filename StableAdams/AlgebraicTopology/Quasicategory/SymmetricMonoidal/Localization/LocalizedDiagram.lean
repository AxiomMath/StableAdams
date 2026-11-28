module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.SegalTransport
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamilyRelative
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMap
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PushforwardComp
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localized strict sum diagram over `Fin_*`

For a symmetric monoidal category `C` with a multiplicative class `W` of maps containing the
isomorphisms and closed under tensor products of maps:

* **`Ydiag W hiso htensor : Fin_* ⥤ SSet`**, `⟨n⟩ ↦ L(SObj C n, WSD W)`, `f ↦ L(push f)`: a strict
  functor, by the strict functoriality of the actual localization (`LocalizedFunctorJHomotopy.LMap_id`, `LMap_comp`)
  and of the pushforwards (`push_id`, `push_comp`);
* `Ydiag_map`: its value on an arrow is literally `L(push f)`;
* **`Ydiag_presentation`**: its relative nerve `E_W = R(Ydiag) → N(Fin_*)` is a symmetric monoidal
  presentation as soon as the Segal maps `(L(push ρ^i))_i : L(P⟨n⟩) ⟶ ∏_i L(P⟨1⟩)` are categorical
  equivalences (`isSymMonPresentation_of_segal`).
-/

open CategoryTheory MonoidalCategory MorphismProperty Limits

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (W : MorphismProperty C) [W.IsMultiplicative] (hiso : MorphismProperty.isomorphisms C ≤ W)
  (htensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))

/-- **The localized strict sum diagram** `⟨n⟩ ↦ L(SObj C n, WSD W)`. -/
def Ydiag : CoCart.FinS.{max u v} ⥤ SSet.{max u v} where
  obj X := LL.{v, u} (WSD (n := (ULift.down X).n) W)
  map {X Y} f := LMap (push f.down.1 f.down.2) (push_rel W hiso htensor f.down.1 f.down.2)
  map_id X := (LMap_congr (push_id (C := C) (n := (ULift.down X).n)) _ _).trans LMap_id
  map_comp {X Y Z} f g :=
    (LMap_congr (push_comp f.down.1 f.down.2 g.down.1 g.down.2 (by rw [f.down.2, g.down.2])) _ _).trans
      (LMap_comp _ _ _ _)

lemma Ydiag_obj (n : ℕ) : (Ydiag W hiso htensor).obj (CoCart.pt n) = LL.{v, u} (WSD (n := n) W) := rfl

lemma Ydiag_map {X Y : CoCart.FinS.{max u v}} (f : X ⟶ Y) :
    (Ydiag W hiso htensor).map f = LMap (push f.down.1 f.down.2) (push_rel W hiso htensor f.down.1 f.down.2) :=
  rfl

instance Ydiag_quasicategory (X : CoCart.FinS.{max u v}) : ((Ydiag W hiso htensor).obj X).Quasicategory :=
  inferInstanceAs (LL.{v, u} (WSD (n := (ULift.down X).n) W)).Quasicategory

/-- **The relative nerve of the localized sum diagram is a symmetric monoidal presentation** as soon
as its Segal maps are categorical equivalences. -/
theorem Ydiag_presentation
    (hS : ∀ n : ℕ, JInv.IsCatEquivJ (Pi.lift fun i : Fin n => (Ydiag W hiso htensor).map (rhoA i))) :
    CoCart.IsSymMonPresentation (RelNerve.proj (Ydiag W hiso htensor)) :=
  isSymMonPresentation_of_segal (Ydiag W hiso htensor) hS

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
