module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.WeakEquivalenceClass
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.Iterated
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.SegalFunctor
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LocalizedDiagram
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakZigzag
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.SegalCondition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The presentation for cofibrant symmetric spectra, at every `W_{J_p}`

* `fib1 : SObj C 1 ⥤ C` (the fibre tensor) and `sing1 : C ⥤ SObj C 1` (singleton families) are inverse
  relative equivalences, so **`fibre_jInv`**: `L(fib1) : L(P⟨1⟩) ⟶ L(C, W)` is invertible up to
  `J`-homotopy;
* `isCof_isMonoidal`: cofibrant spectra are closed under the genuine smash and contain the sphere,
  so `CofSp` carries the full monoidal and symmetric subcategory structure of `SymmetricSpectrum`;
* `WCW W`, for a class `W` of the supplied `CofW` kind (`W_Ω`, `W_{J_p}`), restricted to cofibrant
  spectra; it contains the isomorphisms (`WCW_iso`) and is closed under tensor products (`WCW_tensor`,
  Matrix `whiskerLeft/Right_W*_of_cof` through `CofW`);
* **`cofIncl_jInv`**: `L(CofSp, W) ⟶ L(Sp, W)` is invertible up to `J`-homotopy (inverse `L(Q)`), and
  **`spec_fibre_sp_jInv`**: the fibre `L(P⟨1⟩)` of the presentation is identified with `L(Sp, W)`;
* **`spec_isSymMonPresentation`**: the relative nerve `E_W → N(Fin_*)` of the localized sum diagram of
  cofibrant spectra is a symmetric monoidal presentation; **`specJp_isSymMonPresentation`** at
  `W_{J_p}`.
-/

open CategoryTheory MonoidalCategory MorphismProperty Limits

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-! ### The fibre at `⟨1⟩` -/

section Fibre

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]

/-- **The fibre tensor** `SObj C 1 ⥤ C`. -/
def fib1 : SObj C 1 ⥤ C where
  obj A := tensorFam A.X (fibL A.π (0 : Fin 1).succ)
  map φ := φ 0
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Singleton families** `C ⥤ SObj C 1`. -/
def sing1 : C ⥤ SObj C 1 where
  obj X := ⟨1, Fin.succ, fun _ => X⟩
  map {X Y} f := fun i => (sgl (fun _ => X) i).hom ≫ f ≫ (sgl (fun _ => Y) i).inv
  map_id X := by
    funext i
    change (sgl (fun _ => X) i).hom ≫ 𝟙 X ≫ (sgl (fun _ => X) i).inv = 𝟙 _
    simp
  map_comp {X Y Z} f g := by
    funext i
    change (sgl (fun _ => X) i).hom ≫ (f ≫ g) ≫ (sgl (fun _ => Z) i).inv =
      ((sgl (fun _ => X) i).hom ≫ f ≫ (sgl (fun _ => Y) i).inv) ≫
        ((sgl (fun _ => Y) i).hom ≫ g ≫ (sgl (fun _ => Z) i).inv)
    simp

lemma inv_hom_tail {D : Type*} [Category D] {P Q R S : D} (a : P ⟶ Q) (f : Q ⟶ R) (e : S ≅ R) :
    (a ≫ f ≫ e.inv) ≫ e.hom = a ≫ f := by
  simp

/-- `fib1 ⋙ sing1 ⟶ 𝟭`. -/
def fibU : fib1 ⋙ sing1 (C := C) ⟶ 𝟭 _ where
  app A := fin1Sec (P := fun j => tensorFam (fun _ : Fin 1 => fib1.obj A) (fibL (Fin.succ : Fin 1 → Fin 2) j.succ) ⟶
    tensorFam A.X (fibL A.π j.succ)) (sgl (fun _ : Fin 1 => fib1.obj A) 0).hom
  naturality {A B} φ := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change ((sgl (fun _ : Fin 1 => fib1.obj A) 0).hom ≫ φ 0 ≫ (sgl (fun _ : Fin 1 => fib1.obj B) 0).inv) ≫
      (sgl (fun _ : Fin 1 => fib1.obj B) 0).hom = (sgl (fun _ : Fin 1 => fib1.obj A) 0).hom ≫ φ 0
    exact inv_hom_tail _ _ _

/-- `sing1 ⋙ fib1 ⟶ 𝟭`. -/
def fibC : sing1 ⋙ fib1 (C := C) ⟶ 𝟭 _ where
  app X := (sgl (fun _ : Fin 1 => X) 0).hom
  naturality {X Y} f := by
    change ((sgl (fun _ : Fin 1 => X) 0).hom ≫ f ≫ (sgl (fun _ : Fin 1 => Y) 0).inv) ≫
      (sgl (fun _ : Fin 1 => Y) 0).hom = (sgl (fun _ : Fin 1 => X) 0).hom ≫ f
    simp

variable (W : MorphismProperty C) [W.IsMultiplicative] (hiso : MorphismProperty.isomorphisms C ≤ W)

omit [W.IsMultiplicative] in
lemma fib1_rel : WSD W ≤ W.inverseImage (fib1 (C := C)) := fun _ _ _ h => h 0

omit [W.IsMultiplicative] in
include hiso in
lemma fibU_weak (A : SObj C 1) : WSD W ((fibU (C := C)).app A) := fun j => by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact hiso _ (Iso.isIso_hom (sgl (fun _ : Fin 1 => fib1.obj A) 0))

omit [W.IsMultiplicative] in
include hiso in
lemma fibC_weak (X : C) : W ((fibC (C := C)).app X) := hiso _ (Iso.isIso_hom (sgl (fun _ : Fin 1 => X) 0))

include hiso in
lemma sing1_rel : W ≤ (WSD W).inverseImage (sing1 (C := C)) := fun _ _ _ h _ =>
  MorphismProperty.comp_mem W _ _ (hiso _ (Iso.isIso_hom _))
    (MorphismProperty.comp_mem W _ _ h (hiso _ (Iso.isIso_inv _)))

include hiso in
/-- **The fibre at `⟨1⟩` is the localization of `C`**: `L(fib1) : L(P⟨1⟩) ⟶ L(C, W)` is invertible up
to `J`-homotopy. -/
theorem fibre_jInv : JInvPair (LMap (fib1 (C := C)) (fib1_rel W)) :=
  let h := relative_weak_zigzags (fib1 (C := C)) (fib1_rel W) sing1 (sing1_rel W hiso)
    (Relation.EqvGen.rel _ _ ⟨fibU, fibU_weak W hiso⟩) (Relation.EqvGen.rel _ _ ⟨fibC, fibC_weak W hiso⟩)
  ⟨LMap sing1 (sing1_rel W hiso), h.1, h.2.1⟩

end Fibre

/-! ### Cofibrant symmetric spectra -/

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

/-- **Cofibrant spectra form a monoidal property** for the genuine smash. -/
instance isCof_isMonoidal : IsCof.IsMonoidal where
  prop_unit := isCof_unit
  prop_tensor _ _ h₁ h₂ := isCof_tensor h₁ h₂

/-- A weak class on spectra, restricted to cofibrant spectra. -/
def WCW (W : MorphismProperty SymmetricSpectrum) : MorphismProperty CofSp := fun _ _ f => W f.hom

instance WCW_isMultiplicative (W : MorphismProperty SymmetricSpectrum) [W.IsMultiplicative] :
    (WCW W).IsMultiplicative where
  id_mem X := MorphismProperty.id_mem W X.obj
  comp_mem f g hf hg := MorphismProperty.comp_mem W f.hom g.hom hf hg

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

omit [W.IsMultiplicative] in
/-- **Isomorphisms of cofibrant spectra are weak.** -/
lemma WCW_iso : MorphismProperty.isomorphisms CofSp ≤ WCW W := fun _ _ f (hf : IsIso f) => by
  have := hf
  exact CofW.iso (asIso ((ObjectProperty.ι IsCof).map f))

/-- **Weak maps of cofibrant spectra are closed under the genuine smash.** -/
lemma WCW_tensor {X₁ Y₁ X₂ Y₂ : CofSp} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : WCW W f) (hg : WCW W g) :
    WCW W (f ⊗ₘ g) := by
  change W (f.hom ⊗ₘ g.hom)
  rw [MonoidalCategory.tensorHom_def]
  exact MorphismProperty.comp_mem W _ _ (CofW.wr X₂.property f.hom X₁.property Y₁.property hf)
    (CofW.wl Y₁.property g.hom X₂.property Y₂.property hg)

/-- **The localized sum diagram of cofibrant spectra** for `W`. -/
abbrev specY : CoCart.FinS.{1} ⥤ SSet.{1} := Ydiag.{0, 1} (WCW W) (WCW_iso W) (WCW_tensor W)

/-- **The symmetric monoidal presentation of cofibrant spectra** for `W`. -/
theorem spec_isSymMonPresentation : CoCart.IsSymMonPresentation (RelNerve.proj (specY W)) :=
  Ydiag_isSymMonPresentation (WCW W) (WCW_iso W) (WCW_tensor W)

/-- **At every `W_{J_p}`.** -/
theorem specJp_isSymMonPresentation (p : ℕ) : CoCart.IsSymMonPresentation (RelNerve.proj (specY (WJp p))) :=
  spec_isSymMonPresentation (WJp p)

/-- **Its fibre at `⟨1⟩` is the localization of cofibrant spectra.** -/
theorem spec_fibre_jInv : JInvPair (LMap (fib1 (C := CofSp)) (fib1_rel (WCW W))) :=
  fibre_jInv (WCW W) (WCW_iso W)

/-! ### Cofibrant spectra and all spectra -/

/-- **The cofibrant replacement**, landing in cofibrant spectra. -/
def QcF : SymmetricSpectrum ⥤ CofSp := ObjectProperty.lift IsCof Q isCof_Q

omit [CofW W] [W.IsMultiplicative] in
lemma incl_rel : WCW W ≤ W.inverseImage (ObjectProperty.ι IsCof) := fun _ _ _ h => h

lemma QcF_rel : W ≤ (WCW W).inverseImage QcF := fun _ _ f h => Q_weakW f h

/-- `QcF ⋙ ι ⟶ 𝟭`, the replacement map. -/
def qIncl : QcF ⋙ ObjectProperty.ι IsCof ⟶ 𝟭 SymmetricSpectrum where
  app X := cofRepπ.app X
  naturality _ _ f := cofRepπ.naturality f

/-- `ι ⋙ QcF ⟶ 𝟭`, the replacement map of cofibrant spectra. -/
def qCof : ObjectProperty.ι IsCof ⋙ QcF ⟶ 𝟭 CofSp where
  app X := ObjectProperty.homMk (cofRepπ.app X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (cofRepπ.naturality f.hom)

/-- **The inclusion of cofibrant spectra induces an equivalence of the actual localizations**
`L(CofSp, W) ⟶ L(Sp, W)`, inverse up to `J`-homotopy to `L(Q)`. -/
theorem cofIncl_jInv : JInvPair (LMap (ObjectProperty.ι IsCof) (incl_rel W)) :=
  let h := relative_weak_zigzags (ObjectProperty.ι IsCof) (incl_rel W) QcF (QcF_rel W)
    (Relation.EqvGen.rel _ _ ⟨qCof, fun X => q_W W X.obj⟩) (Relation.EqvGen.rel _ _ ⟨qIncl, fun X => q_W W X⟩)
  ⟨LMap QcF (QcF_rel W), h.1, h.2.1⟩

/-- **The fibre at `⟨1⟩` of the presentation is the actual localization `L(Sp, W)`**: the fibre tensor
followed by the inclusion of cofibrant spectra, `L(P⟨1⟩) ⟶ L(CofSp, W) ⟶ L(Sp, W)`, is invertible up
to `J`-homotopy. -/
theorem spec_fibre_sp_jInv :
    JInvPair (LMap (fib1 (C := CofSp)) (fib1_rel (WCW W)) ≫ LMap (ObjectProperty.ι IsCof) (incl_rel W)) :=
  JInvPair.comp (spec_fibre_jInv W) (cofIncl_jInv W)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
