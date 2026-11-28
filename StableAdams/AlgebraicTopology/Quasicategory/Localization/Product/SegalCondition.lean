module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.Iterated
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LocalizedDiagram
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakZigzag
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakTransformationCoherence
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.SegalFunctor
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.RightIteratedTensor
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.SphereShiftSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localization of finite products, in product form, and the Segal condition

For a relative category `(A, V)` (`A : Type (max u v)`, `V` multiplicative):

* `WPiG V n`, the componentwise weak maps of `Fin n → A`;
* `consF`/`consG`: the relative equivalence `(Fin (n+1) → A) ≃ A × (Fin n → A)`, so `L(consF)` is
  invertible up to `J`-homotopy (`consF_jInv`, `LocalizedFunctorJHomotopy.relative_weak_zigzags`);
* `prPi V n : L(Fin n → A) ⟶ L(A)^{⊗ n}` (`Ln`), built from the actual binary product maps
  (`prL2`), invertible up to `J`-homotopy in every arity (`prPi_jInv`, arity zero included);
* `lnIso V n : L(A)^{⊗ n} ≅ ∏_{i : Fin n} L(A)`;
* **`piLoc_isCatEquiv`**: `Pi.lift (L(eval_i))_i : L(Fin n → A) ⟶ ∏_i L(A)` is a categorical equivalence;
* **`ydiag_segal`**: the Segal maps `(L(push ρ^i))_i : L(P⟨n⟩) ⟶ ∏_i L(P⟨1⟩)` of the localized sum
  diagram are categorical equivalences, and **`Ydiag_isSymMonPresentation`**: its relative nerve
  `E_W → N(Fin_*)` is a symmetric monoidal presentation (`CoCart.IsSymMonPresentation`), with no
  remaining hypothesis beyond `W` multiplicative, containing the isomorphisms and closed under tensors.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-- **Categorical equivalences compose.** -/
lemma isCatEquivJ_comp {X Y Z : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : JInv.IsCatEquivJ f)
    (hg : JInv.IsCatEquivJ g) : JInv.IsCatEquivJ (f ≫ g) := by
  intro D _
  obtain ⟨a, ha₁, ha₂⟩ := hf D
  obtain ⟨b, hb₁, hb₂⟩ := hg D
  obtain ⟨c, hc₁, hc₂⟩ := JInvPair.comp (f := JInv.pre D g) (g := JInv.pre D f) ⟨b, hb₁, hb₂⟩ ⟨a, ha₁, ha₂⟩
  refine ⟨c, ?_, ?_⟩
  · rw [StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp']
    exact hc₁
  · rw [StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp']
    exact hc₂

section PiLoc

variable {A : Type (max u v)} [Category.{v} A] (V : MorphismProperty A) [V.IsMultiplicative]

/-- The componentwise weak maps of `Fin n → A`. -/
def WPiG (n : ℕ) : MorphismProperty (Fin n → A) := fun _ _ f => ∀ i, V (f i)

instance WPiG_isMultiplicative (n : ℕ) : (WPiG V n).IsMultiplicative where
  id_mem _ _ := MorphismProperty.id_mem V _
  comp_mem _ _ hf hg i := MorphismProperty.comp_mem V _ _ (hf i) (hg i)

/-- `(Fin (n+1) → A) ⥤ A × (Fin n → A)`. -/
def consF (n : ℕ) : (Fin (n + 1) → A) ⥤ A × (Fin n → A) :=
  Functor.prod' (Pi.eval (fun _ => A) 0) (Functor.pi' fun i => Pi.eval (fun _ => A) i.succ)

/-- `A × (Fin n → A) ⥤ (Fin (n+1) → A)`. -/
def consG (n : ℕ) : A × (Fin n → A) ⥤ (Fin (n + 1) → A) :=
  Functor.pi' fun j => Fin.cases (motive := fun _ => A × (Fin n → A) ⥤ A) (CategoryTheory.Prod.fst A (Fin n → A))
    (fun i => CategoryTheory.Prod.snd A (Fin n → A) ⋙ Pi.eval (fun _ => A) i) j

omit [V.IsMultiplicative] in
lemma consF_rel (n : ℕ) : WPiG V (n + 1) ≤ (V.prod (WPiG V n)).inverseImage (consF n) :=
  fun _ _ _ h => ⟨h 0, fun i => h i.succ⟩

omit [V.IsMultiplicative] in
lemma consG_rel (n : ℕ) : V.prod (WPiG V n) ≤ (WPiG V (n + 1)).inverseImage (consG n) := fun _ _ _ h j => by
  induction j using Fin.cases with
  | zero => exact h.1
  | succ i => exact h.2 i

/-- `consF ⋙ consG ⟶ 𝟭`, with identity components. -/
def consU (n : ℕ) : consF (A := A) n ⋙ consG n ⟶ 𝟭 _ where
  app x j := Fin.cases (motive := fun j => ((consF n ⋙ consG n).obj x) j ⟶ x j) (𝟙 _) (fun _ => 𝟙 _) j
  naturality x y f := by
    funext j
    induction j using Fin.cases with
    | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | succ i => exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `consG ⋙ consF ⟶ 𝟭`, with identity components. -/
def consC (n : ℕ) : consG (A := A) n ⋙ consF n ⟶ 𝟭 _ where
  app x := (𝟙 x : x ⟶ x)
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

lemma consU_weak (n : ℕ) (x : Fin (n + 1) → A) : WPiG V (n + 1) ((consU n).app x) := fun j => by
  induction j using Fin.cases with
  | zero => exact MorphismProperty.id_mem V _
  | succ i => exact MorphismProperty.id_mem V _

lemma consC_weak (n : ℕ) (x : A × (Fin n → A)) : V.prod (WPiG V n) ((consC n).app x) :=
  ⟨MorphismProperty.id_mem V _, fun _ => MorphismProperty.id_mem V _⟩

/-- **`L(consF)` is invertible up to `J`-homotopy.** -/
theorem consF_jInv (n : ℕ) : JInvPair (LMap (consF (A := A) n) (consF_rel V n)) :=
  let h := relative_weak_zigzags (consF (A := A) n) (consF_rel V n) (consG n) (consG_rel V n)
    (Relation.EqvGen.rel _ _ ⟨consU n, consU_weak V n⟩) (Relation.EqvGen.rel _ _ ⟨consC n, consC_weak V n⟩)
  ⟨LMap (consG n) (consG_rel V n), h.1, h.2.1⟩

/-! ### Arity zero -/

instance instSubsingletonCAFin0 (k : ℕ) : Subsingleton (ComposableArrows (Fin 0 → A) k) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => funext fun i => i.elim0) (fun _ _ _ => funext fun i => i.elim0)⟩

set_option linter.checkUnivs false in
/-- The object of `Fin 0 → A`. -/
def e0 : Fin 0 → A := fun i => i.elim0

lemma nerveFin0_ext {X : SSet.{max u v}} (f g : nerve (Fin 0 → A) ⟶ X)
    (h : f.app (op ⦋0⦌) (nerveEquiv.symm (e0.{v, u} (A := A))) = g.app (op ⦋0⦌) (nerveEquiv.symm (e0.{v, u} (A := A)))) :
    f = g := by
  ext ⟨U⟩ σ
  have hσ : σ = (nerve (Fin 0 → A)).map (SimplexCategory.const U ⦋0⦌ 0).op (nerveEquiv.symm (e0.{v, u} (A := A))) :=
    Subsingleton.elim (α := ComposableArrows (Fin 0 → A) U.len) _ _
  rw [hσ]
  exact (NatTrans.naturality_apply f _ _).trans ((congrArg (X.map _) h).trans
    (NatTrans.naturality_apply g _ _).symm)

/-- The successor step of the product-form map. -/
def prPiS (n : ℕ) (f : LL (WPiG V n) ⟶ Ln.{v, u} V n) : LL (WPiG V (n + 1)) ⟶ LL V ⊗ Ln.{v, u} V n :=
  LMap (consF n) (consF_rel V n) ≫ prL2 V (WPiG V n) ≫ (LL V ◁ f)

/-- **The iterated product localization map in product form** `L(Fin n → A) ⟶ L(A)^{⊗ n}`. -/
def prPi (n : ℕ) : LL (WPiG V n) ⟶ Ln.{v, u} V n :=
  Nat.rec (motive := fun n => LL (WPiG V n) ⟶ Ln.{v, u} V n) (RelNerve.toPt _) (fun n f => prPiS V n f) n

theorem prPi0_jInv : JInvPair (prPi V 0) := by
  let x : LL (WPiG V 0) _⦋0⦌ := (ell (WPiG V 0)).app (op ⦋0⦌) (nerveEquiv.symm (e0.{v, u} (A := A)))
  refine ⟨SSet.yonedaEquiv.symm x, ?_, ⟨jCast (jHom_refl _) rfl ?_⟩⟩
  swap
  · ext U a
    exact Subsingleton.elim (α := (Δ[0] : SSet.{max u v}).obj U) _ _
  refine jHom_of_restrict (WPiG V 0) _ _ ⟨jCast (jHom_refl _) rfl ?_⟩
  refine nerveFin0_ext _ _ ?_
  change (SSet.yonedaEquiv.symm x).app _ ((RelNerve.toPt _).app _
    ((ell (WPiG V 0)).app (op ⦋0⦌) (nerveEquiv.symm (e0.{v, u} (A := A))))) = x
  have hy : (RelNerve.toPt (LL (WPiG V 0))).app (op ⦋0⦌)
      ((ell (WPiG V 0)).app (op ⦋0⦌) (nerveEquiv.symm (e0.{v, u} (A := A)))) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
    Subsingleton.elim (α := (Δ[0] : SSet.{max u v}).obj (op ⦋0⦌)) _ _
  rw [hy, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id_apply]

/-- **The product-form localization map is invertible up to `J`-homotopy in every arity.** -/
theorem prPi_jInv (n : ℕ) : JInvPair (prPi V n) := by
  induction n with
  | zero => exact prPi0_jInv V
  | succ n ih =>
    change JInvPair (prPiS V n (prPi V n))
    exact JInvPair.comp (consF_jInv V n)
      (JInvPair.comp (prL2_jInv V (WPiG V n)) (JInvPair.whiskerLeft (LL V) ih))

/-! ### The iterated tensor as a product -/

/-- The successor step of `lnPi`. -/
def lnPiS (n : ℕ) (f : Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V) :
    LL V ⊗ Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin (n + 1) => LL V :=
  Pi.lift fun j => Fin.cases (motive := fun _ => LL V ⊗ Ln.{v, u} V n ⟶ LL V) (fst _ _)
    (fun i => snd _ _ ≫ f ≫ Pi.π _ i) j

/-- `L(A)^{⊗ n} ⟶ ∏_i L(A)`. -/
def lnPi (n : ℕ) : Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V :=
  Nat.rec (motive := fun n => Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V) (Pi.lift fun i => i.elim0)
    (fun n f => lnPiS V n f) n

/-- The successor step of `lnInv`. -/
def lnInvS (n : ℕ) (g : (∏ᶜ fun _ : Fin n => LL V) ⟶ Ln.{v, u} V n) :
    (∏ᶜ fun _ : Fin (n + 1) => LL V) ⟶ LL V ⊗ Ln.{v, u} V n :=
  lift (Pi.π _ 0) (Pi.lift (fun i => Pi.π (fun _ : Fin (n + 1) => LL V) i.succ) ≫ g)

/-- `∏_i L(A) ⟶ L(A)^{⊗ n}`. -/
def lnInv (n : ℕ) : (∏ᶜ fun _ : Fin n => LL V) ⟶ Ln.{v, u} V n :=
  Nat.rec (motive := fun n => (∏ᶜ fun _ : Fin n => LL V) ⟶ Ln.{v, u} V n) (RelNerve.toPt _)
    (fun n g => lnInvS V n g) n

lemma lnPiS_zero (n : ℕ) (f : Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V) :
    lnPiS V n f ≫ Pi.π _ 0 = fst _ _ := Pi.lift_comp_π _ 0

lemma lnPiS_succ (n : ℕ) (f : Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V) (i : Fin n) :
    lnPiS V n f ≫ Pi.π _ i.succ = snd _ _ ≫ f ≫ Pi.π _ i := Pi.lift_comp_π _ i.succ

lemma lnPiS_tail (n : ℕ) (f : Ln.{v, u} V n ⟶ ∏ᶜ fun _ : Fin n => LL V) :
    lnPiS V n f ≫ Pi.lift (fun i => Pi.π (fun _ : Fin (n + 1) => LL V) i.succ) = snd _ _ ≫ f :=
  Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_comp_π, lnPiS_succ, Category.assoc]

lemma lnPi_lnInv (n : ℕ) : lnPi V n ≫ lnInv V n = 𝟙 _ := by
  induction n with
  | zero => exact toPt_uniq _ _
  | succ n ih =>
    change lnPiS V n (lnPi V n) ≫ lnInvS V n (lnInv V n) = 𝟙 (LL V ⊗ Ln.{v, u} V n)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lnInvS, lift_fst, Category.id_comp, lnPiS_zero]
    · rw [Category.assoc, lnInvS, lift_snd, Category.id_comp, ← Category.assoc, lnPiS_tail, Category.assoc, ih,
        Category.comp_id]

lemma lnInv_lnPi (n : ℕ) : lnInv V n ≫ lnPi V n = 𝟙 _ := by
  induction n with
  | zero => exact Pi.hom_ext _ _ fun i => i.elim0
  | succ n ih =>
    change lnInvS V n (lnInv V n) ≫ lnPiS V n (lnPi V n) = 𝟙 _
    refine Pi.hom_ext _ _ fun j => ?_
    rw [Category.assoc, Category.id_comp]
    induction j using Fin.cases with
    | zero => rw [lnPiS_zero, lnInvS, lift_fst]
    | succ i =>
      rw [lnPiS_succ, lnInvS, ← Category.assoc, lift_snd, Category.assoc, reassoc_of% ih, Pi.lift_comp_π]

/-- **`L(A)^{⊗ n} ≅ ∏_i L(A)`.** -/
def lnIso (n : ℕ) : Ln.{v, u} V n ≅ ∏ᶜ fun _ : Fin n => LL V where
  hom := lnPi V n
  inv := lnInv V n
  hom_inv_id := lnPi_lnInv V n
  inv_hom_id := lnInv_lnPi V n

omit [V.IsMultiplicative] in
lemma eval_rel (n : ℕ) (i : Fin n) : WPiG V n ≤ V.inverseImage (Pi.eval (fun _ => A) i) := fun _ _ _ h => h i

/-- **The product-form map has the localized evaluations as components.** -/
theorem prPi_lnPi (n : ℕ) (i : Fin n) :
    prPi V n ≫ lnPi V n ≫ Pi.π _ i = LMap (Pi.eval (fun _ => A) i) (eval_rel V n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    change prPiS V n (prPi V n) ≫ lnPiS V n (lnPi V n) ≫ Pi.π _ i = _
    induction i using Fin.cases with
    | zero =>
      rw [lnPiS_zero, prPiS, Category.assoc, Category.assoc, whiskerLeft_fst, prL2, lift_fst, ← LMap_comp]
      rfl
    | succ i =>
      rw [lnPiS_succ, prPiS, Category.assoc, Category.assoc, whiskerLeft_snd_assoc, ih, prL2, lift_snd_assoc,
        ← LMap_comp]
      exact (LMap_comp _ _ _ _).symm

/-- **`L(Fin n → A) ⟶ ∏_i L(A)` is a categorical equivalence.** -/
theorem piLoc_isCatEquiv (n : ℕ) :
    JInv.IsCatEquivJ (Pi.lift fun i : Fin n => LMap (Pi.eval (fun _ => A) i) (eval_rel V n i)) := by
  have e : (Pi.lift fun i : Fin n => LMap (Pi.eval (fun _ => A) i) (eval_rel V n i)) = prPi V n ≫ lnPi V n :=
    Pi.hom_ext _ _ fun i => by rw [Pi.lift_comp_π, Category.assoc, prPi_lnPi]
  rw [e]
  exact isCatEquivJ_comp (prPi_jInv V n).isCatEquiv (JInvPair.of_iso (lnIso V n)).isCatEquiv

end PiLoc

/-! ### The Segal condition and the presentation -/

section Segal

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (W : MorphismProperty C) [W.IsMultiplicative] (hiso : MorphismProperty.isomorphisms C ≤ W)
  (htensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))

include hiso htensor in
/-- **The Segal condition**: the Segal maps of the localized sum diagram are categorical equivalences. -/
theorem ydiag_segal (n : ℕ) :
    JInv.IsCatEquivJ (Pi.lift fun i : Fin n => (Ydiag W hiso htensor).map (rhoA i)) := by
  have e : (Pi.lift fun i : Fin n => (Ydiag W hiso htensor).map (rhoA i)) =
      LMap (segF (C := C) (n := n)) (segF_rel W hiso htensor) ≫
        Pi.lift fun i => LMap (Pi.eval (fun _ => SObj C 1) i) (eval_rel (WSD W) n i) :=
    Pi.hom_ext _ _ fun i =>
      ((Pi.lift_comp_π _ i).trans ((Ydiag_map W hiso htensor (rhoA i)).trans
        ((LMap_congr (W := WSD (n := n) W) (V := WSD (n := 1) W) (segF_eval (C := C) i).symm _ _).trans (LMap_comp (segF (C := C) (n := n)) (segF_rel W hiso htensor)
        (Pi.eval (fun _ => SObj C 1) i) (eval_rel (WSD W) n i))))).trans
        ((Category.assoc (LMap (segF (C := C) (n := n)) (segF_rel W hiso htensor))
          (Pi.lift fun i => LMap (Pi.eval (fun _ => SObj C 1) i) (eval_rel (WSD W) n i)) (Pi.π _ i)).trans
          (congrArg _ (Pi.lift_comp_π (fun i => LMap (Pi.eval (fun _ => SObj C 1) i) (eval_rel (WSD W) n i)) i))).symm
  rw [e]
  exact isCatEquivJ_comp (segF_isCatEquiv W hiso htensor) (piLoc_isCatEquiv (WSD W) n)

include hiso htensor in
/-- **The localized strict sum diagram presents a symmetric monoidal `∞`-category**: its relative nerve
`E_W → N(Fin_*)` is a coCartesian fibration with Segal transports whose fibre maps are categorical
equivalences. -/
theorem Ydiag_isSymMonPresentation :
    CoCart.IsSymMonPresentation (RelNerve.proj (Ydiag W hiso htensor)) :=
  Ydiag_presentation W hiso htensor (ydiag_segal W hiso htensor)

end Segal

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
