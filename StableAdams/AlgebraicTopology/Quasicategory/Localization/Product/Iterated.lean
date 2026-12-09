module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.BraidingUnitors
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Tensor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Associator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.LeftIteratedTensor
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.RightIteratedTensor
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.Binary
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.SphereShiftSection
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Uniqueness
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localization of a binary product

For relative categories `(A, W)`, `(B, V)` (any universes, multiplicative classes), with the actual
hammock localizations:

* `JInvPair f`: `f` has an inverse up to `J`-homotopy on both sides (`JInvPair.comp`,
  `JInvPair.whiskerLeft`, `JInvPair.of_iso`); such an `f` is a categorical equivalence
  (`JInvPair.isCatEquiv`);
* `jHom_of_restrict_tensor2`: maps `L(A, W) ⊗ L(B, V) ⟶ E` into a quasicategory are determined up to
  `J`-homotopy by their restriction along `ℓ_A ⊗ ℓ_B`;
* **`prL2 = (L fst, L snd) : L(A × B, W × V) ⟶ L(A, W) ⊗ L(B, V)`** with
  `ℓ ≫ prL2 = (ℓ ∘ N fst, ℓ ∘ N snd)` literally (`ell_prL2`), and **`prL2_jInv`**: it is inverse up
  to `J`-homotopy to `coL2 = swap ≫ descU 𝟭`;
* the iterated targets `Ln W n` (`Δ[0]` and `L(A, W) ⊗ Ln W n`), which are quasicategories.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-! ### Inverses up to `J`-homotopy -/

section JInvPair

/-- **`f` is invertible up to `J`-homotopy.** -/
def JInvPair {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (JHomotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (JHomotopy (g ≫ f) (𝟙 Y))

lemma JInvPair.comp {X Y Z : SSet.{u}} [X.Quasicategory] [Z.Quasicategory] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : JInvPair f) (hg : JInvPair g) : JInvPair (f ≫ g) := by
  obtain ⟨f', ⟨F1⟩, ⟨F2⟩⟩ := hf
  obtain ⟨g', ⟨G1⟩, ⟨G2⟩⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have K := CTest.JHomotopy.post (CTest.JHomotopy.pre G1 f) f'
    exact jHom_trans ⟨jCast K (by simp only [Category.assoc]) (by rw [Category.comp_id])⟩ ⟨F1⟩
  · have K := CTest.JHomotopy.post (CTest.JHomotopy.pre F2 g') g
    exact jHom_trans ⟨jCast K (by simp only [Category.assoc]) (by rw [Category.comp_id])⟩ ⟨G2⟩

lemma JInvPair.whiskerLeft (K : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y} (hf : JInvPair f) :
    JInvPair (K ◁ f) := by
  obtain ⟨g, ⟨F1⟩, ⟨F2⟩⟩ := hf
  refine ⟨K ◁ g, ⟨jCast (tensor_jHom (jHom_refl (𝟙 K)) F1) ?_ ?_⟩,
    ⟨jCast (tensor_jHom (jHom_refl (𝟙 K)) F2) ?_ ?_⟩⟩ <;>
    simp [MonoidalCategory.id_tensorHom]

lemma JInvPair.of_iso {X Y : SSet.{u}} (e : X ≅ Y) : JInvPair e.hom :=
  ⟨e.inv, ⟨jCast (jHom_refl _) rfl e.hom_inv_id⟩, ⟨jCast (jHom_refl _) rfl e.inv_hom_id⟩⟩

lemma JInvPair.isCatEquiv {X Y : SSet.{u}} {f : X ⟶ Y} (hf : JInvPair f) : JInv.IsCatEquivJ f := by
  obtain ⟨g, ⟨F1⟩, ⟨F2⟩⟩ := hf
  exact JInv.isCatEquivJ_of_jInverse f g F2 F1

end JInvPair

/-! ### The heterogeneous binary product -/

section Hetero

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  (W : MorphismProperty A) (V : MorphismProperty B) [W.IsMultiplicative] [V.IsMultiplicative]

/-- **Maps `L(A, W) ⊗ L(B, V) ⟶ E` are determined by their restriction along `ℓ ⊗ ℓ`.** -/
theorem jHom_of_restrict_tensor2 {E : SSet.{max u v}} [E.Quasicategory] (f g : LL W ⊗ LL V ⟶ E)
    (h : Nonempty (JHomotopy ((ell W ⊗ₘ ell V) ≫ f) ((ell W ⊗ₘ ell V) ≫ g))) :
    Nonempty (JHomotopy f g) := by
  have e : ∀ k : LL W ⊗ LL V ⟶ E,
      (ell V ≫ curryM k) ≫ JInv.pre E (ell W) = curryM ((ell W ⊗ₘ ell V) ≫ k) := fun k => by
    rw [curryM_comp, curry_pre, ← Category.assoc, ← MonoidalCategory.tensorHom_def]
  obtain ⟨H⟩ := h
  obtain ⟨H2⟩ := jHom_of_restrict V (curryM f) (curryM g)
    (jHom_of_restrict_fun W (ell V ≫ curryM f) (ell V ≫ curryM g) (by rw [e, e]; exact curry_jHom H))
  obtain ⟨H3⟩ := uncurry_jHom H2
  rw [uncurry_curry, uncurry_curry] at H3
  exact ⟨H3⟩

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma fst_relWV : W.prod V ≤ W.inverseImage (CategoryTheory.Prod.fst A B) := fun _ _ _ h => h.1

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma snd_relWV : W.prod V ≤ V.inverseImage (CategoryTheory.Prod.snd A B) := fun _ _ _ h => h.2

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma id_relWV : W.prod V ≤ (W.prod V).inverseImage (𝟭 (A × B)) := fun _ _ _ h => h

/-- **The actual product localization map** `L(A × B, W × V) ⟶ L(A, W) ⊗ L(B, V)`. -/
def prL2 : LL (W.prod V) ⟶ LL W ⊗ LL V :=
  lift (LMap (CategoryTheory.Prod.fst A B) (fst_relWV W V)) (LMap (CategoryTheory.Prod.snd A B) (snd_relWV W V))

/-- **Its inverse**, the descent of the identity bifunctor of `A × B`. -/
def coL2 : LL W ⊗ LL V ⟶ LL (W.prod V) := swapT (LL W) (LL V) ≫ descU (id_relWV W V)

theorem ell_prL2 : ell (W.prod V) ≫ prL2 W V =
    lift (nerveF (CategoryTheory.Prod.fst A B) ≫ ell W) (nerveF (CategoryTheory.Prod.snd A B) ≫ ell V) := by
  rw [prL2, comp_lift, ← ell_natural, ← ell_natural]

lemma swap_tensor_ell2 : (ell W ⊗ₘ ell V) ≫ swapT (LL W) (LL V) = swapT _ _ ≫ (ell V ⊗ₘ ell W) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem restr_coL2 : Nonempty (JHomotopy ((ell W ⊗ₘ ell V) ≫ coL2 W V)
    (swapT _ _ ≫ pairN (𝟭 (A × B)) ≫ ell (W.prod V))) := by
  obtain ⟨H⟩ := restr_descU (id_relWV W V)
  refine ⟨jCast (CTest.JHomotopy.pre H (swapT _ _)) ?_ rfl⟩
  rw [coL2, ← Category.assoc (ell W ⊗ₘ ell V), swap_tensor_ell2, Category.assoc]

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma nerve_pair_id2 : lift (nerveF (CategoryTheory.Prod.fst A B)) (nerveF (CategoryTheory.Prod.snd A B)) ≫
    swapT _ _ ≫ pairN (𝟭 (A × B)) = 𝟙 (nerve (A × B)) := by
  ext U σ
  rfl

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma pair_fst2 : swapT _ _ ≫ pairN (𝟭 (A × B)) ≫ nerveF (CategoryTheory.Prod.fst A B) =
    fst (nerve A) (nerve B) := by
  ext U σ
  rfl

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma pair_snd2 : swapT _ _ ≫ pairN (𝟭 (A × B)) ≫ nerveF (CategoryTheory.Prod.snd A B) =
    snd (nerve A) (nerve B) := by
  ext U σ
  rfl

theorem prL2_coL2 : Nonempty (JHomotopy (prL2 W V ≫ coL2 W V) (𝟙 (LL (W.prod V)))) := by
  refine jHom_of_restrict (W.prod V) _ _ ?_
  obtain ⟨H⟩ := restr_coL2 W V
  refine ⟨jCast (CTest.JHomotopy.pre H (lift (nerveF (CategoryTheory.Prod.fst A B))
    (nerveF (CategoryTheory.Prod.snd A B)))) ?_ ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_map, ← Category.assoc (ell _), ell_prL2]
  · rw [← Category.assoc (swapT _ _), ← Category.assoc, nerve_pair_id2, Category.id_comp,
      Category.comp_id]

theorem coL2_LMap {D : Type (max u v)} [Category.{v} D] {U : MorphismProperty D} [U.IsMultiplicative]
    (P : A × B ⥤ D) (hP : W.prod V ≤ U.inverseImage P) (q : LL W ⊗ LL V ⟶ LL U)
    (hq : (ell W ⊗ₘ ell V) ≫ q = swapT _ _ ≫ pairN (𝟭 (A × B)) ≫ nerveF P ≫ ell U) :
    Nonempty (JHomotopy (coL2 W V ≫ LMap P hP) q) := by
  refine jHom_of_restrict_tensor2 W V _ _ ?_
  obtain ⟨H⟩ := restr_coL2 W V
  refine ⟨jCast (CTest.JHomotopy.post H (LMap P hP)) ?_ ?_⟩
  · rw [Category.assoc]
  · rw [hq, ell_natural P hP]
    simp only [Category.assoc]

theorem coL2_prL2 : Nonempty (JHomotopy (coL2 W V ≫ prL2 W V) (𝟙 (LL W ⊗ LL V))) := by
  obtain ⟨H1⟩ := coL2_LMap W V (CategoryTheory.Prod.fst A B) (fst_relWV W V) (fst _ _) (by
    rw [CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc, ← Category.assoc,
      Category.assoc (swapT _ _), pair_fst2])
  obtain ⟨H2⟩ := coL2_LMap W V (CategoryTheory.Prod.snd A B) (snd_relWV W V) (snd _ _) (by
    rw [CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc, ← Category.assoc,
      Category.assoc (swapT _ _), pair_snd2])
  exact ⟨jCast (jHom_lift H1 H2) (comp_lift _ _ _).symm CartesianMonoidalCategory.lift_fst_snd⟩

/-- **The heterogeneous product localization map is an equivalence up to `J`-homotopy.** -/
theorem prL2_jInv : JInvPair (prL2 W V) := ⟨coL2 W V, prL2_coL2 W V, coL2_prL2 W V⟩

end Hetero

/-! ### Iterated products -/

section Iterated

set_option linter.checkUnivs false

/-- **The iterated target** `L(A, W)^n`: `Δ[0]`, and `L(A, W) ⊗ Ln W n`. -/
def Ln.{a, b} {A : Type (max b a)} [Category.{a} A] (W : MorphismProperty A) [W.IsMultiplicative]
    (n : ℕ) : SSet.{max b a} :=
  Nat.rec (motive := fun _ => SSet.{max b a}) Δ[0] (fun _ X => LL W ⊗ X) n

instance instQuasiLn.{a, b} {A : Type (max b a)} [Category.{a} A] (W : MorphismProperty A)
    [W.IsMultiplicative] (n : ℕ) : (Ln.{a, b} W n).Quasicategory :=
  Nat.rec (motive := fun n => (Ln.{a, b} W n).Quasicategory)
    (inferInstance : (Δ[0] : SSet.{max b a}).Quasicategory)
    (fun n h => by
      have := h
      exact (inferInstance : (LL W ⊗ Ln.{a, b} W n).Quasicategory)) n

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

end Iterated

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
