module

public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
import StableAdams.AlgebraicTopology.Spectra.FiniteCell.HomologyBoundaryAdditive
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The mod-`p` field Künneth map

For a prime `p` and `k = ZMod p`, and spectra `E`, `F`, the graded Künneth map

`fieldKunMap p n E F : ⨁ᵢ H_i(E; k) ⊗[k] H_{n-i}(F; k) →ₗ[k] H_n(QE ⊗ QF; k)`

is `DirectSum.toModule` of the balanced products `Spec.prodT k i (n - i) n`.

* **`kunF`**, `fieldKunMap_eq_kunF`: the same map over any commutative ring `A`, of which
  `fieldKunMap` is the case `A = ZMod p`; **`kunF_lof`**: the summand formula `lof i (x ⊗ y) ↦ x × y`;
* **`kunJ`**, **`kunF_bijective_iff_kunJ`**: the same map indexed by the `F`-degree;
* **`kunJ_natural`**: naturality of `kunJ` in both variables, for all maps of spectra;
* **`kunJ_bijective_iff_of_WOmega`**: bijectivity is invariant under stable equivalences in the first variable.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec

section Generic

variable (A : Type) [CommRing A]

/-- Change of degree in `H_*(−; A)` along an equality, `A`-linearly. -/
def castH {a b : ℤ} (h : a = b) (X : SymmetricSpectrum) : H A a X ≃ₗ[A] H A b X := h ▸ LinearEquiv.refl A _

@[simp] theorem castH_rfl (a : ℤ) (X : SymmetricSpectrum) (x : H A a X) : castH A (rfl : a = a) X x = x := rfl

theorem hmapA_eq (q : ℤ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (x : H A q X) :
    hmapA A q f x = ((trueGroups q).map (HA A ◁ cofRep.map f)).hom x := rfl

theorem hmapA_comp (q : ℤ) {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) (x : H A q X) :
    hmapA A q (f ≫ g) x = hmapA A q g (hmapA A q f x) := by
  rw [hmapA_eq, hmapA_eq, hmapA_eq, Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Functor.map_comp]
  rfl

theorem hmapA_id (q : ℤ) (X : SymmetricSpectrum) (x : H A q X) : hmapA A q (𝟙 X) x = x := by
  rw [hmapA_eq, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
  rfl

theorem prodT_castL {a a' : ℤ} (h : a = a') (j n : ℤ) (hn : a + j = n) (hn' : a' + j = n) {E F : SymmetricSpectrum}
    (x : H A a E) (y : H A j F) : prodT A a' j n hn' E F (castH A h E x ⊗ₜ y) = prodT A a j n hn E F (x ⊗ₜ y) := by
  subst h; rfl

theorem hprod_castL {a a' : ℤ} (h : a = a') (j n : ℤ) (hn : a + j = n) (hn' : a' + j = n) {E F : SymmetricSpectrum}
    (x : H A a E) (y : H A j F) :
    Hom.hprod (HA A) a' j n hn' (castH A h E x) y = Hom.hprod (HA A) a j n hn x y := by
  subst h; rfl

/-- **The graded Künneth map**, indexed by the degree of the first factor. -/
def kunF (n : ℤ) (E F : SymmetricSpectrum) :
    (DirectSum ℤ fun i => H A i E ⊗[A] H A (n - i) F) →ₗ[A] H A n (Hom.EF E F) :=
  DirectSum.toModule A ℤ _ fun i => prodT A i (n - i) n (by omega) E F

theorem kunF_lof (n : ℤ) {E F : SymmetricSpectrum} (i : ℤ) (x : H A i E) (y : H A (n - i) F) :
    kunF A n E F (DirectSum.lof A ℤ (fun i => H A i E ⊗[A] H A (n - i) F) i (x ⊗ₜ y)) =
      Hom.hprod (HA A) i (n - i) n (by omega) x y := by
  unfold kunF
  rw [DirectSum.toModule_lof, prodT_tmul]

/-- **The graded Künneth map**, indexed by the degree of the second factor. -/
def kunJ (n : ℤ) (E F : SymmetricSpectrum) :
    (DirectSum ℤ fun j => H A (n - j) E ⊗[A] H A j F) →ₗ[A] H A n (Hom.EF E F) :=
  DirectSum.toModule A ℤ _ fun j => prodT A (n - j) j n (by omega) E F

theorem kunJ_lof (n : ℤ) {E F : SymmetricSpectrum} (j : ℤ) (x : H A (n - j) E) (y : H A j F) :
    kunJ A n E F (DirectSum.lof A ℤ (fun j => H A (n - j) E ⊗[A] H A j F) j (x ⊗ₜ y)) =
      Hom.hprod (HA A) (n - j) j n (by omega) x y := by
  unfold kunJ
  rw [DirectSum.toModule_lof, prodT_tmul]

/-! ### Reindexing -/

/-- `⨁ᵢ H_i E ⊗ H_{n-i} F → ⨁ⱼ H_{n-j} E ⊗ H_j F`, `lof i (x ⊗ y) ↦ lof (n - i) (x ⊗ y)`. -/
def reIJ (n : ℤ) (E F : SymmetricSpectrum) :
    (DirectSum ℤ fun i => H A i E ⊗[A] H A (n - i) F) →ₗ[A] DirectSum ℤ fun j => H A (n - j) E ⊗[A] H A j F :=
  DirectSum.toModule A ℤ _ fun i =>
    (DirectSum.lof A ℤ (fun j => H A (n - j) E ⊗[A] H A j F) (n - i)).comp
      (TensorProduct.map (castH A (by omega : i = n - (n - i)) E).toLinearMap LinearMap.id)

/-- The inverse reindexing. -/
def reJI (n : ℤ) (E F : SymmetricSpectrum) :
    (DirectSum ℤ fun j => H A (n - j) E ⊗[A] H A j F) →ₗ[A] DirectSum ℤ fun i => H A i E ⊗[A] H A (n - i) F :=
  DirectSum.toModule A ℤ _ fun j =>
    (DirectSum.lof A ℤ (fun i => H A i E ⊗[A] H A (n - i) F) (n - j)).comp
      (TensorProduct.map LinearMap.id (castH A (by omega : j = n - (n - j)) F).toLinearMap)

theorem lofI_cast (n : ℤ) {E F : SymmetricSpectrum} (i i' : ℤ) (h : i = i') (x : H A i E) (y : H A (n - i) F) :
    DirectSum.lof A ℤ (fun i => H A i E ⊗[A] H A (n - i) F) i'
        (castH A h E x ⊗ₜ castH A (by omega : n - i = n - i') F y) =
      DirectSum.lof A ℤ (fun i => H A i E ⊗[A] H A (n - i) F) i (x ⊗ₜ y) := by
  subst h; rfl

theorem lofJ_cast (n : ℤ) {E F : SymmetricSpectrum} (j j' : ℤ) (h : j = j') (x : H A (n - j) E) (y : H A j F) :
    DirectSum.lof A ℤ (fun j => H A (n - j) E ⊗[A] H A j F) j'
        (castH A (by omega : n - j = n - j') E x ⊗ₜ castH A h F y) =
      DirectSum.lof A ℤ (fun j => H A (n - j) E ⊗[A] H A j F) j (x ⊗ₜ y) := by
  subst h; rfl

theorem reJI_reIJ (n : ℤ) (E F : SymmetricSpectrum) : (reJI A n E F).comp (reIJ A n E F) = LinearMap.id := by
  refine DirectSum.linearMap_ext A fun i => TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, reIJ, reJI, DirectSum.toModule_lof, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearMap.id_apply]
  exact lofI_cast A n i (n - (n - i)) (by omega) x y

theorem reIJ_reJI (n : ℤ) (E F : SymmetricSpectrum) : (reIJ A n E F).comp (reJI A n E F) = LinearMap.id := by
  refine DirectSum.linearMap_ext A fun j => TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, reIJ, reJI, DirectSum.toModule_lof, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearMap.id_apply]
  exact lofJ_cast A n j (n - (n - j)) (by omega) x y

theorem reIJ_bijective (n : ℤ) (E F : SymmetricSpectrum) : Function.Bijective (reIJ A n E F) := by
  refine ⟨fun a b h => ?_, fun b => ⟨reJI A n E F b, ?_⟩⟩
  · have := congrArg (reJI A n E F) h
    rwa [← LinearMap.comp_apply, reJI_reIJ, ← LinearMap.comp_apply, reJI_reIJ] at this
  · rw [← LinearMap.comp_apply, reIJ_reJI, LinearMap.id_apply]

theorem kunJ_reIJ (n : ℤ) (E F : SymmetricSpectrum) : (kunJ A n E F).comp (reIJ A n E F) = kunF A n E F := by
  refine DirectSum.linearMap_ext A fun i => TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, reIJ, DirectSum.toModule_lof, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearMap.id_apply, kunJ, kunF]
  exact prodT_castL A (by omega : i = n - (n - i)) (n - i) n (by omega) (by omega) x y

theorem kunF_bijective_iff_kunJ (n : ℤ) (E F : SymmetricSpectrum) :
    Function.Bijective (kunF A n E F) ↔ Function.Bijective (kunJ A n E F) := by
  rw [← kunJ_reIJ]
  constructor
  · intro h
    have e := Equiv.ofBijective _ (reIJ_bijective A n E F)
    have : (kunJ A n E F : _ → _) = ((kunJ A n E F).comp (reIJ A n E F)) ∘ (reJI A n E F) := by
      funext b
      simp only [Function.comp_apply, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (reIJ A n E F), reIJ_reJI, LinearMap.id_apply]
    rw [this]
    refine h.comp ⟨fun a b hab => ?_, fun a => ⟨reIJ A n E F a, ?_⟩⟩
    · have := congrArg (reIJ A n E F) hab
      rwa [← LinearMap.comp_apply, reIJ_reJI, ← LinearMap.comp_apply, reIJ_reJI] at this
    · rw [← LinearMap.comp_apply, reJI_reIJ, LinearMap.id_apply]
  · intro h
    exact h.comp (reIJ_bijective A n E F)

/-! ### Naturality -/

/-- The summandwise map `⨁ⱼ H_{n-j}(f) ⊗ H_j(g)`. -/
def tmapJ (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F') :
    (DirectSum ℤ fun j => H A (n - j) E ⊗[A] H A j F) →ₗ[A] DirectSum ℤ fun j => H A (n - j) E' ⊗[A] H A j F' :=
  DirectSum.lmap fun j => TensorProduct.map (hmapA A (n - j) f) (hmapA A j g)

theorem kunJ_natural (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F') :
    (kunJ A n E' F').comp (tmapJ A n f g) = (hmapA A n (cofRep.map f ⊗ₘ cofRep.map g)).comp (kunJ A n E F) := by
  refine DirectSum.linearMap_ext A fun j => TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, tmapJ, DirectSum.lmap_lof, TensorProduct.map_tmul, kunJ, DirectSum.toModule_lof]
  exact prodT_natural A (n - j) j n _ f g (x ⊗ₜ y)

/-! ### Invariance under stable equivalences -/

theorem hmapA_bijective_of_WOmega (q : ℤ) {X Y : SymmetricSpectrum} (w : X ⟶ Y) (hw : WOmega w) :
    Function.Bijective (hmapA A q w) :=
  StableAdams.PLocalPicardGroup.InvertibleSpectra.hmapAdd_bijective_of_WOmega (HA A) q w hw

theorem tensorHom_WOmega {X Y X' Y' : SymmetricSpectrum} (f : X ⟶ Y) (g : X' ⟶ Y') (hf : WOmega f)
    (hg : WOmega g) : WOmega (cofRep.map f ⊗ₘ cofRep.map g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof' (cofRep_cofibrant X') _ (CofBdry.cofRep_map_WOmega f hf))
    (whiskerLeft_WOmega_of_cof' (cofRep_cofibrant Y) _ (CofBdry.cofRep_map_WOmega g hg))

theorem tmapJ_bijective (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F') (hf : WOmega f)
    (hg : WOmega g) : Function.Bijective (tmapJ A n f g) := by
  have hc : ∀ j, Function.Bijective (TensorProduct.map (hmapA A (n - j) f) (hmapA A j g)) := fun j =>
    (TensorProduct.congr (LinearEquiv.ofBijective _ (hmapA_bijective_of_WOmega A (n - j) f hf))
      (LinearEquiv.ofBijective _ (hmapA_bijective_of_WOmega A j g hg))).bijective
  exact ⟨(DirectSum.lmap_injective _).2 fun j => (hc j).1, (DirectSum.lmap_surjective _).2 fun j => (hc j).2⟩

/-- Bijectivity transported along a commutative square with bijective vertical maps. -/
theorem bij_iff_of_square {P Q P' Q' : Type*} (u : P → Q) (u' : P' → Q') (a : P → P') (b : Q → Q')
    (ha : Function.Bijective a) (hb : Function.Bijective b) (sq : ∀ x, u' (a x) = b (u x)) :
    Function.Bijective u ↔ Function.Bijective u' := by
  have e : u' = b ∘ u ∘ (Equiv.ofBijective a ha).symm := by
    funext y
    obtain ⟨x, rfl⟩ := ha.2 y
    simp only [Function.comp_apply]
    rw [sq, show (Equiv.ofBijective a ha).symm (a x) = x from (Equiv.ofBijective a ha).symm_apply_apply x]
  rw [e]
  constructor
  · intro h
    exact hb.comp (h.comp (Equiv.ofBijective a ha).symm.bijective)
  · intro h
    have h2 : Function.Bijective (b ∘ u) := by
      have := h.comp (Equiv.ofBijective a ha).bijective
      simpa [Function.comp_def] using this
    exact (Function.Bijective.of_comp_iff' hb u).1 h2

/-- **Invariance under stable equivalences in both variables.** -/
theorem kunJ_bijective_iff_of_WOmega (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F')
    (hf : WOmega f) (hg : WOmega g) :
    Function.Bijective (kunJ A n E F) ↔ Function.Bijective (kunJ A n E' F') :=
  bij_iff_of_square _ _ _ _ (tmapJ_bijective A n f g hf hg)
    (hmapA_bijective_of_WOmega A n _ (tensorHom_WOmega f g hf hg))
    (fun x => LinearMap.congr_fun (kunJ_natural A n f g) x)

end Generic

/-! ### The mod-`p` map -/

/-- **The mod-`p` field Künneth map**: `DirectSum.toModule` of `Spec.prodT (ZMod p) i (n - i) n`. -/
def fieldKunMap (p : ℕ) [Fact p.Prime] (n : ℤ) (E F : SymmetricSpectrum) :
    (DirectSum ℤ fun i => H (ZMod p) i E ⊗[ZMod p] H (ZMod p) (n - i) F) →ₗ[ZMod p] H (ZMod p) n (Hom.EF E F) :=
  DirectSum.toModule (ZMod p) ℤ _ fun i => prodT (ZMod p) i (n - i) n (by omega) E F

theorem fieldKunMap_eq_kunF (p : ℕ) [Fact p.Prime] (n : ℤ) (E F : SymmetricSpectrum) :
    fieldKunMap p n E F = kunF (ZMod p) n E F := rfl

end StableAdams.ConnectiveComplexKTheory.FieldKun
