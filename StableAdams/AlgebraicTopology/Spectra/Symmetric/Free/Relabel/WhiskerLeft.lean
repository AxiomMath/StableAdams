module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left-whiskered free relabellings

* `whiskerL_tensor`, `tensor_whiskerL` (generic);
* `GenFree.cmpF_whiskerL` (generic): `(R⊙X ◁ R⊙f) ≫ cmpF X Y' = cmpF X Y ≫ R⊙(X ◁ f)`;
* `relabel_tensorL`, **`relabel_whiskerL`**: `(F_bK ◁ 𝕊⊙relabel σ L) ≫ freeFreeIso b m K L =
  freeFreeIso b n K L ≫ 𝕊⊙relabel (𝔪 b ◁ σ) (K ∧ L)` (left-whisker forms of `relabel_whisker`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RelabelLeft

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp StableAdams.ConnectiveComplexKTheory.SymStab.Relabel
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

lemma whiskerL_tensor {C : Type*} [Category C] [MonoidalCategory C] {A B C' D E : C} (f : A ⟶ B)
    (g : D ⟶ E) (h : E ⟶ C') : (f ⊗ₘ g) ≫ B ◁ h = f ⊗ₘ (g ≫ h) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

lemma tensor_whiskerL {C : Type*} [Category C] [MonoidalCategory C] {A B C' D E : C} (f : A ⟶ B)
    (g : D ⟶ E) (h : E ⟶ C') : f ⊗ₘ (g ≫ h) = A ◁ g ≫ (f ⊗ₘ h) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Left whiskering a free module map through the comparison** (generic). -/
theorem cmpF_whiskerL (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    (freeModule R X ◁ (freeModuleFunctor R).map f) ≫ (FreeBraidSp.GenFree.cmpF R X Y').hom =
      (FreeBraidSp.GenFree.cmpF R X Y).hom ≫ (freeModuleFunctor R).map (X ◁ f) := by
  apply StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.freeRel_hom_ext R X Y
  have hL : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        ((freeModule R X ◁ (freeModuleFunctor R).map f) ≫ (FreeBraidSp.GenFree.cmpF R X Y').hom).hom =
      X ◁ f ≫ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X ⊗ Y') := by
    erw [Mod.comp_hom', relπ_whiskerLeft_assoc]
    rw [← Category.assoc, whiskerL_tensor]
    erw [FreeBraidSp.GenFree.fU_nat R f]
    erw [tensor_whiskerL]
    rw [Category.assoc]
    erw [FreeBraidSp.GenFree.fU_comp_hom]
  have hR : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        ((FreeBraidSp.GenFree.cmpF R X Y).hom ≫ (freeModuleFunctor R).map (X ◁ f)).hom =
      StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X ⊗ Y) ≫ R ◁ (X ◁ f) := by
    erw [Mod.comp_hom']
    rw [← Category.assoc (relπ R _ _), ← Category.assoc, FreeBraidSp.GenFree.fU_comp_hom]
    rfl
  exact hL.trans ((FreeBraidSp.GenFree.fU_nat R (X ◁ f)).symm.trans hR.symm)

end GenFree

/-- **Left relabelling through `freeTensorIso`** (free sequences). -/
theorem relabel_tensorL (b : ℕ) {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K L : PointedSSet.{0}) :
    ((seqFree b).obj K ◁ relabel σ L) ≫ (freeTensorIso b m K L).hom =
      (freeTensorIso b n K L).hom ≫ relabel (𝔪 b ◁ σ) (K ⊗ L) := by
  apply (freeTensorCorep b n K L).homEquiv.injective
  change freeTensorHomEquiv b n K L _ _ = freeTensorHomEquiv b n K L _ _
  rw [freeTensorHomEquiv_apply', freeTensorHomEquiv_apply']
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  have hη := (DayFunctor.η ((seqFree b).obj K) ((seqFree m).obj L)).naturality
    ((𝟙 (𝔪 b), σ) : (𝔪 b, 𝔪 m) ⟶ (𝔪 b, 𝔪 n))
  have h1 : ((seqFree b).obj K).functor.obj (𝔪 b) ◁ ((seqFree m).obj L).functor.map σ ≫
      (DayFunctor.η ((seqFree b).obj K) ((seqFree m).obj L)).app (𝔪 b, 𝔪 n) =
      (DayFunctor.η ((seqFree b).obj K) ((seqFree m).obj L)).app (𝔪 b, 𝔪 m) ≫
        ((seqFree b).obj K ⊗ (seqFree m).obj L).functor.map (𝔪 b ◁ σ) := by
    simpa [MonoidalCategory.id_tensorHom] using hη
  have hN := (freeTensorIso b m K L).hom.natTrans.naturality (𝔪 b ◁ σ)
  rw [reassoc_of% (DayFunctor.η_app_comp_whiskerLeft_natTrans_app ((seqFree b).obj K) (relabel σ L) (𝔪 b) (𝔪 n))]
  have e1 : genPair b n K L ≫ ((seqFree b).obj K).functor.obj (𝔪 b) ◁ (relabel σ L).natTrans.app (𝔪 n) =
      genPair b m K L ≫ ((seqFree b).obj K).functor.obj (𝔪 b) ◁ ((seqFree m).obj L).functor.map σ := by
    show (gen b K ⊗ₘ gen n L) ≫ _ = (gen b K ⊗ₘ gen m L) ≫ _
    rw [whiskerL_tensor, whiskerL_tensor, gen_relabel]
  rw [reassoc_of% e1, reassoc_of% h1, hN, reassoc_of% (genPair_hom b m K L),
    reassoc_of% (genPair_hom b n K L)]
  exact (gen_relabel (𝔪 b ◁ σ) (K ⊗ L)).symm

private lemma whisker_aux {D : Type*} [Category D] {P Q M₁ M₂ N₁ N₂ V₁ V₂ : D} (w : P ⟶ Q)
    (r₁ : Q ≅ M₁) (t₁ : M₁ ≅ N₁) (c₁ : N₁ ≅ V₁) (r₂ : P ≅ M₂) (t₂ : M₂ ≅ N₂) (c₂ : N₂ ≅ V₂)
    (g : N₂ ⟶ N₁) (s : V₂ ⟶ V₁) (h1 : w ≫ (r₁ ≪≫ t₁).hom = (r₂ ≪≫ t₂).hom ≫ g)
    (h2 : g ≫ c₁.hom = c₂.hom ≫ s) :
    w ≫ (r₁ ≪≫ t₁ ≪≫ c₁).hom = (r₂ ≪≫ t₂ ≪≫ c₂).hom ≫ s := by
  simp only [Iso.trans_hom, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, h2]

/-- **Left whiskering a free relabelling by `F_bK` relabels by `id_b ⊕ σ`.** -/
theorem relabel_whiskerL (b : ℕ) {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K L : PointedSSet.{0}) :
    ((freeSpectrum b).obj K ◁ (freeModuleFunctor 𝕊).map (relabel σ L)) ≫ (freeFreeIso b m K L).hom =
      (freeFreeIso b n K L).hom ≫ (freeModuleFunctor 𝕊).map (relabel (𝔪 b ◁ σ) (K ⊗ L)) := by
  have hA := GenFree.cmpF_whiskerL 𝕊 ((seqFree b).obj K) (relabel σ L)
  have hB := congrArg (freeModuleFunctor 𝕊).map (relabel_tensorL b σ K L)
  rw [Functor.map_comp, Functor.map_comp] at hB
  exact whisker_aux _ _ _ ((freeModuleFunctor 𝕊).mapIso (freeTensorIso b m K L)) _ _
    ((freeModuleFunctor 𝕊).mapIso (freeTensorIso b n K L)) _ _ hA hB


end StableAdams.ConnectiveComplexKTheory.SymStab.RelabelLeft
