module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free relabellings whiskered by a free spectrum

* `tensor_whisker`: `(f ⊗ g) ≫ h ▷ E = (f ≫ h) ⊗ g`;
* `GenFree.cmpF_whisker` (generic, morphism level): for `f : X ⟶ X'`,
  `(R⊙f ▷ R⊙Y) ≫ cmpF X' Y = cmpF X Y ≫ R⊙(f ▷ Y)` (Topology `relπ_whiskerRight`, `fU_comp_hom`);
* `relabel_tensor` (free sequences): `(relabel σ K ▷ F_bL) ≫ freeTensorIso m b K L =
  freeTensorIso n b K L ≫ relabel (σ ▷ 𝔪 b) (K ∧ L)`;
* **`relabel_whisker`**: for free symmetric spectra, `(𝕊⊙relabel σ K ▷ F_bL) ≫ freeFreeIso m b K L =
  freeFreeIso n b K L ≫ 𝕊⊙relabel (σ ▷ 𝔪 b) (K ∧ L)`: whiskering a free relabelling by `F_bL` relabels by
  `σ ⊕ id_b`.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RelabelWhisker

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp StableAdams.ConnectiveComplexKTheory.SymStab.Relabel
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

lemma tensor_whisker {C : Type*} [Category C] [MonoidalCategory C] {A B C' D E : C} (f : A ⟶ B) (h : B ⟶ C')
    (g : D ⟶ E) : (f ⊗ₘ g) ≫ h ▷ E = (f ≫ h) ⊗ₘ g := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

lemma whisker_tensor {C : Type*} [Category C] [MonoidalCategory C] {A B C' D E : C} (f : A ⟶ B)
    (h : B ⟶ C') (g : D ⟶ E) : (f ≫ h) ⊗ₘ g = f ▷ D ≫ (h ⊗ₘ g) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Whiskering a free module map through the comparison** (generic). -/
theorem cmpF_whisker {X X' : C} (f : X ⟶ X') (Y : C) :
    ((freeModuleFunctor R).map f ▷ freeModule R Y) ≫ (FreeBraidSp.GenFree.cmpF R X' Y).hom =
      (FreeBraidSp.GenFree.cmpF R X Y).hom ≫ (freeModuleFunctor R).map (f ▷ Y) := by
  apply StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.freeRel_hom_ext R X Y
  have hL : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        (((freeModuleFunctor R).map f ▷ freeModule R Y) ≫ (FreeBraidSp.GenFree.cmpF R X' Y).hom).hom =
      f ▷ Y ≫ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X' ⊗ Y) := by
    erw [Mod.comp_hom', relπ_whiskerRight_assoc]
    rw [← Category.assoc, tensor_whisker]
    erw [FreeBraidSp.GenFree.fU_nat R f]
    erw [whisker_tensor]
    rw [Category.assoc]
    erw [FreeBraidSp.GenFree.fU_comp_hom]
  have hR : (StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R X ⊗ₘ StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R Y) ≫
      relπ R (freeModule R X) (freeModule R Y) ≫
        ((FreeBraidSp.GenFree.cmpF R X Y).hom ≫ (freeModuleFunctor R).map (f ▷ Y)).hom =
      StableAdams.ConnectiveComplexKTheory.SymStab.GenFree.fU R (X ⊗ Y) ≫ R ◁ (f ▷ Y) := by
    erw [Mod.comp_hom']
    rw [← Category.assoc (relπ R _ _), ← Category.assoc, FreeBraidSp.GenFree.fU_comp_hom]
    rfl
  exact hL.trans ((FreeBraidSp.GenFree.fU_nat R (f ▷ Y)).symm.trans hR.symm)

end GenFree

/-- **Relabelling through `freeTensorIso`** (free sequences). -/
theorem relabel_tensor {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (b : ℕ) (K L : PointedSSet.{0}) :
    (relabel σ K ▷ (seqFree b).obj L) ≫ (freeTensorIso m b K L).hom =
      (freeTensorIso n b K L).hom ≫ relabel (σ ▷ 𝔪 b) (K ⊗ L) := by
  apply (freeTensorCorep n b K L).homEquiv.injective
  change freeTensorHomEquiv n b K L _ _ = freeTensorHomEquiv n b K L _ _
  rw [freeTensorHomEquiv_apply', freeTensorHomEquiv_apply']
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  have hη := (DayFunctor.η ((seqFree m).obj K) ((seqFree b).obj L)).naturality
    ((σ, 𝟙 (𝔪 b)) : (𝔪 m, 𝔪 b) ⟶ (𝔪 n, 𝔪 b))
  have h1 : ((seqFree m).obj K).functor.map σ ▷ ((seqFree b).obj L).functor.obj (𝔪 b) ≫
      (DayFunctor.η ((seqFree m).obj K) ((seqFree b).obj L)).app (𝔪 n, 𝔪 b) =
      (DayFunctor.η ((seqFree m).obj K) ((seqFree b).obj L)).app (𝔪 m, 𝔪 b) ≫
        ((seqFree m).obj K ⊗ (seqFree b).obj L).functor.map (σ ▷ 𝔪 b) := by
    simpa [MonoidalCategory.tensorHom_id] using hη
  have hN := (freeTensorIso m b K L).hom.natTrans.naturality (σ ▷ 𝔪 b)
  rw [reassoc_of% (DayFunctor.η_app_comp_whiskerRight_natTrans_app (relabel σ K) ((seqFree b).obj L) (𝔪 n) (𝔪 b))]
  have e1 : genPair n b K L ≫ (relabel σ K).natTrans.app (𝔪 n) ▷ ((seqFree b).obj L).functor.obj (𝔪 b) =
      genPair m b K L ≫ ((seqFree m).obj K).functor.map σ ▷ ((seqFree b).obj L).functor.obj (𝔪 b) := by
    show (gen n K ⊗ₘ gen b L) ≫ _ = (gen m K ⊗ₘ gen b L) ≫ _
    rw [tensor_whisker, tensor_whisker, gen_relabel]
  rw [reassoc_of% e1, reassoc_of% h1, hN, reassoc_of% (genPair_hom m b K L),
    reassoc_of% (genPair_hom n b K L)]
  exact (gen_relabel (σ ▷ 𝔪 b) (K ⊗ L)).symm

private lemma whisker_aux {D : Type*} [Category D] {P Q M₁ M₂ N₁ N₂ V₁ V₂ : D} (w : P ⟶ Q)
    (r₁ : Q ≅ M₁) (t₁ : M₁ ≅ N₁) (c₁ : N₁ ≅ V₁) (r₂ : P ≅ M₂) (t₂ : M₂ ≅ N₂) (c₂ : N₂ ≅ V₂)
    (g : N₂ ⟶ N₁) (s : V₂ ⟶ V₁) (h1 : w ≫ (r₁ ≪≫ t₁).hom = (r₂ ≪≫ t₂).hom ≫ g)
    (h2 : g ≫ c₁.hom = c₂.hom ≫ s) :
    w ≫ (r₁ ≪≫ t₁ ≪≫ c₁).hom = (r₂ ≪≫ t₂ ≪≫ c₂).hom ≫ s := by
  simp only [Iso.trans_hom, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, h2]

/-- **Whiskering a free relabelling by `F_bL` relabels by `σ ⊕ id_b`** (free symmetric spectra). -/
theorem relabel_whisker {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (b : ℕ) (K L : PointedSSet.{0}) :
    ((freeModuleFunctor 𝕊).map (relabel σ K) ▷ (freeSpectrum b).obj L) ≫ (freeFreeIso m b K L).hom =
      (freeFreeIso n b K L).hom ≫ (freeModuleFunctor 𝕊).map (relabel (σ ▷ 𝔪 b) (K ⊗ L)) := by
  have hA := GenFree.cmpF_whisker 𝕊 (relabel σ K) ((seqFree b).obj L)
  have hB := congrArg (freeModuleFunctor 𝕊).map (relabel_tensor σ b K L)
  rw [Functor.map_comp, Functor.map_comp] at hB
  exact whisker_aux _ _ _ ((freeModuleFunctor 𝕊).mapIso (freeTensorIso m b K L)) _ _
    ((freeModuleFunctor 𝕊).mapIso (freeTensorIso n b K L)) _ _ hA hB

end StableAdams.ConnectiveComplexKTheory.SymStab.RelabelWhisker
