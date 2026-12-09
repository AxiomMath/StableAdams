module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProductBraiding
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality

@[expose] public section

/-!
# Associativity of `freeTensorIso` on generators

For free symmetric sequences `F_a B, F_b K, F_c L` (`fX`, `fY`) and the comparison
`freeTensorIso a b B K : F_a B ⊗ F_b K ≅ F_{a+b}(B ∧ K)`:

* `gen_inv`: `gen ≫ (freeTensorIso a b B K)⁻¹ = genPair ≫ η`;
* **`freeTensorHomEquiv_assoc`**: the generator value of
  `(ffi(a,b)⁻¹ ▷ F_c L) ≫ α ≫ (F_a B ◁ ffi(b,c)) ≫ ffi(a,b+c)` is
  `α_{B,K,L} ≫ gen ≫ F_{a+(b+c)}(B ∧ (K ∧ L))(α_{𝔪a,𝔪b,𝔪c}⁻¹)` (the Day associator on the units,
  TauCeti `η_app_whiskerRight_comp_η_app_comp_associator_hom_natTrans_app`).
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssoc

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk

lemma gen_inv (a b : ℕ) (B K : PointedSSet.{0}) :
    gen (a + b) (B ⊗ K) ≫ (freeTensorIso a b B K).inv.natTrans.app (𝔪 a ⊗ 𝔪 b) =
      genPair a b B K ≫ (DayFunctor.η _ _).app (𝔪 a, 𝔪 b) := by
  rw [← genPair_hom a b B K, Category.assoc, Category.assoc, ← NatTrans.comp_app,
    ← DayFunctor.comp_natTrans, Iso.hom_inv_id]
  simp

lemma genPair_eq (a b : ℕ) (B K : PointedSSet.{0}) : genPair a b B K = gen a B ⊗ₘ gen b K := rfl

/-- **Associativity on the generator.** -/
theorem freeTensorHomEquiv_assoc (a b c : ℕ) (B K L : PointedSSet.{0}) :
    freeTensorHomEquiv (a + b) c (B ⊗ K) L _
        (((freeTensorIso a b B K).inv ▷ fY c L) ≫ (α_ (fX a B) (fY b K) (fY c L)).hom ≫
          (fX a B ◁ (freeTensorIso b c K L).hom) ≫ (freeTensorIso a (b + c) B (K ⊗ L)).hom) =
      (α_ B K L).hom ≫ gen (a + (b + c)) (B ⊗ (K ⊗ L)) ≫
        ((seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L))).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv := by
  rw [freeTensorHomEquiv_apply']
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [genPair_eq, DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc, ← Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  erw [gen_inv a b B K]
  rw [← Category.comp_id (gen c L), ← tensorHom_comp_tensorHom, tensorHom_id, Category.assoc]
  have hA : (DayFunctor.η (fX a B) (fY b K)).app (𝔪 a, 𝔪 b) ▷ (fY c L).functor.obj (𝔪 c) ≫
      (DayFunctor.η (fX a B ⊗ fY b K) (fY c L)).app (𝔪 (a + b), 𝔪 c) ≫
        (α_ (fX a B) (fY b K) (fY c L)).hom.natTrans.app (𝔪 (a + b) ⊗ 𝔪 c) =
      (α_ _ _ _).hom ≫ (fX a B).functor.obj (𝔪 a) ◁ (DayFunctor.η (fY b K) (fY c L)).app (𝔪 b, 𝔪 c) ≫
        (DayFunctor.η (fX a B) (fY b K ⊗ fY c L)).app (𝔪 a, 𝔪 b ⊗ 𝔪 c) ≫
          (fX a B ⊗ fY b K ⊗ fY c L).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv :=
    DayFunctor.η_app_whiskerRight_comp_η_app_comp_associator_hom_natTrans_app _ _ _ _ _ _
  rw [reassoc_of% hA]
  have hN1 : (fX a B ⊗ fY b K ⊗ fY c L).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv ≫
      (fX a B ◁ (freeTensorIso b c K L).hom).natTrans.app (𝔪 (a + b) ⊗ 𝔪 c) =
      (fX a B ◁ (freeTensorIso b c K L).hom).natTrans.app (𝔪 a ⊗ (𝔪 b ⊗ 𝔪 c)) ≫
        (fX a B ⊗ (seqFree (b + c)).obj (K ⊗ L)).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv :=
    (fX a B ◁ (freeTensorIso b c K L).hom).natTrans.naturality _
  have hN2 : (fX a B ⊗ (seqFree (b + c)).obj (K ⊗ L)).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv ≫
      (freeTensorIso a (b + c) B (K ⊗ L)).hom.natTrans.app (𝔪 (a + b) ⊗ 𝔪 c) =
      (freeTensorIso a (b + c) B (K ⊗ L)).hom.natTrans.app (𝔪 a ⊗ (𝔪 b ⊗ 𝔪 c)) ≫
        ((seqFree (a + (b + c))).obj (B ⊗ (K ⊗ L))).functor.map (α_ (𝔪 a) (𝔪 b) (𝔪 c)).inv :=
    (freeTensorIso a (b + c) B (K ⊗ L)).hom.natTrans.naturality _
  have hW := DayFunctor.η_app_comp_whiskerLeft_natTrans_app (fX a B) (freeTensorIso b c K L).hom
    (𝔪 a) (𝔪 b ⊗ 𝔪 c)
  have hg1 : (genPair a b B K ⊗ₘ gen c L) ≫ (α_ _ _ _).hom =
      (α_ B K L).hom ≫ (gen a B ⊗ₘ (gen b K ⊗ₘ gen c L)) := by
    rw [genPair_eq]; exact associator_naturality _ _ _
  have hBC : (gen b K ⊗ₘ gen c L) ≫ (DayFunctor.η (fY b K) (fY c L)).app (𝔪 b, 𝔪 c) ≫
      (freeTensorIso b c K L).hom.natTrans.app (𝔪 b ⊗ 𝔪 c) = gen (b + c) (K ⊗ L) := by
    rw [← genPair_eq]; exact genPair_hom b c K L
  have hABC : (gen a B ⊗ₘ gen (b + c) (K ⊗ L)) ≫
      (DayFunctor.η (fX a B) ((seqFree (b + c)).obj (K ⊗ L))).app (𝔪 a, 𝔪 b ⊗ 𝔪 c) ≫
        (freeTensorIso a (b + c) B (K ⊗ L)).hom.natTrans.app (𝔪 a ⊗ (𝔪 b ⊗ 𝔪 c)) =
      gen (a + (b + c)) (B ⊗ (K ⊗ L)) := genPair_hom a (b + c) B (K ⊗ L)
  rw [reassoc_of% hN1, reassoc_of% hW, hN2, reassoc_of% hg1]
  congr 1
  rw [← id_tensorHom, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, Category.assoc, hBC, reassoc_of% hABC]


end StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssoc
