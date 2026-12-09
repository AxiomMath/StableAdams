module

public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# Naturality of `F_n B ⊗ F_0 K ≅ F_n (B ∧ K)`

* `relFreeHom_natural` (generic): `M ⊗_R (R ⊗ Y) ≅ M ⊗ Y` is natural in the module `M` and in `Y`.
* `freeRtModIso_natural` (generic): `(R ⊗ X) ⊗ Y ≅ R ⊗ (X ⊗ Y)` is natural in `X, Y`.
* `freeTensorIso_natural`: `F^{seq}_a B ⊙ F^{seq}_b K ≅ F^{seq}_{a+b}(B ∧ K)` is natural in `B, K`.
* `freeSmashIso n B K : F_n B ⊗ F_0 K ≅ F_n (B ∧ K)` (relative smash of spectra) and
  `freeSmashIso_natural`.
-/

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

section generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

lemma ρM_natural {M M' : Mod C R} (f : M ⟶ M') : f.hom ▷ R ≫ ρM R M' = ρM R M ≫ f.hom := by
  rw [ρM, ρM, braiding_naturality_left_assoc, Category.assoc, hom_sm]

/-- `rtMod` is functorial in both variables. -/
noncomputable def rtModMap {M M' : Mod C R} (f : M ⟶ M') {Y Y' : C} (g : Y ⟶ Y') :
    rtMod R M Y ⟶ rtMod R M' Y' :=
  ((rtModFunctor R).map f).app Y ≫ ((rtModFunctor R).obj M').map g

@[simp] lemma rtModMap_hom {M M' : Mod C R} (f : M ⟶ M') {Y Y' : C} (g : Y ⟶ Y') :
    (rtModMap R f g).hom = f.hom ⊗ₘ g := by
  change f.hom ▷ Y ≫ M'.X ◁ g = _
  rw [MonoidalCategory.tensorHom_def]

/-- **`M ⊗_R (R ⊗ Y) ≅ M ⊗ Y` is natural.** -/
theorem relFreeHom_natural {M M' : Mod C R} (f : M ⟶ M') {Y Y' : C} (g : Y ⟶ Y') :
    (f ⊗ₘ (freeModuleFunctor R).map g) ≫ relFreeHom R M' Y' =
      relFreeHom R M Y ≫ rtModMap R f g := by
  apply Mod.hom_ext
  apply relπ_hom_ext R
  change relπ R M (freeModule R Y) ≫ (f ⊗ₘ (freeModuleFunctor R).map g).hom ≫
      (relFreeHom R M' Y').hom =
    relπ R M (freeModule R Y) ≫ (relFreeHom R M Y).hom ≫ (rtModMap R f g).hom
  erw [relπ_tensorHom_assoc, relπ_relFreeHom]
  rw [relπ_relFreeHom_assoc, rtModMap_hom]
  change (f.hom ⊗ₘ R ◁ g) ≫ (α_ M'.X R Y').inv ≫ ρM R M' ▷ Y' =
    ((α_ M.X R Y).inv ≫ ρM R M ▷ Y) ≫ (f.hom ⊗ₘ g)
  have e : f.hom ▷ R ≫ ρM R M' = ρM R M ≫ f.hom := ρM_natural R f
  calc (f.hom ⊗ₘ R ◁ g) ≫ (α_ M'.X R Y').inv ≫ ρM R M' ▷ Y' =
      (α_ M.X R Y).inv ≫ ((f.hom ⊗ₘ 𝟙 R) ⊗ₘ g) ≫ (ρM R M' ⊗ₘ 𝟙 Y') := by
        rw [← id_tensorHom, associator_inv_naturality_assoc]; simp only [tensorHom_id]
    _ = (α_ M.X R Y).inv ≫ ((ρM R M ≫ f.hom) ⊗ₘ g) := by
        rw [tensorHom_comp_tensorHom, tensorHom_id, e, Category.comp_id]
    _ = _ := by
        simp only [Category.assoc, MonoidalCategory.tensorHom_def, comp_whiskerRight]

/-- **`(R ⊗ X) ⊗ Y ≅ R ⊗ (X ⊗ Y)` is natural.** -/
theorem freeRtModIso_natural {X X' Y Y' : C} (x : X ⟶ X') (y : Y ⟶ Y') :
    rtModMap R ((freeModuleFunctor R).map x) y ≫ (freeRtModIso R X' Y').hom =
      (freeRtModIso R X Y).hom ≫ (freeModuleFunctor R).map (x ⊗ₘ y) := by
  apply Mod.hom_ext
  change (rtModMap R ((freeModuleFunctor R).map x) y).hom ≫ (α_ R X' Y').hom =
    (α_ R X Y).hom ≫ R ◁ (x ⊗ₘ y)
  rw [rtModMap_hom]
  change (R ◁ x ⊗ₘ y) ≫ (α_ R X' Y').hom = (α_ R X Y).hom ≫ R ◁ (x ⊗ₘ y)
  rw [← id_tensorHom, associator_naturality, id_tensorHom]

end generic

section free

variable {a b : ℕ} {B B' K K' : PointedSSet.{0}}

lemma freeTensorIso_spec (a b : ℕ) (B K : PointedSSet.{0}) :
    freeTensorHomEquiv a b B K _ (freeTensorIso a b B K).hom =
      (seqFreeCorep (a + b) (B ⊗ K)).homEquiv (𝟙 _) := by
  change (freeTensorCorep a b B K).homEquiv ((freeTensorCorep a b B K).homEquiv.symm
    ((seqFreeCorep (a + b) (B ⊗ K)).homEquiv (𝟙 _))) = _
  exact Equiv.apply_symm_apply _ _

lemma freeTensorHomEquiv_apply' (a b : ℕ) (B K : PointedSSet.{0}) (H : SymmetricSequence.{0})
    (φ : (fX a B) ⊗ (fY b K) ⟶ H) :
    freeTensorHomEquiv a b B K H φ =
      genPair a b B K ≫ (DayFunctor.η _ _).app (𝔪 a, 𝔪 b) ≫ φ.natTrans.app (𝔪 a ⊗ 𝔪 b) := rfl

@[reassoc]
lemma η_tensorHom_app {X X' Y Y' : SymmetricSequence.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (x y : FiniteBijection) :
    (DayFunctor.η X Y).app (x, y) ≫ (f ⊗ₘ g).natTrans.app (x ⊗ y) =
      (f.natTrans.app x ⊗ₘ g.natTrans.app y) ≫ (DayFunctor.η X' Y').app (x, y) := by
  rw [MonoidalCategory.tensorHom_def, DayFunctor.comp_natTrans, NatTrans.comp_app,
    DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc,
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app, ← Category.assoc, ← MonoidalCategory.tensorHom_def]

lemma seqFree_map_app' (n : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) (c : FiniteBijection) :
    ((seqFree n).map j).natTrans.app c =
      Sigma.desc fun h => j ≫ Sigma.ι (fun _ : 𝔪 n ⟶ c => L) h := rfl

lemma ι_seqFree_map (n : ℕ) {K L : PointedSSet.{0}} (j : K ⟶ L) (c : FiniteBijection)
    (h : 𝔪 n ⟶ c) :
    Sigma.ι (fun _ : 𝔪 n ⟶ c => K) h ≫ ((seqFree n).map j).natTrans.app c =
      j ≫ Sigma.ι (fun _ : 𝔪 n ⟶ c => L) h := by
  rw [seqFree_map_app']
  exact Sigma.ι_desc _ _

lemma genPair_map (bb : B ⟶ B') (kk : K ⟶ K') :
    genPair a b B K ≫ (((seqFree a).map bb).natTrans.app (𝔪 a) ⊗ₘ
        ((seqFree b).map kk).natTrans.app (𝔪 b)) = (bb ⊗ₘ kk) ≫ genPair a b B' K' := by
  change (Sigma.ι (fun _ : 𝔪 a ⟶ 𝔪 a => B) (𝟙 _) ⊗ₘ Sigma.ι (fun _ : 𝔪 b ⟶ 𝔪 b => K) (𝟙 _)) ≫
      (((seqFree a).map bb).natTrans.app (𝔪 a) ⊗ₘ ((seqFree b).map kk).natTrans.app (𝔪 b)) =
    (bb ⊗ₘ kk) ≫ (Sigma.ι (fun _ : 𝔪 a ⟶ 𝔪 a => B') (𝟙 _) ⊗ₘ
      Sigma.ι (fun _ : 𝔪 b ⟶ 𝔪 b => K') (𝟙 _))
  exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
    (ι_seqFree_map a bb (𝔪 a) (𝟙 _)) (ι_seqFree_map b kk (𝔪 b) (𝟙 _))).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- **Naturality of `F^{seq}_a B ⊙ F^{seq}_b K ≅ F^{seq}_{a+b}(B ∧ K)`.** -/
theorem freeTensorIso_natural (bb : B ⟶ B') (kk : K ⟶ K') :
    ((seqFree a).map bb ⊗ₘ (seqFree b).map kk) ≫ (freeTensorIso a b B' K').hom =
      (freeTensorIso a b B K).hom ≫ (seqFree (a + b)).map (bb ⊗ₘ kk) := by
  apply (freeTensorHomEquiv a b B K _).injective
  have hR : freeTensorHomEquiv a b B K _ ((freeTensorIso a b B K).hom ≫
      (seqFree (a + b)).map (bb ⊗ₘ kk)) = (bb ⊗ₘ kk) ≫ (seqFreeAdj (a + b)).unit.app (B' ⊗ K') := by
    rw [freeTensorHomEquiv_comp, freeTensorIso_spec]
    change (seqFreeAdj (a + b)).homEquiv _ _ (𝟙 _) ≫
      (evSeq (a + b)).map ((seqFree (a + b)).map (bb ⊗ₘ kk)) = _
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    exact ((seqFreeAdj (a + b)).unit.naturality (bb ⊗ₘ kk)).symm
  have h1 := freeTensorIso_spec a b B' K'
  rw [freeTensorHomEquiv_apply'] at h1
  have hL : freeTensorHomEquiv a b B K _ (((seqFree a).map bb ⊗ₘ (seqFree b).map kk) ≫
      (freeTensorIso a b B' K').hom) = (bb ⊗ₘ kk) ≫ (seqFreeAdj (a + b)).unit.app (B' ⊗ K') := by
    rw [freeTensorHomEquiv_apply']
    change genPair a b B K ≫ (DayFunctor.η _ _).app (𝔪 a, 𝔪 b) ≫
      ((seqFree a).map bb ⊗ₘ (seqFree b).map kk).natTrans.app (𝔪 a ⊗ 𝔪 b) ≫
        (freeTensorIso a b B' K').hom.natTrans.app (𝔪 a ⊗ 𝔪 b) = _
    rw [η_tensorHom_app_assoc, reassoc_of% genPair_map, h1]
    change (bb ⊗ₘ kk) ≫ (seqFreeAdj (a + b)).homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  rw [hL, hR]

end free

/-- **`F_n B ⊗ F_0 K ≅ F_n (B ∧ K)`** for the relative smash of spectra. -/
noncomputable def freeSmashIso (n : ℕ) (B K : PointedSSet.{0}) :
    (freeSpectrum n).obj B ⊗ (freeSpectrum 0).obj K ≅ (freeSpectrum n).obj (B ⊗ K) :=
  relFreeIso 𝕊 ((freeSpectrum n).obj B) ((seqFree 0).obj K) ≪≫
    freeRtModIso 𝕊 ((seqFree n).obj B) ((seqFree 0).obj K) ≪≫
      (freeModuleFunctor 𝕊).mapIso (freeTensorIso n 0 B K)

set_option maxHeartbeats 3000000 in
/-- **Naturality of `F_n B ⊗ F_0 K ≅ F_n (B ∧ K)`.** -/
theorem freeSmashIso_natural (n : ℕ) {B B' K K' : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ K') :
    ((freeSpectrum n).map v ⊗ₘ (freeSpectrum 0).map j) ≫ (freeSmashIso n B' K').hom =
      (freeSmashIso n B K).hom ≫ (freeSpectrum n).map (v ⊗ₘ j) := by
  have e1 := relFreeHom_natural 𝕊 ((freeSpectrum n).map v) ((seqFree 0).map j)
  have e2 := freeRtModIso_natural 𝕊 ((seqFree n).map v) ((seqFree 0).map j)
  have e3 := congrArg (freeModuleFunctor 𝕊).map (freeTensorIso_natural (a := n) (b := 0) v j)
  simp only [Functor.map_comp] at e3
  change ((freeSpectrum n).map v ⊗ₘ (freeModuleFunctor 𝕊).map ((seqFree 0).map j)) ≫
      (relFreeHom 𝕊 ((freeSpectrum n).obj B') ((seqFree 0).obj K') ≫
        (freeRtModIso 𝕊 ((seqFree n).obj B') ((seqFree 0).obj K')).hom ≫
          (freeModuleFunctor 𝕊).map (freeTensorIso n 0 B' K').hom) =
    (relFreeHom 𝕊 ((freeSpectrum n).obj B) ((seqFree 0).obj K) ≫
        (freeRtModIso 𝕊 ((seqFree n).obj B) ((seqFree 0).obj K)).hom ≫
          (freeModuleFunctor 𝕊).map (freeTensorIso n 0 B K).hom) ≫
      (freeModuleFunctor 𝕊).map ((seqFree n).map (v ⊗ₘ j))
  let r := relFreeHom 𝕊 ((freeSpectrum n).obj B) ((seqFree 0).obj K)
  let t := (freeRtModIso 𝕊 ((seqFree n).obj B) ((seqFree 0).obj K)).hom
  let u := (freeModuleFunctor 𝕊).map (freeTensorIso n 0 B K).hom
  let t' := (freeRtModIso 𝕊 ((seqFree n).obj B') ((seqFree 0).obj K')).hom
  let u' := (freeModuleFunctor 𝕊).map (freeTensorIso n 0 B' K').hom
  have h1 := congrArg (fun φ => φ ≫ t' ≫ u') e1
  have h2 := congrArg (fun φ => r ≫ φ ≫ u') e2
  have h3 := congrArg (fun φ => r ≫ t ≫ φ) e3
  exact (Category.assoc _ _ _).symm.trans (h1.trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (Category.assoc _ _ _).symm).trans (h2.trans
      ((congrArg (r ≫ ·) (Category.assoc _ _ _)).trans (h3.trans
        ((congrArg (r ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))))))

end StableAdams.SectionedFibrationClassification.SymSp
