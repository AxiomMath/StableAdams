module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedLevel
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberChart
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.BlockComp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem paste_two_cut_casts {C : Type*} [Category C] {A B D E F Z : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (e : B ⟶ E) (f : E ⟶ F) (g : F ⟶ Z)
    (h : b ≫ c = e) : a ≫ b ≫ c ≫ f ≫ g = a ≫ e ≫ f ≫ g := by
  rw [← Category.assoc b, h]

private theorem paste_spectrum_cut_chart {C : Type*} [Category C] {A B D E V Z : C}
    (g : A ⟶ B) (a : B ⟶ D) (b : D ⟶ E) (c : E ⟶ Z) (r : A ⟶ V)
    (s : V ⟶ D) (t : V ⟶ E) (v : B ⟶ Z)
    (hv : v = a ≫ b ≫ c) (ha : r ≫ s = g ≫ a) (hb : t = s ≫ b) :
    g ≫ v = r ≫ t ≫ c := by
  rw [hv, hb, Category.assoc s, ← Category.assoc g, ← ha, Category.assoc]

private theorem cancel_cut_permutation {C : Type*} [Category C] {A B Z : C}
    (a : A ⟶ B) (b : B ⟶ A) (f : B ⟶ Z) (g : A ⟶ Z)
    (h : b ≫ a = 𝟙 B) (w : a ≫ f = g) : f = b ≫ g := by
  rw [← w, ← Category.assoc, h, Category.id_comp]

set_option maxHeartbeats 750000 in
theorem nativeMaySpectrumCut_composition {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let β := α ≫ θ
    let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
    let J := blkL e.down.1 j
    let L := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
    let L' := fibL (fun k ↦ e.down.1 (d.down.1 k.succ)) j.succ
    let A := (nativeMayChartedTuple X s).X
    let a := eqToHom (congrArg (tensorFam A) (nativeMayTwoStep_fiberList X θ α s j).symm)
    let c := eqToHom (congrArg (nativeChartedSlot X t) (nativeMayTwoStep_targetRank X θ α s j).symm)
    a ≫ nativeMayChartedFiber X β s j ≫ c =
      permMap A (perm_blk (fun k ↦ d.down.1 k.succ) e.down.1 e.down.2 j).symm ≫
        (flatIso A B J).hom ≫ mapFam (nativeMayChartedFiber X θ s) J ≫
        nativeMayChartedFiber X α s₁ j := by
  intro s₁ d e β B J L L' A a c
  let D := fun i ↦ nativePowerCotensor X r (nativeMaySlotRank X s₁ i)
  let Y := fun i ↦ nativePowerCotensor X q (nativeMaySlotRank X s i)
  let Z := fun i ↦ nativePowerCotensor X t i
  let τ := nativeMayTwoStep_targetRank X θ α s j
  let ε := (nativeMayTwoStep_fiberList X θ α s j).symm
  let f := fun i ↦ nativePointedFiber X θ s i
  let g := nativePointedFiber X α s₁ j
  let F := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  let v := eqToHom (congrArg (fun l ↦ orderedTensor (l.map Y)) ε) ≫
    nativePointedFiber X β s j ≫ eqToHom (congrArg Z τ.symm)
  let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (StableAdams.SequentialMappingCone.OperadicTensor.slotOrderIso _ j)
  let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := 0) d.down.1 0 H
  let p := perm_blk (fun k ↦ d.down.1 k.succ) e.down.1 e.down.2 j
  let hL := mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j
  have hV : nativeIndexedWord Y w (J.flatMap B) ≫
      eqToHom (congrArg (fun l ↦ orderedTensor (l.map Y)) hL) ≫ v =
        indexedPointedFlat Y B J ≫ indexedPointedMap f J ≫ g := by
    have h := nativePointedCut_composition X θ α s j
    let E := fun l : List (Fin (ULift.down (mayOperatorBarFirstTag X s)).n) ↦
      orderedTensor (l.map Y)
    have hcast : eqToHom (congrArg E hL) ≫ eqToHom (congrArg E ε) =
      eqToHom (congrArg E (hL.trans ε)) := eqToHom_trans _ _
    exact (paste_two_cut_casts (C := PtSSet.{0}) (nativeIndexedWord Y w (J.flatMap B))
      (eqToHom (congrArg E hL)) (eqToHom (congrArg E ε)) _
      (nativePointedFiber X β s j) (eqToHom (congrArg Z τ.symm)) hcast).trans h
  have h₁ := nativeSpectrumBlockComp_perm Y B D J w p (nodup_flat _ _ (nodup_blkL e.down.1 j)) hL f v g hV
  have h₂ : ∀ i, indexedSpectrumChart Y (B i) ≫ asCofSpectrumMap (f i) = nativeMayChartedFiber X θ s i :=
    fun i ↦ (nativeMayChartedFiber_spectrum X θ s i).symm
  have h₃ : indexedSpectrumChart D J ≫ asCofSpectrumMap g = nativeMayChartedFiber X α s₁ j :=
    (nativeMayChartedFiber_spectrum X α s₁ j).symm
  have h₄ := indexedSpectrumChart_cast Y ε
  have h₅ : F.map (eqToHom (congrArg Z τ.symm)) = c := eqToHom_map F _
  have h₆ : indexedSpectrumChart Y L' ≫ asCofSpectrumMap v = a ≫ nativeMayChartedFiber X β s j ≫ c := by
    have hf := nativeMayChartedFiber_spectrum X β s j
    let c₁ := eqToHom (congrArg (fun l ↦ orderedTensor (l.map Y)) ε)
    let h₁ := nativePointedFiber X β s j
    let c₂ := eqToHom (congrArg Z τ.symm)
    have hM : F.map v = F.map c₁ ≫ F.map h₁ ≫ F.map c₂ :=
      (F.map_comp c₁ (h₁ ≫ c₂)).trans (congrArg (F.map c₁ ≫ ·) (F.map_comp h₁ c₂))
    have hM' := hM.trans (congrArg (fun u ↦ F.map c₁ ≫ F.map h₁ ≫ u) h₅)
    exact paste_spectrum_cut_chart (C := CofSp) (indexedSpectrumChart Y L') (F.map c₁)
      (F.map h₁) c a (indexedSpectrumChart Y L) (nativeMayChartedFiber X β s j)
      (F.map v) hM' h₄ hf
  rw [funext h₂, h₃] at h₁
  have hcut := (congrArg (permMap (asCofSpectrum ∘ Y) p ≫ ·) h₆).symm.trans h₁
  have hP := permMap_symm_comp A (nodup_flat _ _ (nodup_blkL e.down.1 j)) p
  exact cancel_cut_permutation (C := CofSp) (permMap A p) (permMap A p.symm) _ _ hP hcut

end StableAdams.EvenPicardSpectrum.MayRectification
