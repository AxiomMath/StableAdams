module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.SegalFunctor
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockAssociativity
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.SingletonFlatten
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private theorem receiverFlat_cancel_inv {n m : ℕ} (Y : Fin n → C)
    (d : Fin (n + 1) → Fin (m + 1)) (h : d 0 = 0) (j : Fin m) :
    let J := blkL d j
    let B := fun k : Fin n ↦ fibL Fin.succ k.succ
    mapFam (fun k ↦ (sgl Y k).inv) J ≫ (flatIso Y B J).inv ≫
      permMap Y (perm_blk Fin.succ d h j) = 𝟙 (tensorFam Y J) := by
  intro J B
  let a := flatIso Y B J
  let b := mapFamIso (fun k ↦ sgl Y k) J
  have hc := flatIso_receiver_singleton_cancel Y J
  let e : J.flatMap B = J := by
    induction J with
    | nil => rfl
    | cons k l ih =>
      change B k ++ l.flatMap B = k :: l
      rw [show B k = [k] from fib_succ k, List.singleton_append, ih]
  have hIso : a ≪≫ b = eqToIso (congrArg (tensorFam Y) e) := Iso.ext hc
  have hInv : b.inv ≫ a.inv = eqToHom (congrArg (tensorFam Y) e.symm) :=
    congrArg Iso.inv hIso
  have hPerm : permMap Y (perm_blk Fin.succ d h j) = eqToHom (congrArg (tensorFam Y) e) :=
    permMap_eqToHom Y _ e (nodup_flat Fin.succ J (nodup_blkL d j))
  change b.inv ≫ a.inv ≫ permMap Y (perm_blk Fin.succ d h j) = _
  rw [← Category.assoc, hInv, hPerm]
  exact eqToHom_trans (congrArg (tensorFam Y) e.symm) (congrArg (tensorFam Y) e)

theorem receiverPushBlock_stripped {n m : ℕ} (U : SObj C n) (Y : Fin n → C)
    (F : ∀ j, tensorFam U.X (fibL U.π j.succ) ⟶ Y j)
    (d : Fin (n + 1) → Fin (m + 1)) (h : d 0 = 0) (j : Fin m) :
    (push d h).map
      (show U ⟶ (⟨n, Fin.succ, Y⟩ : SObj C n) from fun k ↦ F k ≫ (sgl Y k).inv) j =
    permMap U.X (perm_blk U.π d h j).symm ≫
      (flatIso U.X (fun k ↦ fibL U.π k.succ) (blkL d j)).hom ≫ mapFam F (blkL d j) := by
  let B := fun k : Fin n ↦ fibL U.π k.succ
  let L := fun k : Fin n ↦ fibL Fin.succ k.succ
  let J := blkL d j
  let H := fun k : Fin n ↦ (sgl Y k).inv
  change permMap U.X (perm_blk U.π d h j).symm ≫
    blockMap U.X B L (fun k ↦ F k ≫ H k) J ≫ permMap Y (perm_blk Fin.succ d h j) = _
  simp only [blockMap, Category.assoc, mapFam_comp F H J]
  rw [receiverFlat_cancel_inv Y d h j]
  exact congrArg (fun f ↦ permMap U.X (perm_blk U.π d h j).symm ≫
    (flatIso U.X B J).hom ≫ f) (Category.comp_id (mapFam F J))

end StableAdams.EvenPicardSpectrum.MayRectification
