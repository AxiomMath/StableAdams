module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
public import Mathlib.Tactic.TypeStar
public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockAssociativity
public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private theorem pushByEntry_sameTag {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    {k n m : ℕ} (X Y : Fin k → C) (π : Fin k → Fin (n + 1))
    (a : ∀ i, X i ⟶ Y i) (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0)
    (i : Fin m) :
    pushMap f hf (A := ⟨k, π, X⟩) (B := ⟨k, π, Y⟩)
      (fun j ↦ mapFam a (fibL π j.succ)) i =
        mapFam a (fibL (fun j ↦ f (π j)) i.succ) := by
  let J := blkL f i
  let H := perm_blk π f hf i
  let B := fun j : Fin n ↦ fibL π j.succ
  have h : blockMap X B B (fun j ↦ mapFam a (B j)) J = mapFam a (J.flatMap B) := by
    unfold blockMap
    rw [← Category.assoc, ← flatIso_natural X B a J, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  change permMap X H.symm ≫ blockMap X B B (fun j ↦ mapFam a (B j)) J ≫
    permMap Y H = _
  rw [h, permMap_natural, ← Category.assoc,
    permMap_symm_comp X (nodup_flat π _ (nodup_blkL f i)) H, Category.id_comp]

section Binary

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

private def binaryFamMap (D U : C) : SObj C 2 := ⟨2, ![1, 2], ![D, U]⟩

private def binaryRightMapEntry (D U V : C) (f : U ⟶ V)
    (i : Fin 2) : (binaryFamMap D U).X i ⟶ (binaryFamMap D V).X i := by
  refine Fin.cases (motive := fun i ↦ (binaryFamMap D U).X i ⟶ (binaryFamMap D V).X i) (𝟙 D) ?_ i
  intro j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact f

private def binaryRightMap (D U V : C) (f : U ⟶ V) : binaryFamMap D U ⟶ binaryFamMap D V :=
  fun i ↦ mapFam (binaryRightMapEntry D U V f) (blks (binaryFamMap D U) i)

private abbrev binaryFoldMap : SObj C 2 ⥤ SObj C 1 :=
  push fold2.{1}.down.1 fold2.{1}.down.2

private theorem binaryFold_fibRightMap (D U V : C) (f : U ⟶ V) :
    (fib1 (C := C)).map (binaryFoldMap.map (binaryRightMap D U V f)) =
      D ◁ (f ▷ 𝟙_ C) := by
  have h := pushByEntry_sameTag (binaryFamMap D U).X (binaryFamMap D V).X (binaryFamMap D U).π
    (binaryRightMapEntry D U V f) fold2.{1}.down.1 fold2.{1}.down.2 (0 : Fin 1)
  refine h.trans ?_
  change 𝟙 D ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ C)) = D ◁ (f ▷ 𝟙_ C)
  rw [id_tensorHom, tensorHom_id]

private def binaryFibreIsoMap (D U : C) :
    (fib1 (C := C)).obj (binaryFoldMap.obj (binaryFamMap D U)) ≅ D ⊗ U :=
  whiskerLeftIso D (ρ_ U)

private theorem binaryFibreIsoMap_natural (D U V : C) (f : U ⟶ V) :
    (fib1 (C := C)).map (binaryFoldMap.map (binaryRightMap D U V f)) ≫
      (binaryFibreIsoMap D V).hom = (binaryFibreIsoMap D U).hom ≫ D ◁ f := by
  rw [binaryFold_fibRightMap]
  change (D ◁ (f ▷ 𝟙_ C)) ≫ (D ◁ (ρ_ V).hom) = (D ◁ (ρ_ U).hom) ≫ D ◁ f
  exact ((tensorLeft D).map_comp _ _).symm.trans
    ((congrArg (tensorLeft D).map (rightUnitor_naturality f)).trans ((tensorLeft D).map_comp _ _))

end Binary

def pairRightMap (D U V : CofSp) (f : U ⟶ V) : pairFam D U ⟶ pairFam D V :=
  binaryRightMap D U V f

theorem fold_pairRightMap (D U V : CofSp) (f : U ⟶ V) :
    (fib1 (C := CofSp)).map ((pushA fold2).map (pairRightMap D U V f)) =
      D ◁ (f ▷ 𝟙_ CofSp) :=
  binaryFold_fibRightMap D U V f

private abbrev foldFam (D U : CofSp) := (pushA fold2).obj (pairFam D U)

def foldFibreIsoMap (D U : CofSp) : (fib1 (C := CofSp)).obj (foldFam D U) ≅ D ⊗ U :=
  binaryFibreIsoMap D U

theorem foldFibreIso_natural_map (D U V : CofSp) (f : U ⟶ V) :
    (fib1 (C := CofSp)).map ((pushA fold2).map (pairRightMap D U V f)) ≫ (foldFibreIsoMap D V).hom =
      (foldFibreIsoMap D U).hom ≫ D ◁ f :=
  binaryFibreIsoMap_natural D U V f

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
