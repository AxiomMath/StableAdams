module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Wedge
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all TauCeti.AlgebraicTopology.Singular.Contractible
import all TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import all TauCeti.Topology.Category.TopPair
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.ClosedHEPRelativeHomology
public import TauCeti.AlgebraicTopology.Singular.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open TauCeti

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge

variable (A B : PSpace.{u})
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
  [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [T2Space A.X] [T2Space B.X]

def attachmentPairMap : attachPair (pairs A B hA hB) (pointMaps A B) ⟶
    TopPair.ofSubset (X := TopCat.of (Wedge A B)) {base A B} :=
  TopPair.ofHom (TopCat.ofHom (homeo A B hA hB))
    (TopCat.ofHom (ContinuousMap.const _ ⟨base A B, rfl⟩)) (by ext x; cases x; rfl)

instance isIso_attachmentPairMap : IsIso (attachmentPairMap A B hA hB) := by
  have : IsIso (TopPair.Hom.fst (attachmentPairMap A B hA hB)) :=
    (TopCat.isoOfHomeo (X := TopCat.of (Attachment A B hA hB))
      (Y := TopCat.of (Wedge A B)) (homeo A B hA hB)).isIso_hom
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  rintro ⟨y, hy⟩
  exact ⟨.unit, Subtype.ext hy.symm⟩

def axisPairMap (i : Index.{u}) :
    TopPair.ofSubset (X := TopCat.of (family A B i).X) {(family A B i).pt} ⟶
    TopPair.ofSubset (X := TopCat.of (Wedge A B)) {base A B} :=
  TopPair.ofSubsetMap (TopCat.ofHom (axis A B i))
    (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (axis_base A B i)))

theorem cellMap_attachmentPairMap (i : Index.{u}) :
    cellMap (pairs A B hA hB) (pointMaps A B) i ≫ attachmentPairMap A B hA hB =
      axisPairMap A B i :=
  TopPair.hom_ext_of_fst _ (by ext x; exact rfl)

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete Index.{u}) C] (R : C) (k : ℕ)

abbrev factorHomology (i : Index.{u}) :=
  ((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of (family A B i).X)

def positiveHomologyIso : (∐ factorHomology A B R k) ≅
    ((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of (Wedge A B)) :=
  Sigma.mapIso (fun i ↦ singularHomologyIsoOfSubsetSingleton R k (family A B i).pt) ≪≫
    attachIso (pairs A B hA hB) (pointMaps A B) R (k + 1) ≪≫
    asIso (TopPair.singularHomologyMap (attachmentPairMap A B hA hB) R (k + 1)) ≪≫
    (singularHomologyIsoOfSubsetSingleton R k (base A B)).symm

theorem ι_positiveHomologyIso_hom (i : Index.{u}) :
    Sigma.ι (factorHomology A B R k) i ≫ (positiveHomologyIso A B hA hB R k).hom =
      ((singularHomologyFunctor C (k + 1)).obj R).map (TopCat.ofHom (axis A B i)) := by
  change Sigma.ι (factorHomology A B R k) i ≫
    (Sigma.mapIso (fun i ↦ singularHomologyIsoOfSubsetSingleton R k (family A B i).pt)).hom ≫
    (attachIso (pairs A B hA hB) (pointMaps A B) R (k + 1)).hom ≫
    TopPair.singularHomologyMap (attachmentPairMap A B hA hB) R (k + 1) ≫
    (singularHomologyIsoOfSubsetSingleton R k (base A B)).inv = _
  erw [Sigma.ι_mapIso_hom_assoc]
  erw [ι_attachIso_hom_assoc]
  erw [← TopPair.singularHomologyMap_comp_assoc]
  erw [cellMap_attachmentPairMap]
  erw [← singularHomologyIsoOfSubsetSingleton_hom_naturality_assoc R k (axis A B i)
    (axis_base A B i)]
  rw [Iso.hom_inv_id, Category.comp_id]

end StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge
