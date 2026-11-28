module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.WedgeNaturality
import all TauCeti.AlgebraicTopology.Singular.Contractible
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CollapseHomology
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open TauCeti

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology

variable (A B : PSpace.{u})

abbrev Product := KSpace (A.X × B.X)
abbrev Wedge : Set (Product A B) := {p | p.1 = A.pt ∨ p.2 = B.pt}
abbrev Smash := TopSmash A.pt B.pt

def quotientMap : C(Product A B, Smash A B) := ⟨TopSmash.mk, TopSmash.continuous_mk⟩

def wedgePoint : Wedge A B := ⟨(A.pt, B.pt), Or.inl rfl⟩

theorem wedge_closedHEP (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) : IsClosedHEP.{u} (Wedge A B) := by
  have h := (Bar.NDRPair.toKSpace
    (ndrProdUnionExact (ndr_of_closed_hep hA).some (ndr_of_closed_hep hB).some)).isClosedHEP
  have e : (show Set (Product A B) from coordUnion {A.pt} {B.pt}) = Wedge A B := by
    ext p
    change ((p.1 = A.pt ∧ True) ∨ (True ∧ p.2 = B.pt)) ↔ p.1 = A.pt ∨ p.2 = B.pt
    tauto
  rw [e] at h
  exact h

def collapsePairMap : TopPair.ofSubset (X := TopCat.of (Product A B)) (Wedge A B) ⟶
    TopPair.ofSubset (X := TopCat.of (Smash A B)) {smashBase A.pt B.pt} :=
  ClosedHEPCollapseHomology.pairMap (quotientMap A B) (wedgePoint A B) topSmash_mk_eq_iff

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete PUnit.{u+1}) C]

theorem isIso_collapsePairMap (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) (R : C) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (collapsePairMap A B) R k) :=
  ClosedHEPCollapseHomology.isIso_pairMap (wedge_closedHEP A B hA hB)
    (quotientMap A B) (wedgePoint A B) isQuotientMap_quot_mk topSmash_mk_eq_iff R k

def positiveHomologyIso (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) (R : C) (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (Product A B)) (Wedge A B)).singularHomology R (k + 1) ≅
      ((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of (Smash A B)) :=
  @asIso _ _ _ _ (TopPair.singularHomologyMap (collapsePairMap A B) R (k + 1))
    (isIso_collapsePairMap A B hA hB R (k + 1)) ≪≫
      (singularHomologyIsoOfSubsetSingleton R k (smashBase A.pt B.pt)).symm

theorem positiveHomologyIso_quotient (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) (R : C) (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (Product A B)) (Wedge A B)).singularHomologyπ R (k + 1) ≫
      (positiveHomologyIso A B hA hB R k).hom =
      ((singularHomologyFunctor C (k + 1)).obj R).map (TopCat.ofHom (quotientMap A B)) := by
  have h := TopPair.singularHomologyπ_naturality (collapsePairMap A B) R (k + 1)
  dsimp only [positiveHomologyIso, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  erw [← Category.assoc, ← h, Category.assoc]
  change _ ≫ (singularHomologyIsoOfSubsetSingleton R k (smashBase A.pt B.pt)).hom ≫
    (singularHomologyIsoOfSubsetSingleton R k (smashBase A.pt B.pt)).inv = _
  rw [Iso.hom_inv_id]
  erw [Category.comp_id]
  rfl

variable {A B} {A' B' : PSpace.{u}} (f : C(A.X, A'.X)) (g : C(B.X, B'.X))
  (hf : f A.pt = A'.pt) (hg : g B.pt = B'.pt)

def productPairMap : TopPair.ofSubset (X := TopCat.of (Product A B)) (Wedge A B) ⟶
    TopPair.ofSubset (X := TopCat.of (Product A' B')) (Wedge A' B') :=
  TopPair.ofHom (TopCat.ofHom (BinaryCoordinateWedge.productMap f g))
    (TopCat.ofHom (BinaryCoordinateWedge.map f g hf hg)) (by ext p; rfl)

def smashMap : C(Smash A B, Smash A' B') :=
  ⟨TopSmash.map f g hf hg, TopSmash.continuous_map f g hf hg⟩

theorem smashMap_base : smashMap f g hf hg (smashBase A.pt B.pt) = smashBase A'.pt B'.pt := by
  change TopSmash.mk (f A.pt, g B.pt) = TopSmash.mk (A'.pt, B'.pt)
  rw [hf, hg]

def smashPairMap :
    TopPair.ofSubset (X := TopCat.of (Smash A B)) {smashBase A.pt B.pt} ⟶
    TopPair.ofSubset (X := TopCat.of (Smash A' B')) {smashBase A'.pt B'.pt} :=
  TopPair.ofSubsetMap (TopCat.ofHom (smashMap f g hf hg))
    (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (smashMap_base f g hf hg)))

theorem collapsePairMap_naturality :
    productPairMap f g hf hg ≫ collapsePairMap A' B' =
      collapsePairMap A B ≫ smashPairMap f g hf hg :=
  TopPair.hom_ext_of_fst _ (by ext p; exact rfl)

end StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology
