module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientSmash
public import StableAdams.Topology.CWComplex.Abstract.Attachment
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.CylinderQuotient
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RelativeCW
import StableAdams.Topology.CWComplex.Skeleton.CellQuotientSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

section QuotientCW

variable {A B : TopCat.{0}} {j : A ⟶ B} (c : TopCat.RelativeCWComplex j)

abbrev quotientAttach :=
  CatAttach (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
    (X := PUnit.{1}) (fun _ ↦ ContinuousMap.const _ PUnit.unit)

def quotientAttachToQuot : C(quotientAttach c, quot B (Set.range j)) :=
  catAttachDesc _ _ (ContinuousMap.const _ (quotPt _ _)) (fun _ ↦ (quotMap _ _).hom)
    (fun _ z ↦ quotMap_mem _ _ _ ⟨z, rfl⟩)

def quotToQuotientAttach : C(quot B (Set.range j), quotientAttach c) :=
  ⟨Pushout.desc
      (catInCell (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
        (fun _ ↦ ContinuousMap.const _ PUnit.unit) PUnit.unit)
      (catInBase (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
        (fun _ ↦ ContinuousMap.const _ PUnit.unit))
      (by
        rintro ⟨b, a, rfl⟩
        exact catInCell_j (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
          (fun _ ↦ ContinuousMap.const _ PUnit.unit) PUnit.unit a),
    Pushout.continuous_of
      (catInCell (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
        (fun _ ↦ ContinuousMap.const _ PUnit.unit) PUnit.unit).continuous
      (catInBase (j := fun _ : PUnit.{1} ↦ j) (isEmbedding_of_relCW fun _ ↦ c)
        (fun _ ↦ ContinuousMap.const _ PUnit.unit)).continuous⟩

def quotientAttachHomeo : quotientAttach c ≃ₜ quot B (Set.range j) where
  toFun := quotientAttachToQuot c
  invFun := quotToQuotientAttach c
  left_inv z := by
    induction z using Pushout.ind with
    | hB z => rcases z with ⟨⟨⟩, b⟩; rfl
    | hX z => rfl
  right_inv z := by
    induction z using Pushout.ind with
    | hB z => rfl
    | hX z => rfl
  continuous_toFun := (quotientAttachToQuot c).continuous
  continuous_invFun := (quotToQuotientAttach c).continuous

include c in
theorem quotient_hasPointedCWType :
    HasPointedCWType (quot B (Set.range j)) (quotPt _ _) := by
  exact hasPointedCWType_of_homeomorph
    (hasPointedCWType_catAttach (fun _ : PUnit.{1} ↦ c)
      (fun _ ↦ ContinuousMap.const _ PUnit.unit)
      (isClosedHEP_singleton_univ (W := PUnit.{1}) _)
      (hasPointedCWType_of_cw inferInstance PUnit.unit))
    (quotientAttachHomeo c) rfl

end QuotientCW

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

theorem generatorQuotient_hasPointedCWType :
    HasPointedCWType (generatorQuotient s n k) (quotPt _ _) :=
  quotient_hasPointedCWType (jRelCW.{0} s n k)

def zeroProductToCylinder : C(productQuotient s n 0, cylinderQuotient s n) :=
  ⟨Pushout.desc (((quotMap (TopCat.of (B s n)) (Set.range (i s n))).hom).comp
      ContinuousMap.fst) (fun _ ↦ quotPt _ _) (by
        rintro ⟨⟨b, t⟩, h | h⟩
        · exact quotMap_mem (TopCat.of (B s n)) (Set.range (i s n)) b h.1
        · exact (show False from by simpa only [cubeBoundary_zero, Set.mem_empty_iff_false]
            using h.2).elim),
    Pushout.continuous_of ((quotMap _ _).hom.continuous.comp continuous_fst)
      continuous_const⟩

def cylinderToZeroProduct : C(cylinderQuotient s n, productQuotient s n 0) :=
  ⟨Pushout.desc
      ((quotMap (TopCat.of (B s n × Cube 0)) (productBad s n 0)).hom.comp
        ⟨fun b ↦ (b, StableAdams.ArithmeticFractureSquare.Serre.cube0), continuous_id.prodMk continuous_const⟩)
      (fun _ ↦ quotPt _ _)
      (fun a ↦ quotMap_mem _ _ _ (Or.inl ⟨a.2, trivial⟩)),
    Pushout.continuous_of
      (((quotMap (TopCat.of (B s n × Cube 0)) (productBad s n 0)).hom.continuous).comp
        (continuous_id.prodMk continuous_const)) continuous_const⟩

def zeroProductCylinderHomeo : productQuotient s n 0 ≃ₜ cylinderQuotient s n where
  toFun := zeroProductToCylinder s n
  invFun := cylinderToZeroProduct s n
  left_inv z := by
    induction z using Pushout.ind with
    | hB z =>
      rcases z with ⟨b, t⟩
      rw [StableAdams.ArithmeticFractureSquare.Serre.eq_cube0 t]
      rfl
    | hX z => rfl
  right_inv z := by
    induction z using Pushout.ind with
    | hB z => rfl
    | hX z => rfl
  continuous_toFun := (zeroProductToCylinder s n).continuous
  continuous_invFun := (cylinderToZeroProduct s n).continuous

theorem cylinderQuotient_hasPointedCWType :
    HasPointedCWType (cylinderQuotient s n) (quotPt _ _) :=
  hasPointedCWType_of_homeomorph (generatorQuotient_hasPointedCWType s n 0)
    ((generatorProductHomeo s n 0).trans (zeroProductCylinderHomeo s n)) rfl

theorem cylinderQuotient_closedHEP :
    IsClosedHEP.{0} ({quotPt _ _} : Set (cylinderQuotient s n)) := by
  have h := (Pushout.pushout_isClosedHEP
    (f := StableAdams.ArithmeticFractureSquare.StrictFibreGluing.collapseAttach (B s n) (Set.range (i s n)))
    (cylinder_range_closedHEP s n)).2.2
  rw [range_inX_punit] at h
  exact h

end StableAdams.LocalizedTwoSphere.LocalizationCells
