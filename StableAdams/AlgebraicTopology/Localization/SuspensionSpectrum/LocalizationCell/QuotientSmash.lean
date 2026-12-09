module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.ProductQuotient
public import StableAdams.Topology.Category.CGWH.Pointed.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.CylinderQuotient
import StableAdams.Topology.FiberBundle.Join.SemidirectProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology TopologicalSpace Set
open StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

abbrev cylinderQuotient : TopCat.{0} := quot (TopCat.of (B s n)) (Set.range (i s n))

abbrev cubeQuotient : TopCat.{0} := quot (TopCat.of (Cube k)) (cubeBoundary k)

instance : CompactSpace (cylinderQuotient s n) := Quot.compactSpace
instance : CompactSpace (cubeQuotient k) := Quot.compactSpace
instance : CompactSpace (productQuotient s n k) := Quot.compactSpace

instance : T2Space (cylinderQuotient s n) :=
  Pushout.t2Space_pushout (cylinder_range_closedHEP s n)

instance : T2Space (cubeQuotient k) :=
  Pushout.t2Space_pushout (isClosedHEP_cubeBoundary k)

def cylinderQuotientPt : PtCGWH.{0} :=
  letI : IsGeneratedBy tests.{0} (cylinderQuotient s n) :=
    isGeneratedBy_tests_of_compact _
  letI : UCompactlyGeneratedSpace.{0} (cylinderQuotient s n) :=
    PtCGWH.ucg_of_isGeneratedBy _
  PtCGWH.of (cylinderQuotient s n) PtCGWH.isWeakHausdorff_of_t2 (quotPt _ _)

def cubeQuotientPt : PtCGWH.{0} :=
  letI : IsGeneratedBy tests.{0} (cubeQuotient k) := isGeneratedBy_tests_of_compact _
  letI : UCompactlyGeneratedSpace.{0} (cubeQuotient k) := PtCGWH.ucg_of_isGeneratedBy _
  PtCGWH.of (cubeQuotient k) PtCGWH.isWeakHausdorff_of_t2 (quotPt _ _)

instance : CompactSpace (cylinderQuotientPt s n) :=
  inferInstanceAs (CompactSpace (cylinderQuotient s n))
instance : T2Space (cylinderQuotientPt s n) :=
  inferInstanceAs (T2Space (cylinderQuotient s n))
instance : CompactSpace (cubeQuotientPt k) :=
  inferInstanceAs (CompactSpace (cubeQuotient k))
instance : T2Space (cubeQuotientPt k) :=
  inferInstanceAs (T2Space (cubeQuotient k))

abbrev quotientSmash : PtCGWH.{0} := PtCGWH.smash (cylinderQuotientPt s n) (cubeQuotientPt k)

instance : T2Space (quotientSmash s n k) :=
  t2Space_collapse (PtCGWH.isClosed_wedge2
    (cylinderQuotientPt s n).wh (cubeQuotientPt k).wh _ _).isCompact

def pairToSmash : C(B s n × Cube k, quotientSmash s n k) :=
  ⟨fun z ↦ PtCGWH.sm (A := cylinderQuotientPt s n) (B := cubeQuotientPt k)
    (quotMap _ _ z.1) (quotMap _ _ z.2),
    continuous_quot_mk.comp ((kProdHomeo.{0}
      (A := cylinderQuotient s n) (T := cubeQuotient k)).symm.continuous.comp
        (((quotMap (TopCat.of (B s n)) (Set.range (i s n))).hom.continuous.comp continuous_fst).prodMk
          ((quotMap (TopCat.of (Cube k)) (cubeBoundary k)).hom.continuous.comp continuous_snd)))⟩

theorem pairToSmash_bad (z : B s n × Cube k) (hz : z ∈ productBad s n k) :
    pairToSmash s n k z = (quotientSmash s n k).pt := by
  apply PtCGWH.mk_eq_pt_of (A := cylinderQuotientPt s n) (B := cubeQuotientPt k)
  rcases hz with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl (quotMap_mem _ _ _ h)
  · exact Or.inr (quotMap_mem _ _ _ h)

def productToSmash : C(productQuotient s n k, quotientSmash s n k) :=
  ⟨Pushout.desc (pairToSmash s n k) (fun _ ↦ (quotientSmash s n k).pt)
    (fun a ↦ pairToSmash_bad s n k a.1 a.2),
    Pushout.continuous_of (pairToSmash s n k).continuous continuous_const⟩

def cubeReturn (b : B s n) : cubeQuotient k → productQuotient s n k :=
  Pushout.desc (f := StableAdams.ArithmeticFractureSquare.StrictFibreGluing.collapseAttach (Cube k) (cubeBoundary k))
    (fun t ↦ quotMap (TopCat.of (B s n × Cube k)) (productBad s n k) (b, t))
    (fun _ ↦ quotPt (TopCat.of (B s n × Cube k)) (productBad s n k))
    (fun a ↦ quotMap_mem (TopCat.of (B s n × Cube k)) (productBad s n k)
      (b, a.1) (Or.inr ⟨trivial, a.2⟩))

theorem cubeReturn_range (b : B s n) (hb : b ∈ Set.range (i s n)) :
    cubeReturn s n k b = fun _ ↦ quotPt (TopCat.of (B s n × Cube k)) (productBad s n k) := by
  funext z
  induction z using Pushout.ind with
  | hB t => exact quotMap_mem _ _ _ (Or.inl ⟨hb, trivial⟩)
  | hX z => rfl

def smashReturn : cylinderQuotient s n → cubeQuotient k → productQuotient s n k :=
  Pushout.desc (cubeReturn s n k) (fun _ _ ↦ quotPt _ _)
    (fun a ↦ cubeReturn_range s n k a.1 a.2)

theorem smashReturn_left (b : cubeQuotient k) :
    smashReturn s n k (quotPt _ _) b = quotPt _ _ := rfl

theorem smashReturn_right (a : cylinderQuotient s n) :
    smashReturn s n k a (quotPt _ _) = quotPt _ _ := by
  induction a using Pushout.ind with
  | hB a => rfl
  | hX a => rfl

theorem smashReturn_wedge (a : cylinderQuotient s n) (b : cubeQuotient k)
    (h : a = quotPt _ _ ∨ b = quotPt _ _) :
    smashReturn s n k a b = quotPt _ _ := by
  rcases h with rfl | rfl
  · exact smashReturn_left s n k b
  · exact smashReturn_right s n k a

def smashToProduct : quotientSmash s n k → productQuotient s n k :=
  Quot.lift (fun z ↦ smashReturn s n k
    (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv z).2)
    (fun _ _ h ↦ (smashReturn_wedge s n k _ _ h.1).trans
      (smashReturn_wedge s n k _ _ h.2).symm)

theorem smashToProduct_productToSmash (z : productQuotient s n k) :
    smashToProduct s n k (productToSmash s n k z) = z := by
  induction z using Pushout.ind with
  | hB z => rfl
  | hX z => rfl

theorem productToSmash_smashToProduct (z : quotientSmash s n k) :
    productToSmash s n k (smashToProduct s n k z) = z := by
  induction z using PtCGWH.smash_ind with
  | h a b =>
    induction a using Pushout.ind with
    | hB a =>
      induction b using Pushout.ind with
      | hB b => rfl
      | hX b => exact (PtCGWH.mk_pt_right (A := cylinderQuotientPt s n)
          (B := cubeQuotientPt k) _).symm
    | hX a =>
      change (quotientSmash s n k).pt = PtCGWH.sm (cylinderQuotientPt s n).pt b
      exact (PtCGWH.mk_pt_left b).symm

def productSmashHomeo : productQuotient s n k ≃ₜ quotientSmash s n k :=
  (show productQuotient s n k ≃ quotientSmash s n k from
    ⟨productToSmash s n k, smashToProduct s n k,
      smashToProduct_productToSmash s n k, productToSmash_smashToProduct s n k⟩
    ).toHomeomorphOfContinuousClosed (productToSmash s n k).continuous
      (productToSmash s n k).continuous.isClosedMap

def generatorSmashHomeo : generatorQuotient s n k ≃ₜ quotientSmash s n k :=
  (generatorProductHomeo s n k).trans (productSmashHomeo s n k)

theorem generatorSmashHomeo_point :
    generatorSmashHomeo s n k (quotPt _ _) = (quotientSmash s n k).pt := rfl

theorem generatorSmashHomeo_tpt (b : B s n) (t : Cube k) :
    generatorSmashHomeo s n k (quotMap _ _ (tpt.{0} s n k b t)) =
      PtCGWH.sm (A := cylinderQuotientPt s n) (B := cubeQuotientPt k)
        (quotMap _ _ b) (quotMap _ _ t) := rfl

end StableAdams.LocalizedTwoSphere.LocalizationCells
