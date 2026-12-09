module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructureMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.RealizedFactors
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.SingletonFamilyNaturality
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.SectionedGammaSpace

def PointedWeaklyEquivalent (A B : PSpace.{u}) : Prop :=
  Relation.EqvGen (fun A B : PSpace.{u} ↦
    ∃ f : C(A.X, B.X), f A.pt = B.pt ∧ IsCubicalWeakEquivalence f) A B

variable {G : GradedGamma.{u}} (A : RigS G) (n : ℕ) (I : Vec n)

abbrev singletonGrade (i : Fin n) : Vec 1 := MonoidGamma.push (FinPt.proj n i) I

theorem singletonGrade_one (i : Fin n) : (singletonGrade n I i).val 1 = I.val i.succ :=
  MonoidGamma.push_proj_one ℕ n i I

abbrev singletonTotal (i : Fin n) : SSet.{u} := (A.sec 1 (singletonGrade n I i)).obj (fullRS 1)
abbrev singletonBase (i : Fin n) : SSet.{u} := (A.sec 1 (singletonGrade n I i)).obj (zeroRS 1)
abbrev singletonProjection (i : Fin n) : singletonTotal A n I i ⟶ singletonBase A n I i :=
  rretr A (singletonGrade n I i) (fullRS 1)
abbrev singletonSection (i : Fin n) : singletonBase A n I i ⟶ singletonTotal A n I i :=
  rzsec A (singletonGrade n I i) (fullRS 1)
abbrev singletonBaseMap (i : Fin n) : (A.sec n I).obj (zeroRS n) ⟶ singletonBase A n I i :=
  SectionMaps.baseAct A (FinPt.proj n i) I
abbrev singletonMap (i : Fin n) : (A.sec n I).obj (sing i) ⟶ singletonTotal A n I i :=
  SectionMaps.liftTo A (FinPt.proj n i) I (sing i) (fullRS 1) (le_fullRS _ _)

theorem singleton_section_projection (i : Fin n) :
    singletonSection A n I i ≫ singletonProjection A n I i = 𝟙 _ :=
  rzsec_rretr A _ _

theorem singleton_base (i : Fin n) :
    singletonMap A n I i ≫ singletonProjection A n I i =
      (A.sec n I).map (retr0 (sing i)) ≫ singletonBaseMap A n I i :=
  SectionMaps.liftTo_base A (FinPt.proj n i) I (sing i) (fullRS 1) _

theorem singleton_point (i : Fin n) :
    (A.sec n I).map (incl0 (sing i)) ≫ singletonMap A n I i =
      singletonBaseMap A n I i ≫ singletonSection A n I i :=
  SectionMaps.liftTo_section A (FinPt.proj n i) I (sing i) (fullRS 1) _

def productFibreMap (b : Bse (A.sec n I ⋙ SSet.toTop)) :=
  SingletonFamily.fibreToFactors (singletonProjection A n I) (singletonSection A n I)
    (singleton_section_projection A n I) (A.sec n I) (singletonBaseMap A n I)
    (singletonMap A n I) (singleton_base A n I) (singleton_point A n I) b

theorem productFibreMap_coord (S : Rig n) (b : Bse (A.sec n I ⋙ SSet.toTop))
    (x : Fib (A.sec n I ⋙ SSet.toTop) S b) (j : Crd S) :
    (coord (SingletonFamily.factors (singletonProjection A n I) (singletonSection A n I)
      (singleton_section_projection A n I) (singletonBaseMap A n I) b)
      ((productFibreMap A n I b).app S x) j).val =
        SSet.toTop.map (singletonMap A n I j.val)
          (SSet.toTop.map ((A.sec n I).map (retrS S j)) x.val) :=
  SingletonFamily.fibreToFactors_coord _ _ _ _ _ _ _ _ _ _ _ _

def Clause2 : Prop :=
  ∀ (S : Rig n) (b : Bse (A.sec n I ⋙ SSet.toTop)),
    IsCubicalWeakEquivalence ((productFibreMap A n I b).app S).hom

variable {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (J : Vec m) (s : Fin (k + 1))

def targetSingleton : RS k := ⟨{0, s}, by simp⟩

abbrev structuralQuotientMap :
    rQuot A d J (blockSubset d.toFun s) ⟶
      (A.sec k (MonoidGamma.push d J)).obj (targetSingleton s) :=
  SectionMaps.pdTo A d J (blockSubset d.toFun s) (targetSingleton s)
    (SectionMaps.block_image_le d J s)

def structuralFibreMap (b : Bse (A.sec m J ⋙ SSet.toTop)) :
    C(PointFibre (rQuotProj A d J (blockSubset d.toFun s)) b,
      Fib (A.sec k (MonoidGamma.push d J) ⋙ SSet.toTop) (targetSingleton s)
        (SSet.toTop.map (SectionMaps.baseAct A d J) b)) :=
  by
  refine ⟨fun x ↦ ⟨SSet.toTop.map (structuralQuotientMap A d J s) x.val, ?_⟩, ?_⟩
  · change SSet.toTop.map (rretr A _ (targetSingleton s))
      (SSet.toTop.map (structuralQuotientMap A d J s) x.val) =
        SSet.toTop.map (SectionMaps.baseAct A d J) b
    have he := congrArg (fun f ↦ SSet.toTop.map f x.val)
      (SectionMaps.pdTo_base A d J (blockSubset d.toFun s) (targetSingleton s)
        (SectionMaps.block_image_le d J s))
    simp only [SSet.toTop.map_comp, ConcreteCategory.comp_apply] at he
    exact he.trans (congrArg (SSet.toTop.map (SectionMaps.baseAct A d J)) x.property)
  · exact ((SSet.toTop.map (structuralQuotientMap A d J s)).hom.continuous.comp
      continuous_subtype_val).subtype_mk _

theorem structural_factorization :
    rQuotMap A d J (blockSubset d.toFun s) ≫ structuralQuotientMap A d J s =
      SectionMaps.liftTo A d J (blockSubset d.toFun s) (targetSingleton s)
        (SectionMaps.block_image_le d J s) :=
  SectionMaps.quotient_pdTo _ _ _ _ _ _

theorem structural_base :
    structuralQuotientMap A d J s ≫ rretr A _ (targetSingleton s) =
      rQuotProj A d J (blockSubset d.toFun s) ≫ SectionMaps.baseAct A d J :=
  SectionMaps.pdTo_base _ _ _ _ _ _

def quotientPoint (b : Bse (A.sec m J ⋙ SSet.toTop)) :
    PointFibre (rQuotProj A d J (blockSubset d.toFun s)) b :=
  ⟨SSet.toTop.map (rQuotSec A d J (blockSubset d.toFun s)) b, by
    rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, rQuotSec_proj,
      SSet.toTop.map_id]; rfl⟩

def Clause3 : Prop :=
  ∀ b : Bse (A.sec m J ⋙ SSet.toTop),
    IsCubicalWeakEquivalence (structuralFibreMap A d J s b)

def HasFibreModel (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) : Prop :=
  ∀ (S : Rig n) (b : Bse (A.sec n I ⋙ SSet.toTop)),
    PointedWeaklyEquivalent
      ⟨Fib (A.sec n I ⋙ SSet.toTop) S b, secF (A.sec n I ⋙ SSet.toTop) S b⟩
      ⟨Fobj (realizedFactors X (fun i ↦ I.val i.succ)) S,
        ptF (realizedFactors X (fun i ↦ I.val i.succ)) S⟩

structure IsSectioned (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) (E : RigSObj.{u}) : Prop where
  special : E.G.E.IsSpecial
  fibration : ∀ (n : ℕ) (I : Vec n) (S : RS n),
    SSet.modelCategoryQuillen.J.rlp (rretr E.X I S)
  fibreModel : ∀ (n : ℕ) (I : Vec n), HasFibreModel E.X n I X
  singletonProduct : ∀ (n : ℕ) (I : Vec n), Clause2 E.X n I
  structuralSmash : ∀ {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m)
    (s : Fin (k + 1)), s ≠ 0 → Clause3 E.X d I s

end StableAdams.SectionedSmashFibration.SectionedGammaSpace
