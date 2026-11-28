module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SingletonBlock
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.DescentNatTrans
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SingletonCriterion
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.BlockQuotientIso
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.BlockQuotientDescent
open StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace StableAdams.PrincipalizationPushforward

theorem fibreNat_app_val {r : ℕ} {Y : CWFactors.{u} r} {E : Rig r ⥤ TopCat.{u}}
    (q : NatSet Y E) (V : Rig r) (x : Fobj Y V) :
    ((fibreNat q).app V x).val = q.val V x := rfl

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (i : Fin n)
  (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d.toFun a = i.succ), I.val a)
  (p : PE (factors X I) (sections A.X m I))

def positiveSingleton :
    C(Fobj (factors X (MonoidGamma.push d I)) (sing i),
      Fib (sections A.X n (MonoidGamma.push d I)) (sing i)
        (SSet.toTop.map (SectionMaps.baseAct A.X d I)
          (bP (factors X I) (sections A.X m I) p))) :=
  (structuralFibreMap A.X d I i.succ (bP (factors X I) (sections A.X m I) p)).comp
    (((RigidModelJoin.blockFibreHomeo A.X d I i.succ
        (bP (factors X I) (sections A.X m I) p)).symm : C(_, _)).comp
      ((positiveBlockComparison d.toFun I.val i.succ d.map_zero (Fin.succ_ne_zero i) hp X
        (A.X.sec m I) (bP (factors X I) (sections A.X m I) p)
        (fibreNat (nat (PtoNE (factors X I) (sections A.X m I) p)))).comp
        (singletonGradeHomeo X d I i : C(_, _))))

theorem positiveSingleton_weak (h : IsSectioned X A) :
    IsWeakHomotopyEquivalence (positiveSingleton A X d I i hp p) :=
  ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2
    (h.structuralSmash d I i.succ (Fin.succ_ne_zero i) _)).comp
    ((isWeak_of_homeomorph (RigidModelJoin.blockFibreHomeo A.X d I i.succ
      (bP (factors X I) (sections A.X m I) p)).symm).comp
      ((positiveBlockComparison_weak d.toFun I.val i.succ d.map_zero
        (Fin.succ_ne_zero i) hp X (A.X.sec m I)
        (bP (factors X I) (sections A.X m I) p)
        (fibreNat (nat (PtoNE (factors X I) (sections A.X m I) p)))
        (fun V _ => fibreNat_weak p V)).comp
        (isWeak_of_homeomorph (singletonGradeHomeo X d I i))))

theorem quotient_inverse_factorization :
    StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.quotientMap (A.X.sec m I)
        (blockSubset d.toFun i.succ) (blockCollapse d.toFun I.val i.succ) ≫
      (RigidModelJoin.blockQuotientIso A.X d I i.succ).inv ≫
      structuralQuotientMap A.X d I i.succ =
      SectionMaps.liftTo A.X d I (blockSubset d.toFun i.succ) (sing i)
        (SectionMaps.block_image_le d I i.succ) := by
  rw [← RigidModelJoin.blockQuotientIso_map A.X d I i.succ, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact structural_factorization A.X d I i.succ

theorem positiveSingleton_blockMap
    (x : Fobj (factors X I) (sourceSupport d (sing i))) :
    (positiveSingleton A X d I i hp p (blockMap X d I (sing i) x)).val =
      structural A.X d I (blockSubset d.toFun i.succ) (sing i)
        (SectionMaps.block_image_le d I i.succ)
        ((nat (PtoNE (factors X I) (sections A.X m I) p)).val (blockSubset d.toFun i.succ)
          (blockGrouping d (sing i) (factors X I) x (ci i))) := by
  change SSet.toTop.map (structuralQuotientMap A.X d I i.succ)
    (SSet.toTop.map (RigidModelJoin.blockQuotientIso A.X d I i.succ).inv
      ((positiveBlockComparison d.toFun I.val i.succ d.map_zero (Fin.succ_ne_zero i) hp X
        (A.X.sec m I) (bP (factors X I) (sections A.X m I) p)
        (fibreNat (nat (PtoNE (factors X I) (sections A.X m I) p)))
        (singletonGradeHomeo X d I i (blockMap X d I (sing i) x))).val)) = _
  rw [singletonGradeHomeo_blockMap X d I i hp x, positiveBlockComparison_tensor]
  erw [fibreNat_app_val]
  rw [structural_apply]
  have he := congrArg (fun f => SSet.toTop.map f
    ((nat (PtoNE (factors X I) (sections A.X m I) p)).val
      (blockSubset d.toFun i.succ)
      (blockGrouping d (sing i) (factors X I) x (ci i))))
    (quotient_inverse_factorization A d I i)
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at he
  convert he using 1

theorem positiveSingleton_raw_value
    (y : Fobj (factors X (MonoidGamma.push d I)) (sing i)) :
    (positiveSingleton A X d I i hp p y).val =
      (nat (rawFromPE A.X X d I p)).val (sing i) y := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_blockMap X d I (sing i)).surjective y
  rw [positiveSingleton_blockMap]
  change _ = (nat (rawNatural A.X X d I (PtoNE _ _ p))).val (sing i) _
  rw [rawNatural_blockMap]
  exact (structural_family_congr A.X X d I (PtoNE _ _ p)
    (sourceSupport_singleton d i) (sing i) _ _ x
    (blockGrouping d (sing i) (factors X I) x (ci i))
    (singleton_grouping_heq X d I i x)).symm

theorem weak_fib_congr {r : ℕ} {E : Rig r ⥤ TopCat.{u}}
    {Z : Type u} [TopologicalSpace Z] (S : Rig r) {b b' : Bse E}
    (hb : b = b') (f : C(Z, Fib E S b)) (g : C(Z, Fib E S b'))
    (hfg : ∀ z, (f z).val = (g z).val) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence g := by
  subst b'
  have he : f = g := ContinuousMap.ext fun z => Subtype.ext (hfg z)
  rwa [← he]

include hp in
theorem raw_positive_singleton_weak (h : IsSectioned X A) :
    IsCubicalWeakEquivalence (compF (nat (rawFromPE A.X X d I p)) (sing i)) :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).1
    (weak_fib_congr (sing i) (rawFromPE_base A.X X d I p).symm
      (positiveSingleton A X d I i hp p) _
      (positiveSingleton_raw_value A X d I i hp p)
      (positiveSingleton_weak A X d I i hp p h))

end StableAdams.PrincipalizationPushforward
