module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Preimage
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.ProductMap
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.FiberType
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.SingletonCoordinateComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.BlockQuotientDescent
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace StableAdams.PrincipalizationPushforward

def fibreNat {n : ℕ} {Y : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}}
    (q : NatSet Y E) : Ffun Y ⟶ fibreDiagram E (bF q) where
  app V := TopCat.ofHom (compF q V)
  naturality {V W} f := by
    ext x
    apply Subtype.ext
    exact (q.property f x).symm

theorem fibreNat_weak {n : ℕ} {Y : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}}
    (p : PE Y E) (V : Rig n) :
    IsWeakHomotopyEquivalence ((fibreNat (nat (PtoNE Y E p))).app V).hom :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2
    ((WithGeneratedByTopology.equiv p).property V).isCubicalWeakEquivalence

theorem weak_to_pointed (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {n : ℕ} (I : Vec n) (S : Rig n)
    (b : Bse (sections A.X n I)) (f : C(Fobj (factors X I) S, Fib (sections A.X n I) S b))
    (hf0 : f (ptF (factors X I) S) = secF (sections A.X n I) S b)
    (hf : IsCubicalWeakEquivalence f) :
    IsPtdHE f (ptF (factors X I) S) (secF (sections A.X n I) S b) := by
  obtain ⟨v, hv⟩ := StableAdams.RigidSubsetReedyRealization.sectioned_fibre_type A X h n I S b
  exact pointed_cw_type_weak_maps_are_equivalences
    (ptF (factors X I) S) (ptSubF (factors X I) S) (coe_ptSubF S)
    (ptF (factors X I) S) (ptSubF (factors X I) S) (coe_ptSubF S)
    (secF (sections A.X n I) S b) v hv f hf0 hf

theorem singleton_product_triangle (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    {n : ℕ} (I : Vec n) (q : NatSet (factors X I) (sections A.X n I)) (S : Rig n) :
    (piK fun j : Crd S => sComp q j.val) =
      (singletonProductMap (A.X.sec n I) (bF q) S).comp (compF q S) := by
  ext x
  funext j
  apply Subtype.ext
  change q.val (sing j.val) (ins (factors X I) j.val (coord (factors X I) x j)) =
    (sections A.X n I).map (retrS S j) (q.val S x)
  rw [q.property (retrS S j) x, Fmap_retrS]

theorem mem_PSet_of_singletons (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {n : ℕ} (I : Vec n)
    (q : NatSet (factors X I) (sections A.X n I))
    (hq : ∀ i : Fin n, IsPtdHE (compF q (sing i))
      (ptF (factors X I) (sing i)) (secF (sections A.X n I) (sing i) (bF q))) :
    q ∈ PSet (factors X I) (sections A.X n I) := by
  intro S
  have hs : ∀ j : Crd S, IsPtdHE (sComp q j.val)
      ((factors X I).y₀ j.val) (secF (sections A.X n I) (sing j.val) (bF q)) :=
    fun j => (isPtdHE_ins j.val).comp (hq j.val)
  have hp := isPtdHE_piK (fun j : Crd S => sComp q j.val)
    (fun j => (factors X I).y₀ j.val)
    (fun j => secF (sections A.X n I) (sing j.val) (bF q)) hs
  have hw := hp.isCubicalWeakEquivalence
  rw [singleton_product_triangle A X I q S] at hw
  exact weak_to_pointed A X h I S (bF q) (compF q S) (compF_ptF q S)
    (cweak_of_comp_left
      (StableAdams.RigidSubsetReedyRealization.internal_singleton_product_weak
        A.X n I (bF q) (h.singletonProduct n I) S) hw)

end StableAdams.PrincipalizationPushforward
