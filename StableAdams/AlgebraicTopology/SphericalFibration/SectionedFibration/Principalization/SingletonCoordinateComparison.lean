module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.ProductMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.ReedyRealization
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial
open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {G : GradedGamma.{u}} (A : RigS G) (n : ℕ) (I : Vec n)
  (b : Bse (A.sec n I ⋙ SSet.toTop))

abbrev externalFactors := SingletonFamily.factors (singletonProjection A n I)
  (singletonSection A n I) (singleton_section_projection A n I) (singletonBaseMap A n I) b

def singletonExternal (i : Fin n) :
    C((singletonFactors (A.sec n I) b).Y i, (externalFactors A n I b).Y i) :=
  (show C(Fobj (externalFactors A n I b) (sing i), (externalFactors A n I b).Y i) from
    ⟨(insHomeo (externalFactors A n I b) i).symm,
      (insHomeo (externalFactors A n I b) i).symm.continuous⟩).comp
    ((productFibreMap A n I b).app (sing i)).hom

theorem singletonExternal_val (i : Fin n)
    (x : Fib (A.sec n I ⋙ SSet.toTop) (sing i) b) :
    (singletonExternal A n I b i x).val = SSet.toTop.map (singletonMap A n I i) x.val := by
  change (coord (externalFactors A n I b)
    ((productFibreMap A n I b).app (sing i) x) (ci i)).val = _
  rw [productFibreMap_coord]
  have he : retrS (sing i) (ci i) = 𝟙 (sing i) := RigidSubset.hom_ext rfl
  change SSet.toTop.map (singletonMap A n I i)
    (SSet.toTop.map ((A.sec n I).map (retrS (sing i) (ci i))) x.val) = _
  rw [he, (A.sec n I).map_id, SSet.toTop.map_id]
  rfl

theorem singletonExternal_point (i : Fin n) :
    singletonExternal A n I b i ((singletonFactors (A.sec n I) b).y₀ i) =
      (externalFactors A n I b).y₀ i := by
  apply Subtype.ext
  rw [singletonExternal_val]
  change SSet.toTop.map (singletonMap A n I i)
    (SSet.toTop.map ((A.sec n I).map (incl0 (sing i))) b) =
    SSet.toTop.map (singletonSection A n I i) (SSet.toTop.map (singletonBaseMap A n I i) b)
  rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp,
    singleton_point, SSet.toTop.map_comp]
  rfl

theorem singletonExternal_weak (h : Clause2 A n I) (i : Fin n) :
    IsCubicalWeakEquivalence (singletonExternal A n I b i) :=
  cweak_comp (h (sing i) b) (cweak_homeo (insHomeo (externalFactors A n I b) i).symm)

theorem singletonExternal_pointedHE (h : Clause2 A n I) (i : Fin n) :
    IsPtdHE (singletonExternal A n I b i) ((singletonFactors (A.sec n I) b).y₀ i)
      ((externalFactors A n I b).y₀ i) :=
  isPtdHE_of_weak_cw _ ((singletonFactors (A.sec n I) b).pt i)
    ((singletonFactors (A.sec n I) b).hpt i) _ ((externalFactors A n I b).pt i)
    ((externalFactors A n I b).hpt i) _ (singletonExternal_point A n I b i)
    (singletonExternal_weak A n I b h i)

theorem internal_external_triangle (S : Rig n) :
    (piK fun j : Crd S => singletonExternal A n I b j.val).comp
      (singletonProductMap (A.sec n I) b S) = ((productFibreMap A n I b).app S).hom := by
  apply ContinuousMap.ext
  intro x
  funext j
  apply Subtype.ext
  change (singletonExternal A n I b j.val
    ((fibreDiagram (A.sec n I ⋙ SSet.toTop) b).map (retrS S j) x)).val = _
  rw [singletonExternal_val]
  exact (productFibreMap_coord A n I S b x j).symm

theorem internal_singleton_product_weak (h : Clause2 A n I) (S : Rig n) :
    IsCubicalWeakEquivalence (singletonProductMap (A.sec n I) b S) := by
  have hp := isPtdHE_piK (fun j : Crd S => singletonExternal A n I b j.val)
    (fun j => (singletonFactors (A.sec n I) b).y₀ j.val)
    (fun j => (externalFactors A n I b).y₀ j.val)
    (fun j => singletonExternal_pointedHE A n I b h j.val)
  exact cweak_of_comp_left hp.isCubicalWeakEquivalence
    ((internal_external_triangle A n I b S).symm ▸ h S b)

theorem internal_rmap_fibre_weak (h : Clause2 A n I) (S : Rig n) :
    IsCubicalWeakEquivalence
      (fiberMap (rmap (A.sec n I ⋙ SSet.toTop) S)
        (kBase_comp_rmap (A.sec n I ⋙ SSet.toTop) S) b) := by
  let E := A.sec n I ⋙ SSet.toTop
  letI : T2Space (Bse E) := inferInstanceAs (T2Space |(A.sec n I).obj (zero n)|)
  have hwh : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (Bse E) :=
    fun K f => (isCompact_range f.continuous).isClosed
  let θ := thetaHomeo (E := E) hwh S b
  have he : (show C(StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : Crd S, Fib E (sing j.val) b),
      fiber (kBase E S) b) from ⟨θ, θ.continuous⟩).comp (singletonProductMap (A.sec n I) b S) =
      fiberMap (rmap E S) (kBase_comp_rmap E S) b := by
    ext x
    apply (WithGeneratedByTopology.equiv
      (X := StableAdams.ArithmeticFractureSquare.CompactTest.tests.{u}) (Y := KSet E S)).injective
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  rw [← he]
  exact cweak_comp (internal_singleton_product_weak A n I b h S) (cweak_homeo θ)

end StableAdams.RigidSubsetReedyRealization
