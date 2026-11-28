module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.ULift
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section
namespace StableAdams.RigidSectionFiberSegal

def uliftPiIso {n : ℕ} (X : Fin n → SSet.{0}) :
    SSet.uliftFunctor.{1,0}.obj (piSSet X) ≅
      piSSet (fun i => SSet.uliftFunctor.{1,0}.obj (X i)) where
  hom := { app _ := TypeCat.ofHom fun x i => ULift.up (x.down i)
           naturality := fun _ _ _ => rfl }
  inv := { app _ := TypeCat.ofHom fun x => ULift.up (fun i => (x i).down)
           naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem ulift_fiberSegal_square (G : GradedGamma.{0}) (n : ℕ) (I : Vec n) :
    (fibUL G n I).hom ≫ fiberSegal (ggUL G) n I =
      SSet.uliftFunctor.{1,0}.map (fiberSegal G n I) ≫
        (uliftPiIso (fun i : Fin n => G.fiber 1 (vcoord I i))).hom ≫
          piSSetMap (fun i : Fin n => (fibUL G 1 (vcoord I i)).hom) := rfl

theorem ulift_segalWeak {A : RigSObj.{0}} (h : SegalWeak A) :
    SegalWeak (rigULF.obj A) := by
  intro n I
  change SSetW.IsWeakEquivalence (fiberSegal (ggUL A.G) n I)
  apply SSetW.IsWeakEquivalence.of_comp_right
    (SSetW.isWeakEquivalence_of_isIso (fibUL A.G n I).hom)
  rw [ulift_fiberSegal_square]
  exact (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (h n I)).comp
    ((SSetW.isWeakEquivalence_of_isIso _).comp
      (weq_piSSetMap _ fun i => SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.RigidSectionFiberSegal
