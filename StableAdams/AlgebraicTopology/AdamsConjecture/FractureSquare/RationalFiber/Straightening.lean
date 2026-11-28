module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Diagram
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (hg : RigSObj.IsEquiv g₀)
  (hA : ∀ n S, DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
  (hB : ∀ n S, DSub ((B.X.sec n (zv (FinPt.of n))).obj S))
  (n : ℕ) (J : Vec n) (T : RS n)

theorem normalizedHatRationalMid_sc
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T))] :
    SimplyConnectedSpace (rationalSourceRealization.obj
      ((mid (secNat f₀ n J)).obj T)) :=
  simplyConnectedSpace_of_weq
    (rationalSourceRealization.map ((iM (secNat f₀ n J)).app T)).hom
    (rationalSourceRealization_weak _ (weq_iM _ T))

include hg in
theorem normalizedHatRationalHat_sc
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T))] :
    SimplyConnectedSpace (rationalSourceRealization.obj
      ((hat (secNat f₀ n J) (secNat g₀ n J)).obj T)) := by
  let _ := normalizedHatRationalMid_sc f₀ n J T
  exact sc_of_weq_rev
    (rationalSourceRealization.map ((prM (secNat f₀ n J) (secNat g₀ n J)).app T)).hom
    (rationalSourceRealization_weak _ (weq_prM _ _ (objWeak_secNat hg n J) T))

include hg hA hB in
theorem normalizedHatRationalNormalized_sc
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T))] :
    SimplyConnectedSpace (rationalSourceRealization.obj (((nObj f₀ g₀).X.sec n J).obj T)) := by
  let _ := normalizedHatRationalHat_sc f₀ g₀ hg n J T
  exact simplyConnectedSpace_of_weq
    (rationalSourceRealization.map ((nq f₀ g₀ n J).app T)).hom
    (rationalSourceRealization_weak _ (weq_nq f₀ g₀ hg hA hB n J T))

def normalizedHatRationalFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {S : RS n} (ρ : S ⟶ T)
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T))]
    (bN : rationalSourceRealization.obj (((nObj f₀ g₀).X.sec n J).obj T))
    (bH : rationalSourceRealization.obj ((hat (secNat f₀ n J) (secNat g₀ n J)).obj T))
    (bM : rationalSourceRealization.obj ((mid (secNat f₀ n J)).obj T))
    (bA : rationalSourceRealization.obj ((A.X.sec n J).obj T)) :
    diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj ((nObj f₀ g₀).X.sec n J)) ρ bN ≅
      diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj (A.X.sec n J)) ρ bA := by
  let Q := rationalDiagramFunctor (RS n)
  let _ : SimplyConnectedSpace ((Q.obj (mid (secNat f₀ n J))).obj T) :=
    normalizedHatRationalMid_sc f₀ n J T
  let _ : SimplyConnectedSpace ((Q.obj (nhat f₀ g₀ n J)).obj T) :=
    normalizedHatRationalNormalized_sc f₀ g₀ hg hA hB n J T
  exact (diagramFibreHomologyIso R k (Q.map (nq f₀ g₀ n J)) ρ bH bN
      (rationalDiagramFunctor_map_weak _ S (weq_nq f₀ g₀ hg hA hB n J S))
      (rationalDiagramFunctor_map_weak _ T (weq_nq f₀ g₀ hg hA hB n J T))).symm ≪≫
    diagramFibreHomologyIso R k (Q.map (prM (secNat f₀ n J) (secNat g₀ n J))) ρ bH bM
      (rationalDiagramFunctor_map_weak _ S (weq_prM _ _ (objWeak_secNat hg n J) S))
      (rationalDiagramFunctor_map_weak _ T (weq_prM _ _ (objWeak_secNat hg n J) T)) ≪≫
    (diagramFibreHomologyIso R k (Q.map (iM (secNat f₀ n J))) ρ bA bM
      (rationalDiagramFunctor_map_weak _ S (weq_iM _ S))
      (rationalDiagramFunctor_map_weak _ T (weq_iM _ T))).symm

end StableAdams.RankOneFiberDegree
