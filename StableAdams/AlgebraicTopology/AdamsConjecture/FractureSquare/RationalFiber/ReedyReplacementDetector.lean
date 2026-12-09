module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.ReedyReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def replacedAFSRationalFibreDetectorOf (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    (hd : HasAFSRationalFibreDetector R k κ n J S)
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))) :
    anchoredFibreHomology R k (afsObj κ) n J S y ⟶
      homotopyFibreHomology R k (rationalSourceProjection A n J S).hom z := by
  let _ := (section_replacement_simplyConnected_iff (afsObj κ) n J (zeroRS n)).mp hd.1
  let _ := hd.2.choose
  exact replacedAFSRationalFibreHomologyMap R k κ n J S x y z

theorem replacedAFSRationalFibreDetectorOf_eq (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    (hd : HasAFSRationalFibreDetector R k κ n J S)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))) :
    replacedAFSRationalFibreDetectorOf R k κ n J S hd x y z =
      replacedAFSRationalFibreHomologyMap R k κ n J S x y z := rfl

theorem replacedAFSRationalFibreDetectorOf_mono (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    (hd : HasAFSRationalFibreDetector R k κ n J S)
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))) :
    Mono (replacedAFSRationalFibreDetectorOf R k κ n J S hd x y z) := by
  let _ := (section_replacement_simplyConnected_iff (afsObj κ) n J (zeroRS n)).mp hd.1
  let _ := hd.2.choose
  have : Mono (afsRationalFibreHomologyMap R k κ n J S x z) := hd.2.choose_spec x z
  change Mono ((sectionReplacementFibreHomologyIso R k (afsObj κ) n J S x y).inv ≫
    afsRationalFibreHomologyMap R k κ n J S x z)
  infer_instance

end StableAdams.RankOneFiberDegree
