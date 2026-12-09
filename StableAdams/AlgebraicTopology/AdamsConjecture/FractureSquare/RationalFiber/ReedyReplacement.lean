module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def replacedAFSRationalFibreHomologyMap (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))) :
    anchoredFibreHomology R k (afsObj κ) n J S y ⟶
      homotopyFibreHomology R k (rationalSourceProjection A n J S).hom z :=
  (sectionReplacementFibreHomologyIso R k (afsObj κ) n J S x y).inv ≫
    afsRationalFibreHomologyMap R k κ n J S x z

theorem replacedAFSRationalFibreHomologyMap_square (R : Type u) [CommRing R] (k : ℕ)
    {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj (afsObj κ')).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (x' : SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj (afsObj κ)).X.sec n J).obj (zeroRS n)))
    (y' : SSet.toTop.obj (((RF.obj (afsObj κ')).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (z' : rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))) :
    anchoredReplacedFibreHomologyMap R k (afsHom a b sq) n J S y y' ≫
        replacedAFSRationalFibreHomologyMap R k κ' n J S x' y' z' =
      replacedAFSRationalFibreHomologyMap R k κ n J S x y z ≫
        anchoredHomotopyFibreMap R k (rationalSourceSectionMap a n J S).hom
          (rationalSourceSectionMap a n J (zeroRS n)).hom
          (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection a n J S)) z z' := by
  let e := sectionReplacementFibreHomologyIso R k (afsObj κ) n J S x y
  let e' := sectionReplacementFibreHomologyIso R k (afsObj κ') n J S x' y'
  have he := sectionReplacementFibreHomologyIso_natural R k (afsHom a b sq) n J S x x' y y'
  apply (cancel_epi e.hom).1
  unfold replacedAFSRationalFibreHomologyMap
  change e.hom ≫ (anchoredReplacedFibreHomologyMap R k (afsHom a b sq) n J S y y' ≫
    (e'.inv ≫ afsRationalFibreHomologyMap R k κ' n J S x' z')) =
    e.hom ≫ ((e.inv ≫ afsRationalFibreHomologyMap R k κ n J S x z) ≫ _)
  change anchoredSectionHomotopyFibreMap R k (afsHom a b sq) n J S x x' ≫ e'.hom =
    e.hom ≫ anchoredReplacedFibreHomologyMap R k (afsHom a b sq) n J S y y' at he
  rw [← Category.assoc, ← he]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact afsRationalFibreHomologyMap_square R k a b sq n J S x x' z z'

end StableAdams.RankOneFiberDegree
