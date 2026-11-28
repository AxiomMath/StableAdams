module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def anchoredSectionHomotopyFibreMap (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n))) :
    homotopyFibreHomology R k (realizedProjection A n J S).hom x ⟶
      homotopyFibreHomology R k (realizedProjection B n J S).hom y :=
  anchoredHomotopyFibreMap R k (realizedSectionMap f n J S).hom
    (realizedSectionMap f n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (realizedSectionMap_projection f n J S)) x y

private theorem map_congr (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [SimplyConnectedSpace Y']
    {f : C(X,Y)} {f' : C(X',Y')} {a a' : C(X,X')} {c c' : C(Y,Y')}
    (h : f'.comp a = c.comp f) (h' : f'.comp a' = c'.comp f)
    (ha : a = a') (hc : c = c') (b : Y) (d : Y') :
    anchoredHomotopyFibreMap R k a c h b d = anchoredHomotopyFibreMap R k a' c' h' b d := by
  subst a'
  subst c'
  rfl

theorem realizedSectionMap_comp {A B C : RigSObj.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (n : ℕ) (J : Vec n) (S : RS n) :
    realizedSectionMap f n J S ≫ realizedSectionMap g n J S = realizedSectionMap (f ≫ g) n J S := by
  rw [← Functor.map_comp]
  rfl

theorem anchoredSectionHomotopyFibreMap_comp (R : Type u) [CommRing R] (k : ℕ)
    {A B C : RigSObj.{u}} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj ((C.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))
    (z : SSet.toTop.obj ((C.X.sec n J).obj (zeroRS n))) :
    anchoredSectionHomotopyFibreMap R k f n J S x y ≫ anchoredSectionHomotopyFibreMap R k g n J S y z =
      anchoredSectionHomotopyFibreMap R k (f ≫ g) n J S x z := by
  let h := congrArg TopCat.Hom.hom (realizedSectionMap_projection f n J S)
  let h' := congrArg TopCat.Hom.hom (realizedSectionMap_projection g n J S)
  change (realizedProjection B n J S).hom.comp (realizedSectionMap f n J S).hom =
    (realizedSectionMap f n J (zeroRS n)).hom.comp (realizedProjection A n J S).hom at h
  change (realizedProjection C n J S).hom.comp (realizedSectionMap g n J S).hom =
    (realizedSectionMap g n J (zeroRS n)).hom.comp (realizedProjection B n J S).hom at h'
  have hcomp : (realizedProjection C n J S).hom.comp
        ((realizedSectionMap g n J S).hom.comp (realizedSectionMap f n J S).hom) =
      ((realizedSectionMap g n J (zeroRS n)).hom.comp
        (realizedSectionMap f n J (zeroRS n)).hom).comp (realizedProjection A n J S).hom := by
    rw [← ContinuousMap.comp_assoc, h', ContinuousMap.comp_assoc, h, ← ContinuousMap.comp_assoc]
  exact (anchoredHomotopyFibreMap_comp R k _ _ h _ _ h' hcomp x y z).trans
    (map_congr R k hcomp _ (congrArg TopCat.Hom.hom (realizedSectionMap_comp f g n J S))
      (congrArg TopCat.Hom.hom (realizedSectionMap_comp f g n J (zeroRS n))) x z)

theorem anchoredSectionHomotopyFibreMap_eta_natural (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))
    (x' : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))
    (y' : SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n))) :
    anchoredSectionHomotopyFibreMap R k f n J S x y ≫
        anchoredSectionHomotopyFibreMap R k (ηR.app B) n J S y y' =
      anchoredSectionHomotopyFibreMap R k (ηR.app A) n J S x x' ≫
        anchoredSectionHomotopyFibreMap R k (RF.map f) n J S x' y' := by
  rw [anchoredSectionHomotopyFibreMap_comp, anchoredSectionHomotopyFibreMap_comp]
  exact congrArg (fun g => anchoredSectionHomotopyFibreMap R k g n J S x y') (ηR.naturality f)

def sectionReplacementHomotopyFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n))) :
    homotopyFibreHomology R k (realizedProjection A n J S).hom x ≅
      homotopyFibreHomology R k (realizedProjection (RF.obj A) n J S).hom y :=
  homotopyFibreSquareHomologyIso R k
      (realizedSectionMap (ηR.app A) n J S).hom
      (realizedSectionMap (ηR.app A) n J (zeroRS n)).hom
      (congrArg TopCat.Hom.hom (realizedSectionMap_projection (ηR.app A) n J S))
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (isEquiv_ηR A n J S))
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (isEquiv_ηR A n J (zeroRS n))) x ≪≫
    homotopyFibreContinuation R k (realizedProjection (RF.obj A) n J S).hom
      (realizedSectionMap (ηR.app A) n J (zeroRS n) x) y

@[simp] theorem sectionReplacementHomotopyFibreHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ)
    (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n))) :
    (sectionReplacementHomotopyFibreHomologyIso R k A n J S x y).hom =
      anchoredSectionHomotopyFibreMap R k (ηR.app A) n J S x y := rfl

end StableAdams.RankOneFiberDegree
