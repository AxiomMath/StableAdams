module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.HomotopyPullbackProjection
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev rationalSourceRealization : SSet.{u} ⥤ TopCat.{u} :=
  ratCompletionFunctor ⋙ SSet.toTop ⋙ TopCat.toSSet ⋙ SSet.toTop

abbrev rationalSourceProjection (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :=
  rationalSourceRealization.map (projZero A n J S)

abbrev rationalSourceSectionMap {A A' : RigSObj.{u}} (a : A ⟶ A')
    (n : ℕ) (J : Vec n) (S : RS n) :=
  rationalSourceRealization.map ((secNat a n J).app S)

abbrev realizedAFSRationalProjection {A B : RigSObj.{u}} (κ : A ⟶ B)
    (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.map (afsRationalSourceSectionMap κ n J S)

theorem realizedAFSRationalProjection_square {A B : RigSObj.{u}} (κ : A ⟶ B)
    (n : ℕ) (J : Vec n) (S : RS n) :
    realizedAFSRationalProjection κ n J S ≫ rationalSourceProjection A n J S =
      realizedProjection (afsObj κ) n J S ≫ realizedAFSRationalProjection κ n J (zeroRS n) := by
  have h := congrArg SSet.toTop.map
    (afsRationalSourceSectionMap_naturality κ n J (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)))
  simpa only [Functor.map_comp, realizedAFSRationalProjection, rationalSourceProjection,
    rationalSourceRealization, realizedProjection, projZero, Functor.comp_map] using h.symm

theorem rationalSourceSectionMap_projection {A A' : RigSObj.{u}} (a : A ⟶ A')
    (n : ℕ) (J : Vec n) (S : RS n) :
    rationalSourceSectionMap a n J S ≫ rationalSourceProjection A' n J S =
      rationalSourceProjection A n J S ≫ rationalSourceSectionMap a n J (zeroRS n) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg rationalSourceRealization.map
    ((secNat a n J).naturality (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S))).symm

theorem realizedAFSRationalProjection_natural {A B A' B' : RigSObj.{u}}
    {κ : A ⟶ B} {κ' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (sq : a ≫ κ' = κ ≫ b) (n : ℕ) (J : Vec n) (S : RS n) :
    realizedSectionMap (afsHom a b sq) n J S ≫ realizedAFSRationalProjection κ' n J S =
      realizedAFSRationalProjection κ n J S ≫ rationalSourceSectionMap a n J S := by
  have h := congrArg SSet.toTop.map (afsRationalSourceSectionMap_square κ n J a b sq S)
  simpa only [Functor.map_comp, realizedSectionMap, realizedAFSRationalProjection,
    rationalSourceSectionMap, rationalSourceRealization, Functor.comp_map] using h

def afsRationalFibreHomologyMap (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))) :
    homotopyFibreHomology R k (realizedProjection (afsObj κ) n J S).hom x ⟶
      homotopyFibreHomology R k (rationalSourceProjection A n J S).hom z := by
  letI : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (SSet.toTop.obj (ratCompletionFunctor.obj ((A.X.sec n J).obj (zeroRS n)))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))))
  exact anchoredHomotopyFibreMap R k (realizedAFSRationalProjection κ n J S).hom
    (realizedAFSRationalProjection κ n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_square κ n J S)) x z

private theorem compositeSquare {X Y X' Y' X'' Y'' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    [TopologicalSpace X''] [TopologicalSpace Y''] {f : C(X,Y)} {f' : C(X',Y')}
    {f'' : C(X'',Y'')} {a : C(X,X')} {c : C(Y,Y')} {a' : C(X',X'')} {c' : C(Y',Y'')}
    (h : f'.comp a = c.comp f) (h' : f''.comp a' = c'.comp f') :
    f''.comp (a'.comp a) = (c'.comp c).comp f := by
  rw [← ContinuousMap.comp_assoc, h', ContinuousMap.comp_assoc, h, ← ContinuousMap.comp_assoc]

private theorem anchoredHomotopyFibreMap_congr (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [SimplyConnectedSpace Y']
    {f : C(X,Y)} {f' : C(X',Y')} {a a' : C(X,X')} {c c' : C(Y,Y')}
    (h : f'.comp a = c.comp f) (h' : f'.comp a' = c'.comp f)
    (ha : a = a') (hc : c = c') (b : Y) (d : Y') :
    anchoredHomotopyFibreMap R k a c h b d = anchoredHomotopyFibreMap R k a' c' h' b d := by
  subst a'
  subst c'
  rfl

theorem afsRationalFibreHomologyMap_square (R : Type u) [CommRing R] (k : ℕ)
    {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))) :
    anchoredHomotopyFibreMap R k (realizedSectionMap (afsHom a b sq) n J S).hom
        (realizedSectionMap (afsHom a b sq) n J (zeroRS n)).hom
        (congrArg TopCat.Hom.hom (realizedSectionMap_projection (afsHom a b sq) n J S)) x y ≫
      afsRationalFibreHomologyMap R k κ' n J S y w =
    afsRationalFibreHomologyMap R k κ n J S x z ≫
      anchoredHomotopyFibreMap R k (rationalSourceSectionMap a n J S).hom
        (rationalSourceSectionMap a n J (zeroRS n)).hom
        (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection a n J S)) z w := by
  let : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (SSet.toTop.obj (ratCompletionFunctor.obj ((A.X.sec n J).obj (zeroRS n)))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))))
  let : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (SSet.toTop.obj (ratCompletionFunctor.obj ((A'.X.sec n J).obj (zeroRS n)))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))))
  have hleft := anchoredHomotopyFibreMap_comp R k
    (f := (realizedProjection (afsObj κ) n J S).hom)
    (f' := (realizedProjection (afsObj κ') n J S).hom)
    (f'' := (rationalSourceProjection A' n J S).hom)
    (realizedSectionMap (afsHom a b sq) n J S).hom
    (realizedSectionMap (afsHom a b sq) n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (realizedSectionMap_projection (afsHom a b sq) n J S))
    (realizedAFSRationalProjection κ' n J S).hom
    (realizedAFSRationalProjection κ' n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_square κ' n J S))
    (compositeSquare (congrArg TopCat.Hom.hom (realizedSectionMap_projection (afsHom a b sq) n J S))
      (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_square κ' n J S))) x y w
  have hright := anchoredHomotopyFibreMap_comp R k
    (f := (realizedProjection (afsObj κ) n J S).hom)
    (f' := (rationalSourceProjection A n J S).hom)
    (f'' := (rationalSourceProjection A' n J S).hom)
    (realizedAFSRationalProjection κ n J S).hom
    (realizedAFSRationalProjection κ n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_square κ n J S))
    (rationalSourceSectionMap a n J S).hom
    (rationalSourceSectionMap a n J (zeroRS n)).hom
    (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection a n J S))
    (compositeSquare (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_square κ n J S))
      (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection a n J S))) x z w
  exact hleft.trans ((anchoredHomotopyFibreMap_congr R k _ _
    (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_natural a b sq n J S))
    (congrArg TopCat.Hom.hom (realizedAFSRationalProjection_natural a b sq n J (zeroRS n))) x w).trans hright.symm)

end StableAdams.RankOneFiberDegree
