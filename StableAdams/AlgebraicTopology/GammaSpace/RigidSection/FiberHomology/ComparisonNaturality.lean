module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.HomotopyFiberNaturality
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.HomotopyFiberComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem strictHomotopyFibreMap_natural {E B E' B' : TopCat.{u}}
    {p : E ⟶ B} {p' : E' ⟶ B'} (a : E ⟶ E') (c : B ⟶ B')
    (sq : a ≫ p' = p ≫ c) (b : B) :
    (homotopyFibreSquareMap a.hom c.hom (congrArg TopCat.Hom.hom sq) b).comp
        (strictHomotopyFibreMap p b) =
      (strictHomotopyFibreMap p' (c b)).comp (fiberTopMap a c sq b).hom := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun (mappingPathMap_comp_const a.hom c.hom (congrArg TopCat.Hom.hom sq)) z.1

theorem strictHomotopyFibreHomologyIso_continuation (R : Type u) [CommRing R] (k : ℕ)
    {E B : TopCat.{u}} (p : E ⟶ B) (hp : IsSerreFibration p.hom)
    [SimplyConnectedSpace B] (b d : B) :
    (strictHomotopyFibreHomologyIso R k p hp b).hom ≫
        (homotopyFibreContinuation R k p.hom b d).hom =
      (have : Fibration (TopCat.toSSet.map p) := isKanFibration_toSSet_map p hp
       (orientationContinuation R k p b d).hom) ≫
        (strictHomotopyFibreHomologyIso R k p hp d).hom := by
  let : Fibration (TopCat.toSSet.map p) := isKanFibration_toSSet_map p hp
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap p.hom))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap p.hom)
  exact orientationContinuation_naturality R k p
    (p' := TopCat.ofHom (endpointMap p.hom)) (TopCat.ofHom (mappingPathConst p.hom))
    (𝟙 B) rfl b d

def anchoredReplacedFibreHomologyMap (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n))) :
    anchoredFibreHomology R k A n J S x ⟶ anchoredFibreHomology R k B n J S y :=
  nH R k (TopCat.toSSet.map (replacedFibreMap f n J S x)) ≫
    (orientationContinuation R k (realizedProjection (RF.obj B) n J S)
      (realizedSectionMap (RF.map f) n J (zeroRS n) x) y).hom

theorem anchoredReplacedFibreHomologyMap_toHomotopy (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n))) :
    anchoredReplacedFibreHomologyMap R k f n J S x y ≫
        (strictHomotopyFibreHomologyIso R k (realizedProjection (RF.obj B) n J S)
          (replacedProjection_serre B n J S) y).hom =
      (strictHomotopyFibreHomologyIso R k (realizedProjection (RF.obj A) n J S)
        (replacedProjection_serre A n J S) x).hom ≫
        anchoredSectionHomotopyFibreMap R k (RF.map f) n J S x y := by
  have hc := strictHomotopyFibreHomologyIso_continuation R k
    (realizedProjection (RF.obj B) n J S) (replacedProjection_serre B n J S)
    (realizedSectionMap (RF.map f) n J (zeroRS n) x) y
  have hn := congrArg (fun g => nH R k (TopCat.toSSet.map (TopCat.ofHom g)))
    (strictHomotopyFibreMap_natural (realizedSectionMap (RF.map f) n J S)
      (realizedSectionMap (RF.map f) n J (zeroRS n))
      (realizedSectionMap_projection (RF.map f) n J S) x)
  rw [TopCat.ofHom_comp, Functor.map_comp, nH_comp,
    TopCat.ofHom_comp, Functor.map_comp, nH_comp] at hn
  unfold anchoredReplacedFibreHomologyMap anchoredSectionHomotopyFibreMap anchoredHomotopyFibreMap
  rw [Category.assoc, ← hc]
  change _ = nH R k (TopCat.toSSet.map (TopCat.ofHom (strictHomotopyFibreMap
      (realizedProjection (RF.obj A) n J S) x))) ≫ _
  change nH R k (TopCat.toSSet.map (TopCat.ofHom (strictHomotopyFibreMap
      (realizedProjection (RF.obj A) n J S) x))) ≫ _ =
    nH R k (TopCat.toSSet.map (replacedFibreMap f n J S x)) ≫
      (strictHomotopyFibreHomologyIso R k (realizedProjection (RF.obj B) n J S)
        (replacedProjection_serre B n J S) (realizedSectionMap (RF.map f) n J (zeroRS n) x)).hom at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  rfl

theorem sectionReplacementFibreHomologyIso_toHomotopy (R : Type u) [CommRing R] (k : ℕ)
    (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n))) :
    (sectionReplacementFibreHomologyIso R k A n J S x y).hom ≫
        (strictHomotopyFibreHomologyIso R k (realizedProjection (RF.obj A) n J S)
          (replacedProjection_serre A n J S) y).hom =
      (sectionReplacementHomotopyFibreHomologyIso R k A n J S x y).hom := by
  have hc := strictHomotopyFibreHomologyIso_continuation R k
    (realizedProjection (RF.obj A) n J S) (replacedProjection_serre A n J S)
    (realizedSectionMap (ηR.app A) n J (zeroRS n) x) y
  simp only [sectionReplacementFibreHomologyIso, sectionReplacementHomotopyFibreHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hc, Iso.inv_hom_id_assoc]

theorem sectionReplacementFibreHomologyIso_natural (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj ((B.X.sec n J).obj (zeroRS n)))
    (x' : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))
    (y' : SSet.toTop.obj (((RF.obj B).X.sec n J).obj (zeroRS n))) :
    anchoredSectionHomotopyFibreMap R k f n J S x y ≫
        (sectionReplacementFibreHomologyIso R k B n J S y y').hom =
      (sectionReplacementFibreHomologyIso R k A n J S x x').hom ≫
        anchoredReplacedFibreHomologyMap R k f n J S x' y' := by
  apply (cancel_mono (strictHomotopyFibreHomologyIso R k
    (realizedProjection (RF.obj B) n J S) (replacedProjection_serre B n J S) y').hom).1
  rw [Category.assoc, sectionReplacementFibreHomologyIso_toHomotopy, Category.assoc,
    anchoredReplacedFibreHomologyMap_toHomotopy, ← Category.assoc,
    sectionReplacementFibreHomologyIso_toHomotopy]
  simp only [sectionReplacementHomotopyFibreHomologyIso_hom]
  exact anchoredSectionHomotopyFibreMap_eta_natural R k f n J S x y x' y'

end StableAdams.RankOneFiberDegree
