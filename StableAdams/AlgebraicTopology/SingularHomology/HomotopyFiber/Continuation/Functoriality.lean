module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (R : Type u) [CommRing R] (k : ℕ)
variable {X Y X' Y' X'' Y'' : Type u}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
variable [TopologicalSpace X''] [TopologicalSpace Y'']
variable {f : C(X, Y)} {f' : C(X', Y')} {f'' : C(X'', Y'')}

theorem homotopyFibreSquareMap_continuation (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) [SimplyConnectedSpace Y] [SimplyConnectedSpace Y'] (b d : Y) :
    nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq b))) ≫
        (homotopyFibreContinuation R k f' (c b) (c d)).hom =
      (homotopyFibreContinuation R k f b d).hom ≫
        nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq d))) := by
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap f))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap f)
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap f'))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap f')
  exact orientationContinuation_naturality R k (TopCat.ofHom (endpointMap f))
    (p' := TopCat.ofHom (endpointMap f'))
    (TopCat.ofHom (mappingPathMap a c sq)) (TopCat.ofHom c)
    (TopCat.hom_ext (endpointMap_mappingPathMap a c sq)) b d

theorem homotopyFibreContinuation_comp [SimplyConnectedSpace Y] (b c d : Y) :
    homotopyFibreContinuation R k f b c ≪≫ homotopyFibreContinuation R k f c d =
      homotopyFibreContinuation R k f b d := by
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap f))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap f)
  exact orientationContinuation_comp R k (TopCat.ofHom (endpointMap f)) b c d

def anchoredHomotopyFibreMap (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) [SimplyConnectedSpace Y'] (b : Y) (d : Y') :
    homotopyFibreHomology R k f b ⟶ homotopyFibreHomology R k f' d :=
  nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq b))) ≫
    (homotopyFibreContinuation R k f' (c b) d).hom

theorem homotopyFibreSquareMap_comp (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (a' : C(X', X'')) (c' : C(Y', Y''))
    (sq' : f''.comp a' = c'.comp f')
    (sqc : f''.comp (a'.comp a) = (c'.comp c).comp f) (b : Y) :
    (homotopyFibreSquareMap a' c' sq' (c b)).comp (homotopyFibreSquareMap a c sq b) =
      homotopyFibreSquareMap (a'.comp a) (c'.comp c) sqc b := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun (mappingPathMap_comp a c sq a' c' sq' sqc) z.1

theorem anchoredHomotopyFibreMap_comp (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (a' : C(X', X'')) (c' : C(Y', Y''))
    (sq' : f''.comp a' = c'.comp f')
    (sqc : f''.comp (a'.comp a) = (c'.comp c).comp f)
    [SimplyConnectedSpace Y'] [SimplyConnectedSpace Y'']
    (b : Y) (d : Y') (e : Y'') :
    anchoredHomotopyFibreMap R k a c sq b d ≫ anchoredHomotopyFibreMap R k a' c' sq' d e =
      anchoredHomotopyFibreMap R k (a'.comp a) (c'.comp c) sqc b e := by
  have hn := homotopyFibreSquareMap_continuation R k a' c' sq' (c b) d
  have hc := congrArg Iso.hom (homotopyFibreContinuation_comp R k (f := f'') (c' (c b)) (c' d) e)
  have hm := congrArg (fun g => nH R k (TopCat.toSSet.map (TopCat.ofHom g)))
    (homotopyFibreSquareMap_comp a c sq a' c' sq' sqc b)
  rw [TopCat.ofHom_comp, Functor.map_comp, nH_comp] at hm
  simp only [Iso.trans_hom] at hc
  simp only [anchoredHomotopyFibreMap, Category.assoc]
  rw [← Category.assoc (homotopyFibreContinuation R k f' (c b) d).hom, ← hn]
  simp only [Category.assoc]
  rw [hc, ← Category.assoc, hm]
  rfl

end StableAdams.RankOneFiberDegree
