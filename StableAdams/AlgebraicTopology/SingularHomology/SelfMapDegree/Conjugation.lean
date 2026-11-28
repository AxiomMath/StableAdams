module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

theorem homologyMap_nsmul_of_nH (R : Type u) [CommRing R] (k s : ℕ)
    {Z : SSet.{u}} (f : Z ⟶ Z) (h : nH R k f = s • 𝟙 _) :
    SSet.homologyMap f (ModuleCat.of R R) k = s • 𝟙 _ := by
  let c := HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) k
  haveI : IsIso c := (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hnat : c ≫ nH R k f = SSet.homologyMap f (ModuleCat.of R R) k ≫ c := by
    dsimp [c]
    rw [nH, ← HomologicalComplex.homologyMap_comp, SSet.homologyMap,
      ← HomologicalComplex.homologyMap_comp, SSet.toNormalizedChainComplex_normalizedChainComplexMap]
  apply (cancel_mono c).1
  rw [← hnat, h, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id,
    Category.id_comp]

theorem frameLabel_homologyMap_nsmul (R : Type u) [CommRing R] (k s : ℕ)
    {X F : TopCat.{u}} (forward : X ⟶ F) (inverse : F ⟶ X)
    (f : F ⟶ F) (label : X ⟶ X)
    (hlabel : label = forward ≫ f ≫ inverse)
    (hInv : (forward ≫ inverse).hom.Homotopy (𝟙 X : X ⟶ X).hom)
    (hScalar : nH R k (TopCat.toSSet.map f) = s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map label) (ModuleCat.of R R) k = s • 𝟙 _ := by
  have hid : nH R k (TopCat.toSSet.map (forward ≫ inverse)) = 𝟙 _ := by
    have hh := nH_eq_of_homologyMap_eq R k
      (SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet hInv) (ModuleCat.of R R) k)
    have hi := congrArg (fun a : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj X => nH R k a)
      (CategoryTheory.Functor.map_id TopCat.toSSet X)
    exact hh.trans (hi.trans (nH_id R k (TopCat.toSSet.obj X)))
  apply homologyMap_nsmul_of_nH R k s
  rw [hlabel, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, nH_comp, nH_comp, hScalar,
    Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    ← nH_comp, ← CategoryTheory.Functor.map_comp, hid]

end StableAdams.RankOneFiberDegree
