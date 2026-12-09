module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev singularRealizationFunctor : TopCat.{u} ⥤ TopCat.{u} :=
  TopCat.toSSet ⋙ SSet.toTop

theorem singularRealization_square {X Y X' Y' : TopCat.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (c : Y ⟶ Y')
    (sq : a ≫ f' = f ≫ c) :
    singularRealizationFunctor.map a ≫ singularRealizationFunctor.map f' =
      singularRealizationFunctor.map f ≫ singularRealizationFunctor.map c := by
  rw [← Functor.map_comp, sq, Functor.map_comp]

theorem singularRealization_anchoredFibreMap_mono (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ⟶ X') (c : Y ⟶ Y') (sq : a ≫ f' = f ≫ c)
    [SimplyConnectedSpace Y] [SimplyConnectedSpace Y']
    [SimplyConnectedSpace (singularRealizationFunctor.obj Y')]
    (b : singularRealizationFunctor.obj Y) (d : singularRealizationFunctor.obj Y')
    (h : Mono (anchoredTopFibreMap R k a c sq
      ((sSetTopAdj.counit.app Y).hom b) ((sSetTopAdj.counit.app Y').hom d))) :
    Mono (anchoredTopFibreMap R k (singularRealizationFunctor.map a)
      (singularRealizationFunctor.map c) (singularRealization_square a c sq) b d) := by
  let F := singularRealizationFunctor.{u}
  let eX : F.obj X ⟶ X := sSetTopAdj.counit.app X
  let eY : F.obj Y ⟶ Y := sSetTopAdj.counit.app Y
  let eX' : F.obj X' ⟶ X' := sSetTopAdj.counit.app X'
  let eY' : F.obj Y' ⟶ Y' := sSetTopAdj.counit.app Y'
  have esq : eX ≫ f = F.map f ≫ eY := (sSetTopAdj.counit.naturality f).symm
  have esq' : eX' ≫ f' = F.map f' ≫ eY' := (sSetTopAdj.counit.naturality f').symm
  have hs := anchoredTopFibreMap_square R k
    (f₀ := F.map f) (f₁ := F.map f') (f₂ := f) (f₃ := f')
    (F.map a) (F.map c) (singularRealization_square a c sq)
    eX' eY' esq' eX eY esq a c sq
    (sSetTopAdj.counit.naturality a) (sSetTopAdj.counit.naturality c)
    b d (eY.hom b) (eY'.hom d)
  have : IsIso (anchoredTopFibreMap R k eX eY esq b (eY.hom b)) :=
    anchoredTopFibreMap_isIso R k eX eY esq b (eY.hom b)
      (SingularCounitTriad.isCubicalWeakEquivalence_counit X)
      (SingularCounitTriad.isCubicalWeakEquivalence_counit Y)
  have : Mono (anchoredTopFibreMap R k (F.map a) (F.map c)
      (singularRealization_square a c sq) b d ≫
      anchoredTopFibreMap R k eX' eY' esq' d (eY'.hom d)) := by
    rw [hs]
    infer_instance
  exact mono_of_mono _ (anchoredTopFibreMap R k eX' eY' esq' d (eY'.hom d))

end StableAdams.RankOneFiberDegree
