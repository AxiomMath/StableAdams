module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false
universe w v u
namespace StableAdams.RankOneFiberDegree

abbrev diagramFibreHomology (R : Type u) [CommRing R] (k : ℕ)
    {J : Type w} [Category.{v} J] (F : J ⥤ TopCat.{u}) {s t : J} (r : s ⟶ t)
    (b : F.obj t) :=
  homotopyFibreHomology R k (F.map r).hom b

def diagramFibreMap (R : Type u) [CommRing R] (k : ℕ)
    {J : Type w} [Category.{v} J] {F G : J ⥤ TopCat.{u}} (a : F ⟶ G)
    {s t : J} (r : s ⟶ t) [SimplyConnectedSpace (G.obj t)]
    (b : F.obj t) (d : G.obj t) :
    diagramFibreHomology R k F r b ⟶ diagramFibreHomology R k G r d :=
  anchoredTopFibreMap R k (a.app s) (a.app t) (a.naturality r).symm b d

theorem diagramFibreMap_isIso (R : Type u) [CommRing R] (k : ℕ)
    {J : Type w} [Category.{v} J] {F G : J ⥤ TopCat.{u}} (a : F ⟶ G)
    {s t : J} (r : s ⟶ t) [SimplyConnectedSpace (G.obj t)]
    (b : F.obj t) (d : G.obj t)
    (hs : IsCubicalWeakEquivalence (a.app s).hom)
    (ht : IsCubicalWeakEquivalence (a.app t).hom) :
    IsIso (diagramFibreMap R k a r b d) :=
  anchoredTopFibreMap_isIso R k (a.app s) (a.app t) (a.naturality r).symm b d hs ht

def diagramFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {J : Type w} [Category.{v} J] {F G : J ⥤ TopCat.{u}} (a : F ⟶ G)
    {s t : J} (r : s ⟶ t) [SimplyConnectedSpace (G.obj t)]
    (b : F.obj t) (d : G.obj t)
    (hs : IsCubicalWeakEquivalence (a.app s).hom)
    (ht : IsCubicalWeakEquivalence (a.app t).hom) :
    diagramFibreHomology R k F r b ≅ diagramFibreHomology R k G r d := by
  have := diagramFibreMap_isIso R k a r b d hs ht
  exact asIso (diagramFibreMap R k a r b d)

theorem diagramFibreMap_equivariant (R : Type u) [CommRing R] (k : ℕ)
    {J : Type w} [Category.{v} J] {F G : J ⥤ TopCat.{u}}
    (a : F ⟶ G) (f : F ⟶ F) (g : G ⟶ G) (sq : f ≫ a = a ≫ g)
    {s t : J} (r : s ⟶ t) [SimplyConnectedSpace (F.obj t)] [SimplyConnectedSpace (G.obj t)]
    (b b' : F.obj t) (d d' : G.obj t) :
    diagramFibreMap R k f r b b' ≫ diagramFibreMap R k a r b' d' =
      diagramFibreMap R k a r b d ≫ diagramFibreMap R k g r d d' :=
  anchoredTopFibreMap_square R k
    (f.app s) (f.app t) (f.naturality r).symm
    (a.app s) (a.app t) (a.naturality r).symm
    (a.app s) (a.app t) (a.naturality r).symm
    (g.app s) (g.app t) (g.naturality r).symm
    (NatTrans.congr_app sq s) (NatTrans.congr_app sq t) b b' d d'

end StableAdams.RankOneFiberDegree
