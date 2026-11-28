module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem anchoredHomotopyFibreMap_mono_of_at (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    [SimplyConnectedSpace Y] [SimplyConnectedSpace Y']
    {f : C(X,Y)} {f' : C(X',Y')} (a : C(X,X')) (c : C(Y,Y'))
    (sq : f'.comp a = c.comp f) (b₀ b : Y) (d : Y')
    (h : Mono (nH R k (TopCat.toSSet.map
      (TopCat.ofHom (homotopyFibreSquareMap a c sq b₀))))) :
    Mono (anchoredHomotopyFibreMap R k a c sq b d) := by
  have hn := homotopyFibreSquareMap_continuation R k a c sq b b₀
  have : Mono (nH R k (TopCat.toSSet.map
      (TopCat.ofHom (homotopyFibreSquareMap a c sq b))) ≫
      (homotopyFibreContinuation R k f' (c b) (c b₀)).hom) := by
    rw [hn]
    infer_instance
  have : Mono (nH R k (TopCat.toSSet.map
      (TopCat.ofHom (homotopyFibreSquareMap a c sq b)))) :=
    mono_of_mono _ (homotopyFibreContinuation R k f' (c b) (c b₀)).hom
  unfold anchoredHomotopyFibreMap
  infer_instance

end StableAdams.RankOneFiberDegree
