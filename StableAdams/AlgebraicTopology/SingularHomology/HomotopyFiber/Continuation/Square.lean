module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev anchoredTopFibreMap (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ⟶ X') (c : Y ⟶ Y') (sq : a ≫ f' = f ≫ c)
    [SimplyConnectedSpace Y'] (b : Y) (d : Y') :=
  anchoredHomotopyFibreMap R k a.hom c.hom (congrArg TopCat.Hom.hom sq) b d

theorem anchoredTopFibreMap_isIso (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ⟶ X') (c : Y ⟶ Y') (sq : a ≫ f' = f ≫ c)
    [SimplyConnectedSpace Y'] (b : Y) (d : Y')
    (ha : IsCubicalWeakEquivalence a.hom) (hc : IsCubicalWeakEquivalence c.hom) :
    IsIso (anchoredTopFibreMap R k a c sq b d) := by
  change IsIso ((homotopyFibreSquareHomologyIso R k a.hom c.hom
    (congrArg TopCat.Hom.hom sq) ha hc b).hom ≫
      (homotopyFibreContinuation R k f'.hom (c.hom b) d).hom)
  infer_instance

theorem anchoredTopFibreMap_comp (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' X'' Y'' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
    (a : X ⟶ X') (c : Y ⟶ Y') (sq : a ≫ f' = f ≫ c)
    (a' : X' ⟶ X'') (c' : Y' ⟶ Y'') (sq' : a' ≫ f'' = f' ≫ c')
    [SimplyConnectedSpace Y'] [SimplyConnectedSpace Y'']
    (b : Y) (d : Y') (e : Y'') :
    anchoredTopFibreMap R k a c sq b d ≫ anchoredTopFibreMap R k a' c' sq' d e =
      anchoredTopFibreMap R k (a ≫ a') (c ≫ c')
        (by rw [Category.assoc, sq', ← Category.assoc a, sq, Category.assoc]) b e :=
  anchoredHomotopyFibreMap_comp R k a.hom c.hom (congrArg TopCat.Hom.hom sq)
    a'.hom c'.hom (congrArg TopCat.Hom.hom sq') _ b d e

theorem anchoredTopFibreMap_square (R : Type u) [CommRing R] (k : ℕ)
    {X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : TopCat.{u}}
    {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}
    (a₀₁ : X₀ ⟶ X₁) (c₀₁ : Y₀ ⟶ Y₁) (sq₀₁ : a₀₁ ≫ f₁ = f₀ ≫ c₀₁)
    (a₁₃ : X₁ ⟶ X₃) (c₁₃ : Y₁ ⟶ Y₃) (sq₁₃ : a₁₃ ≫ f₃ = f₁ ≫ c₁₃)
    (a₀₂ : X₀ ⟶ X₂) (c₀₂ : Y₀ ⟶ Y₂) (sq₀₂ : a₀₂ ≫ f₂ = f₀ ≫ c₀₂)
    (a₂₃ : X₂ ⟶ X₃) (c₂₃ : Y₂ ⟶ Y₃) (sq₂₃ : a₂₃ ≫ f₃ = f₂ ≫ c₂₃)
    (ha : a₀₁ ≫ a₁₃ = a₀₂ ≫ a₂₃) (hc : c₀₁ ≫ c₁₃ = c₀₂ ≫ c₂₃)
    [SimplyConnectedSpace Y₁] [SimplyConnectedSpace Y₂] [SimplyConnectedSpace Y₃]
    (b₀ : Y₀) (b₁ : Y₁) (b₂ : Y₂) (b₃ : Y₃) :
    anchoredTopFibreMap R k a₀₁ c₀₁ sq₀₁ b₀ b₁ ≫
        anchoredTopFibreMap R k a₁₃ c₁₃ sq₁₃ b₁ b₃ =
      anchoredTopFibreMap R k a₀₂ c₀₂ sq₀₂ b₀ b₂ ≫
        anchoredTopFibreMap R k a₂₃ c₂₃ sq₂₃ b₂ b₃ := by
  rw [anchoredTopFibreMap_comp, anchoredTopFibreMap_comp]
  congr 1

end StableAdams.RankOneFiberDegree
