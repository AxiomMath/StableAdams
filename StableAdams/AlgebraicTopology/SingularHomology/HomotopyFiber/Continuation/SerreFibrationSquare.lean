module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.HomotopyFiberComparison
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Anchored homology squares for strict Serre fibres. -/

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

abbrev anchoredStrictFibreMap (R : Type u) [CommRing R] (k : ℕ)
    {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'}
    [Fibration (TopCat.toSSet.map p')] [SimplyConnectedSpace B']
    (a : E ⟶ E') (c : B ⟶ B') (sq : a ≫ p' = p ≫ c) (b : B) (d : B') :=
  nH R k (TopCat.toSSet.map (fiberTopMap a c sq b)) ≫
    (orientationContinuation R k p' (c b) d).hom

theorem anchoredStrictFibreMap_toHomotopy (R : Type u) [CommRing R] (k : ℕ)
    {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'}
    (hp : IsSerreFibration p.hom) (hp' : IsSerreFibration p'.hom)
    [Fibration (TopCat.toSSet.map p')] [SimplyConnectedSpace B']
    (a : E ⟶ E') (c : B ⟶ B') (sq : a ≫ p' = p ≫ c) (b : B) (d : B') :
    anchoredStrictFibreMap R k a c sq b d ≫ (strictHomotopyFibreHomologyIso R k p' hp' d).hom =
      (strictHomotopyFibreHomologyIso R k p hp b).hom ≫ anchoredTopFibreMap R k a c sq b d := by
  have hc := strictHomotopyFibreHomologyIso_continuation R k p' hp' (c b) d
  have hn := congrArg (fun g => nH R k (TopCat.toSSet.map (TopCat.ofHom g)))
    (strictHomotopyFibreMap_natural a c sq b)
  rw [TopCat.ofHom_comp, Functor.map_comp, nH_comp,
    TopCat.ofHom_comp, Functor.map_comp, nH_comp] at hn
  change _ ≫ _ = nH R k (TopCat.toSSet.map (TopCat.ofHom (strictHomotopyFibreMap p b))) ≫ _
  change nH R k (TopCat.toSSet.map (TopCat.ofHom (strictHomotopyFibreMap p b))) ≫ _ =
    nH R k (TopCat.toSSet.map (fiberTopMap a c sq b)) ≫
      (strictHomotopyFibreHomologyIso R k p' hp' (c b)).hom at hn
  rw [Category.assoc, ← hc]
  unfold anchoredTopFibreMap anchoredHomotopyFibreMap
  rw [← Category.assoc, ← hn, Category.assoc]
  rfl

theorem anchoredStrictFibreMap_square (R : Type u) [CommRing R] (k : ℕ)
    {E₀ B₀ E₁ B₁ E₂ B₂ E₃ B₃ : TopCat.{u}}
    {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂} {p₃ : E₃ ⟶ B₃}
    (hp₀ : IsSerreFibration p₀.hom) (hp₁ : IsSerreFibration p₁.hom)
    (hp₂ : IsSerreFibration p₂.hom) (hp₃ : IsSerreFibration p₃.hom)
    (a₀₁ : E₀ ⟶ E₁) (c₀₁ : B₀ ⟶ B₁) (sq₀₁ : a₀₁ ≫ p₁ = p₀ ≫ c₀₁)
    (a₁₃ : E₁ ⟶ E₃) (c₁₃ : B₁ ⟶ B₃) (sq₁₃ : a₁₃ ≫ p₃ = p₁ ≫ c₁₃)
    (a₀₂ : E₀ ⟶ E₂) (c₀₂ : B₀ ⟶ B₂) (sq₀₂ : a₀₂ ≫ p₂ = p₀ ≫ c₀₂)
    (a₂₃ : E₂ ⟶ E₃) (c₂₃ : B₂ ⟶ B₃) (sq₂₃ : a₂₃ ≫ p₃ = p₂ ≫ c₂₃)
    (ha : a₀₁ ≫ a₁₃ = a₀₂ ≫ a₂₃) (hc : c₀₁ ≫ c₁₃ = c₀₂ ≫ c₂₃)
    [Fibration (TopCat.toSSet.map p₁)] [Fibration (TopCat.toSSet.map p₂)]
    [Fibration (TopCat.toSSet.map p₃)]
    [SimplyConnectedSpace B₁] [SimplyConnectedSpace B₂] [SimplyConnectedSpace B₃]
    (b₀ : B₀) (b₁ : B₁) (b₂ : B₂) (b₃ : B₃) :
    anchoredStrictFibreMap R k a₀₁ c₀₁ sq₀₁ b₀ b₁ ≫
        anchoredStrictFibreMap R k a₁₃ c₁₃ sq₁₃ b₁ b₃ =
      anchoredStrictFibreMap R k a₀₂ c₀₂ sq₀₂ b₀ b₂ ≫
        anchoredStrictFibreMap R k a₂₃ c₂₃ sq₂₃ b₂ b₃ := by
  apply (cancel_mono (strictHomotopyFibreHomologyIso R k p₃ hp₃ b₃).hom).1
  rw [Category.assoc (anchoredStrictFibreMap R k a₀₁ c₀₁ sq₀₁ b₀ b₁),
    Category.assoc (anchoredStrictFibreMap R k a₀₂ c₀₂ sq₀₂ b₀ b₂),
    anchoredStrictFibreMap_toHomotopy R k hp₁ hp₃ a₁₃ c₁₃ sq₁₃ b₁ b₃,
    anchoredStrictFibreMap_toHomotopy R k hp₂ hp₃ a₂₃ c₂₃ sq₂₃ b₂ b₃,
    ← Category.assoc (anchoredStrictFibreMap R k a₀₁ c₀₁ sq₀₁ b₀ b₁),
    ← Category.assoc (anchoredStrictFibreMap R k a₀₂ c₀₂ sq₀₂ b₀ b₂),
    anchoredStrictFibreMap_toHomotopy R k hp₀ hp₁ a₀₁ c₀₁ sq₀₁ b₀ b₁,
    anchoredStrictFibreMap_toHomotopy R k hp₀ hp₂ a₀₂ c₀₂ sq₀₂ b₀ b₂]
  simp only [Category.assoc,
    anchoredTopFibreMap_square R k a₀₁ c₀₁ sq₀₁ a₁₃ c₁₃ sq₁₃ a₀₂ c₀₂ sq₀₂
      a₂₃ c₂₃ sq₂₃ ha hc b₀ b₁ b₂ b₃]

end StableAdams.RankOneFiberDegree
