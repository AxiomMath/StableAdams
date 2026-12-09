module

public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TotInterchange
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.MatchingObject
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed homotopy limit under explicit resolution-stage hypotheses

Let `R_p = resolutionFunctor (simplicialMonad (ZMod p))`, so that
`completionFunctor₀ p = R_p ⋙ Tot`. For `α : F ⟶ G` of diagrams `I ⥤ SSet.{0}` put
`η = whiskerRight α R_p` and, for a cosimplicial degree `s`, `η_s = ((flipFunctor _ _ _).map η).app s`.

* `holim_map_completion_eq`: `holim (C(α)) = holim (Tot (η))`, definitionally.
* `holim_completion_square`: the actual naturality square through `holimTotIso`,
  `holim(C(α)) ≫ iso(G).hom = iso(F).hom ≫ Tot(holim ∘ η_•)`.
* **`completedHolim_of_stages`**: if every `R_p (F i)` and `R_p (G i)` is Reedy fibrant and every
  stage `(holim I).map η_s` is a weak equivalence, then
  `(holim I).map (whiskerRight α (completionFunctor₀ p))` is a weak equivalence.
* `completedHolim_of_stages_pointed`: the same with the Reedy fibrancy derived from objectwise
  vertices of `F` and `G` (`StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.reedyFibrant`).

The stage hypotheses are stated explicitly; they are not derived from any cohomological input.
-/

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory Opposite Simplicial SSet HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.Reedy HoLim

variable {I : Type u₁} [Category.{v₁} I] (p : ℕ)

/-- The affine resolution functor `R_p`. -/
abbrev Rp : SSet.{0} ⥤ CosimplicialObject SSet.{0} := resolutionFunctor (simplicialMonad (ZMod p))

/-- The cosimplicial stages `η_s` of `R_p(α)`. -/
abbrev stageMap {F G : I ⥤ SSet.{0}} (α : F ⟶ G) (s : SimplexCategory) :
    (F ⋙ Rp p).flip.obj s ⟶ (G ⋙ Rp p).flip.obj s :=
  ((flipFunctor _ _ _).map (Functor.whiskerRight α (Rp p))).app s

lemma holim_map_completion_eq {F G : I ⥤ SSet.{0}} (α : F ⟶ G) :
    (holim I).map (Functor.whiskerRight α (completionFunctor₀ p)) =
      (holim I).map (Functor.whiskerRight (Functor.whiskerRight α (Rp p)) Tot.{0}) :=
  rfl

/-- **The naturality square for the completed map.** -/
lemma holim_completion_square {F G : I ⥤ SSet.{0}} (α : F ⟶ G) :
    (holim I).map (Functor.whiskerRight α (completionFunctor₀ p)) ≫ (holimTotIso (G ⋙ Rp p)).hom =
      (holimTotIso (F ⋙ Rp p)).hom ≫
        Tot.{max u₁ v₁}.map (Functor.whiskerRight ((flipFunctor _ _ _).map
          (Functor.whiskerRight α (Rp p))) (holim I)) :=
  holimTotIso_naturality (Functor.whiskerRight α (Rp p))

/-- **The completed `holim` comparison under explicit stage hypotheses.** -/
theorem completedHolim_of_stages {F G : I ⥤ SSet.{0}} (α : F ⟶ G)
    (hF : ∀ i, ReedyFibrant ((F ⋙ Rp p).obj i)) (hG : ∀ i, ReedyFibrant ((G ⋙ Rp p).obj i))
    (hs : ∀ s, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((holim I).map (stageMap p α s))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      ((holim I).map (Functor.whiskerRight α (completionFunctor₀ p))) := by
  have hFh := (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_isFibrant _).1
    (reedyFibrant_holim (F ⋙ Rp p) hF)
  have hGh := (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_isFibrant _).1
    (reedyFibrant_holim (G ⋙ Rp p) hG)
  have hT : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (Tot.{max u₁ v₁}.map (Functor.whiskerRight ((flipFunctor _ _ _).map
        (Functor.whiskerRight α (Rp p))) (holim I))) :=
    StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_weakEquivalence_of_reedy _ hFh hGh hs
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      ((holim I).map (Functor.whiskerRight α (completionFunctor₀ p)) ≫
        (holimTotIso (G ⋙ Rp p)).hom) := by
    rw [holim_completion_square]
    exact (@StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)).comp hT
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (@StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)) h2

/-- **The same, with Reedy fibrancy from objectwise vertices.** -/
theorem completedHolim_of_stages_pointed {F G : I ⥤ SSet.{0}} (α : F ⟶ G)
    (xF : ∀ i, (F.obj i) _⦋0⦌) (xG : ∀ i, (G.obj i) _⦋0⦌)
    (hs : ∀ s, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((holim I).map (stageMap p α s))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      ((holim I).map (Functor.whiskerRight α (completionFunctor₀ p))) :=
  completedHolim_of_stages p α
    (fun i => StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.reedyFibrant (ZMod p) (F.obj i) (xF i))
    (fun i => StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution.reedyFibrant (ZMod p) (G.obj i) (xG i)) hs

end HolimTot

end StableAdams.EtaleHomotopyType
