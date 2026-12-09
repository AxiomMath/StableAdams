module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Sites.Sieves.Presieve
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy-cartesian calculus: products over a point and right cancellation

Generic simplicial lemmas in the
convention `ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact`:

* `isSharp_toPoint`, `isSharp_snd`: maps to `Δ[0]`, hence product projections `X × Y → Y`, are
  sharp (base change along them preserves weak equivalences);
* `isHomotopyCartesian_prod`: for `Z` with at most one simplex in each degree and any
  `t : X → Z`, `z : Z → Y`, the square `X → X × Y` (`x ↦ (x, z t x)`) over `z : Z → Y` with right
  map the projection is homotopy cartesian (no Kan hypothesis on `X`);
* `isHomotopyCartesian_congr`: rewriting the maps of a square;
* `isHomotopyCartesian_paste_right`: for a ladder whose left square and outer rectangle are
  homotopy cartesian, the right square is homotopy cartesian provided every vertex of the middle
  base comes from the left base (derived-fibre criterion `PuncturedCellRetraction.isHomotopyCartesian_iff_fibres`
  and composition of derived-fibre maps).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

attribute [local instance] KanQuillen.modelCategory

lemma weakEquivalences_iff_sSetW {X Y : SSet.{u}} (f : X ⟶ Y) :
    weakEquivalences SSet.{u} f ↔ SSetW.IsWeakEquivalence f := by
  rw [← HomotopicalAlgebra.weakEquivalence_iff, KanQuillen.weakEquivalence_iff]

/-- Maps to the point are sharp. -/
theorem isSharp_toPoint (X : SSet.{u}) : IsSharp (SSet.stdSimplex.isTerminalObj₀.{u}.from X) := by
  intro A A' a a' u hu hw
  let t := SSet.stdSimplex.isTerminalObj₀.{u}
  have ha : a = t.from A := t.hom_ext _ _
  have ha' : a' = t.from A' := t.hom_ext _ _
  subst ha ha'
  have hA := IsPullback.of_is_product' (tensorProductIsBinaryProduct X A) t
  have hA' := IsPullback.of_is_product' (tensorProductIsBinaryProduct X A') t
  refine (W_of_iso_arrow (f := X ◁ u) hA.isoPullback hA'.isoPullback ?_).1 ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst, sharpMap_fst,
        IsPullback.isoPullback_hom_fst, whiskerLeft_fst]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, sharpMap_snd,
        IsPullback.isoPullback_hom_snd_assoc, whiskerLeft_snd]
  · rw [weakEquivalences_iff_sSetW] at hw ⊢
    exact SSetW.isWeakEquivalence_whiskerLeft hw X

/-- Product projections are sharp. -/
theorem isSharp_snd (X Y : SSet.{u}) : IsSharp (snd X Y) :=
  IsSharp.of_isPullback (IsPullback.of_is_product' (tensorProductIsBinaryProduct X Y)
    SSet.stdSimplex.isTerminalObj₀) (isSharp_toPoint X)

/-- **Products over a point.** If `Z` has at most one simplex in each degree, the square
`x ↦ (x, z (t x))`, `X → X × Y`, over `z : Z → Y` with right map the projection is homotopy
cartesian. -/
theorem isHomotopyCartesian_prod {X Y Z : SSet.{u}} (hZ : ∀ K, Subsingleton (Z.obj K))
    (t : X ⟶ Z) (z : Z ⟶ Y) :
    IsHomotopyCartesian sSetFact z (snd X Y) t (lift (𝟙 X) (t ≫ z)) (by simp) := by
  have h : IsPullback (lift (𝟙 X) (t ≫ z)) t (snd X Y) z := by
    refine PointedSimplicialSetModel.isPullback_of_app (by simp) fun K => ?_
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · exact congrArg (fun φ => NatTrans.app φ K) (by simp : lift (𝟙 X) (t ≫ z) ≫ snd X Y = t ≫ z)
    · intro x₁ x₂ ⟨h₁, _⟩
      exact congrArg Prod.fst h₁
    · rintro ⟨x, y⟩ c e
      refine ⟨x, ?_, Subsingleton.elim _ _⟩
      change (x, z.app K (t.app K x)) = (x, y)
      have e' : y = z.app K c := e
      rw [e', Subsingleton.elim (t.app K x) c]
  exact isHomotopyCartesian_of_isPullback_of_isSharp h (isSharp_snd X Y)

/-- Rewriting the bottom and top maps of a square. -/
lemma isHomotopyCartesian_congr {A B D P : SSet.{u}} {a a' : A ⟶ D} {b : B ⟶ D} {pa : P ⟶ A}
    {pb pb' : P ⟶ B} (w : pa ≫ a = pb ≫ b) (ha : a = a') (hb : pb = pb') :
    IsHomotopyCartesian sSetFact a b pa pb w ↔
      IsHomotopyCartesian sSetFact a' b pa pb' (ha ▸ hb ▸ w) := by
  subst ha hb; rfl

/-- **Right cancellation.** In a ladder `X₀ → X₁ → X₂` over `Y₀ → Y₁ → Y₂`, if the left square and
the outer rectangle are homotopy cartesian and every vertex of `Y₁` lies in the image of `Y₀`, the
right square is homotopy cartesian. -/
theorem isHomotopyCartesian_paste_right {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hl : IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl)
    (ho : IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
      (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]))
    (hsurj : ∀ b : Y₁ _⦋0⦌, ∃ b₀ : Y₀ _⦋0⦌, g₀.app _ b₀ = b) :
    IsHomotopyCartesian sSetFact g₁ v₂ v₁ f₁ wr := by
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_fibres] at hl ho ⊢
  intro b
  obtain ⟨b₀, rfl⟩ := hsurj b
  have hcomp : PuncturedCellRetraction.derivedFibreMap v₀ v₁ f₀ g₀ wl b₀ ≫
      PuncturedCellRetraction.derivedFibreMap v₁ v₂ f₁ g₁ wr (g₀.app _ b₀) =
      PuncturedCellRetraction.derivedFibreMap v₀ v₂ (f₀ ≫ f₁) (g₀ ≫ g₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) b₀ := by
    unfold PuncturedCellRetraction.derivedFibreMap
    rw [hPullbackMap_comp]
    exact PuncturedCellRetraction.hPullbackMap_congr _ _ _ _ _ _ _ (Category.comp_id _) rfl rfl
  exact SSetW.IsWeakEquivalence.of_comp_right (hl b₀) (hcomp ▸ ho b₀)

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
