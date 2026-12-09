module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Totals, fibers and equivalence edges of left fibrations

For a left fibration `p : E → S` over a quasicategory: `E` is a quasicategory; every strict vertex fiber
is Kan; every edge is coCartesian (prefix-slice convention); and an edge of `E` is an equivalence iff
its base edge is. For the converse, lifting the left horn `Λ⁰[2]` with `01 = e`, `02 = 1_x` over an
inverse triangle `(α, β, 1)` of the base gives `g` with `[e][g] = 1` lying over the equivalence `β`;
repeating for `g` gives `g'` with `[g][g'] = 1`, so `[g]` is invertible and so is `[e]`. Over an
ordinary category `B`, edges over isomorphisms are equivalences.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace LeftFibTot

open SSet QCat Core PrefixSlice

variable {E S : SSet.{u}} (p : E ⟶ S) [Quasicategory S] (hp : leftFibrations p)

include hp

/-- **Strict fibers are Kan.** -/
theorem fib_kan (b : S _⦋0⦌) : KanComplex (ContrFiber.fib p b : SSet.{u}) := by
  apply kanComplex_of_leftKan
  have h₁ : leftFibrations (ContrFiber.toPt0 (ContrFiber.fib p b : SSet.{u})) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (ContrFiber.fib_isPullback p b) hp
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    ⟨⟨terminal.from _ ≫ (ContrFiber.toPt0 (⊤_ SSet.{u})), stdSimplex.isTerminalObj₀.hom_ext _ _,
      terminal.hom_ext _ _⟩⟩
  have h₂ : leftFibrations (terminal.from (Δ[0] : SSet.{u})) := MorphismProperty.rlp_of_isIso _ _
  have := (leftHornInclusions.{u}.rlp).comp_mem _ _ h₁ h₂
  rwa [show ContrFiber.toPt0 _ ≫ terminal.from (Δ[0] : SSet.{u}) = terminal.from _ from terminal.hom_ext _ _] at this

/-- A `1`-simplex of a nerve. -/
abbrev n1 {B : Type u} [SmallCategory B] {x y : B} (f : x ⟶ y) : (nerve B) _⦋1⦌ := ComposableArrows.mk₁ f

/-- A `2`-simplex of a nerve. -/
abbrev n2 {B : Type u} [SmallCategory B] {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : (nerve B) _⦋2⦌ :=
  ComposableArrows.mk₂ f g

/-- A vertex of a nerve. -/
abbrev n0 {B : Type u} [SmallCategory B] (x : B) : (nerve B) _⦋0⦌ := ComposableArrows.mk₀ x

section NerveFaces

variable {B : Type u} [SmallCategory B] {x y z : B} (f : x ⟶ y) (g : y ⟶ z)

omit [Quasicategory S] hp in
lemma n2_δ2 : (nerve B).δ 2 (n2 f g) = n1 f := nerve.δ₂_mk₂_eq f g
omit [Quasicategory S] hp in
lemma n2_δ0 : (nerve B).δ 0 (n2 f g) = n1 g := nerve.δ₀_mk₂_eq f g
omit [Quasicategory S] hp in
lemma n2_δ1 : (nerve B).δ 1 (n2 f g) = n1 (f ≫ g) := nerve.δ₁_mk₂_eq f g
omit [Quasicategory S] hp in
lemma n1_δ1 : (nerve B).δ 1 (n1 f) = n0 x := ComposableArrows.ext₀ rfl
omit [Quasicategory S] hp in
lemma n1_δ0 : (nerve B).δ 0 (n1 f) = n0 y := ComposableArrows.ext₀ rfl
omit [Quasicategory S] hp in
lemma n0_σ0 : (nerve B).σ 0 (n0 x) = n1 (𝟙 x) := nerve.σ₀_mk₀_eq x

end NerveFaces

omit [Quasicategory S] hp in
/-- **Edges of a nerve given by isomorphisms are equivalences.** -/
theorem isEquivEdge_nerve_iso {B : Type u} [SmallCategory B] {x y : B} (f : x ⟶ y) [IsIso f] :
    IsEquivEdge (SSet.Edge.mk' (n1 f)) := by
  have h := isEquivEdge_of_inverse (Y := nerve B) (yonedaEquiv.symm (n1 f)) (yonedaEquiv.symm (n1 (inv f)))
    (yonedaEquiv.symm (n2 f (inv f))) (yonedaEquiv.symm (n2 (inv f) f))
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ2])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ0])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ1, IsIso.hom_inv_id,
      stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.σ_comp_yonedaEquiv_symm, n1_δ1, n0_σ0])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ2])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ0])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, n2_δ1, IsIso.inv_hom_id,
      stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.σ_comp_yonedaEquiv_symm, n1_δ0, n0_σ0])
  exact MarkedRect.isEquivEdge_of_eq (Equiv.apply_symm_apply _ _) h

end LeftFibTot

end StableAdams.SectionedFibrationClassification
