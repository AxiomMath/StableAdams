module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FundamentalGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgePathPresentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of positive edge loops; the π₁ isomorphism of a weak equivalence

For any map `f : K ⟶ L` of simplicial sets and a loop vertex `σ` of `LMap x x`:

* `pushLoop f σ`: the loop vertex `f(σ)` of `LMap (f x) (f x)`;
* `edgeLoop_natural`: `π₁|f|` (at the literal realized vertex, `FundamentalGroup.mapOfEq` with the
  actual vertex naturality equation) sends the positive edge loop of `σ` to that of `f(σ)`;
* `piOneMulEquivOfWeak f hf x`: for a weak equivalence `f`, the induced map
  `FundamentalGroup |K| (vertex x) →* FundamentalGroup |L| (vertex (f x))` is bijective; its
  underlying function is literally `FundamentalGroup.mapOfEq |f| _`.
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SingularCube
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

variable {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌)

/-- The image loop vertex `f(σ)` of `LMap (f x) (f x)`. -/
def pushLoop (s : (Core.LMap x x) _⦋0⦌) : (Core.LMap (f.app _ x) (f.app _ x)) _⦋0⦌ :=
  ⟨f.app _ s.1, by
    refine ⟨?_, ?_⟩
    · rw [← NatTrans.naturality_apply]
      exact congrArg (f.app _) s.2.1
    · rw [← NatTrans.naturality_apply, s.2.2, NatTrans.naturality_apply]⟩

@[simp] lemma pushLoop_val (s : (Core.LMap x x) _⦋0⦌) : (pushLoop f x s).1 = f.app _ s.1 := rfl

lemma vertex_app : (SSet.toTop.map f).hom (vertex x) = vertex (f.app _ x) :=
  (vertex_naturality f x).symm

/-- **Positive edge loops are natural.** -/
theorem edgeLoop_natural (s : (Core.LMap x x) _⦋0⦌) :
    FundamentalGroup.mapOfEq (SSet.toTop.map f).hom (vertex_app f x) (edgeLoop x s) =
      edgeLoop (f.app _ x) (pushLoop f x s) := by
  rw [FundamentalGroup.mapOfEq_apply]
  unfold edgeLoop
  refine congrArg End.of ?_
  change Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.mk _) _ _ =
    Path.Homotopic.Quotient.mk _
  rw [← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  change (SSet.toTop.map f).hom (simplex s.1 (segP 0 1 t)) = simplex (f.app _ s.1) (segP 0 1 t)
  rw [EdgePathPresentation.EdgePres.simplex_naturality]
  rfl

/-! ### The π₁ isomorphism induced by a weak equivalence -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma fundamentalGroup_map_bijective {g : C(X, Y)} (hg : IsWeakHomotopyEquivalence g) (a : X) :
    Function.Bijective (FundamentalGroup.map g a) := by
  let e₁ := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := a)
  let e₂ := HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := g a)
  have he : e₂ ∘ homotopyGroupMap (Fin 1) g a = FundamentalGroup.map g a ∘ e₁ := by
    funext z
    induction z using Quotient.inductionOn
    rfl
  have h := e₂.bijective.comp (hg.2 0 a)
  rw [he] at h
  exact (Function.Bijective.of_comp_iff _ e₁.bijective).1 h

lemma fundamentalGroup_mapOfEq_bijective {g : C(X, Y)} (hg : IsWeakHomotopyEquivalence g)
    {a : X} {b : Y} (h : g a = b) : Function.Bijective (FundamentalGroup.mapOfEq g h) := by
  unfold FundamentalGroup.mapOfEq
  rw [MonoidHom.coe_comp]
  exact (MulEquiv.bijective _).comp (fundamentalGroup_map_bijective hg a)

/-- **The π₁ isomorphism of a weak equivalence**, at the literal realized vertex; its underlying
function is `FundamentalGroup.mapOfEq |f| (vertex_app f x)`. -/
def piOneMulEquivOfWeak (hf : SSetW.IsWeakEquivalence f) :
    FundamentalGroup |K| (vertex x) ≃* FundamentalGroup |L| (vertex (f.app _ x)) :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq (SSet.toTop.map f).hom (vertex_app f x))
    (fundamentalGroup_mapOfEq_bijective hf (vertex_app f x))

@[simp] lemma piOneMulEquivOfWeak_apply (hf : SSetW.IsWeakEquivalence f)
    (γ : FundamentalGroup |K| (vertex x)) :
    piOneMulEquivOfWeak f x hf γ =
      FundamentalGroup.mapOfEq (SSet.toTop.map f).hom (vertex_app f x) γ := rfl

end StableAdams.PicardFundamentalGroup
