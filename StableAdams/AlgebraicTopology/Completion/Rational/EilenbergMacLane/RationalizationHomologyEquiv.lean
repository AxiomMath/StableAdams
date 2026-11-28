module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpaceTruncation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.HomotopyGroup
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spaces `K(A, n)` and `|K(ℚ ⊗ A, n)|` (`n ≥ 2`)

For an abelian group `A` and `n = m + 2`:

* `kaPt A m`: the topological model `HigherEM.KA A m` of `K(A, n)` as a pointed space; it is
  simply connected;
* `emZ A m`: the realization `|K(ℚ ⊗ A, n)|` of `KV (ratTensor A) n`, with base point `emZ₀ A m`;
  it is path connected and simply connected;
* `bijective_pow_of_addEquiv`: for `e : Additive G ≃+ W`, if `w ↦ s • w` is bijective on `W` then
  `g ↦ g ^ s` is bijective on `G`.
-/

open CategoryTheory Simplicial
open scoped Topology.Homotopy Topology TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SimplicialModel

/-! ### Small lemmas -/

lemma bijective_of_subsingleton {α β : Type*} [Subsingleton α] [Subsingleton β] [Nonempty α]
    (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

instance {N X : Type*} [TopologicalSpace X] (x : X) : Nonempty (HomotopyGroup N X x) :=
  ⟨⟦GenLoop.const⟧⟩

lemma bijective_map_of_eq {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} (g : C(X, Y)) (hg : g x = y) (h : Function.Bijective (HomotopyGroup.map (N := N) g hg)) :
    Function.Bijective (HomotopyGroup.map (N := N) g (rfl : g x = g x)) := by
  subst hg
  exact h

/-- Transport of `s`-th power bijectivity along `Additive G ≃+ W`. -/
lemma bijective_pow_of_addEquiv {G W : Type*} [Group G] [AddCommGroup W] (e : Additive G ≃+ W)
    (s : ℤ) (h : Function.Bijective fun w : W => s • w) :
    Function.Bijective fun g : G => g ^ s := by
  have hfun : (fun g : G => g ^ s) =
      Additive.toMul ∘ e.symm ∘ (fun w : W => s • w) ∘ e ∘ Additive.ofMul := by
    funext g
    simp [map_zsmul]
  rw [hfun]
  exact Additive.toMul.bijective.comp (e.symm.bijective.comp (h.comp
    (e.bijective.comp Additive.ofMul.bijective)))

/-! ### The spaces -/

section Main

variable (A : ModuleCat.{u} ℤ) (m : ℕ)

/-- The topological `K(A, m + 2)` as a pointed space. -/
abbrev kaPt : PtSp.{u} := { carrier := HigherEM.KA A m, base := HigherEM.kPt A m }

instance : SimplyConnectedSpace (kaPt A m).carrier := by
  have := HigherEM.pathConnectedSpace_KA A m
  exact SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun q =>
    HigherEM.subsingleton_homotopyGroup_KA A m q (by omega)

/-- The target `|K(ℚ ⊗ A, m + 2)|` and its base point. -/
abbrev emZ : TopCat.{u} := SSet.toTop.obj (KV (ratTensor A) (m + 2))

abbrev emZ₀ : emZ A m := realPt _ (zeroV (emModule (ratTensor A) (m + 2)))

instance : PathConnectedSpace (emZ A m) :=
  pathConnectedSpace_realization_em (ratTensor A) (m + 2) (by omega)

instance : SimplyConnectedSpace (emZ A m) :=
  SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun z =>
    PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (emZ₀ A m) z) 1
      (subsingleton_homotopyGroup_realization_em (ratTensor A) (by omega) _ (by omega))

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness
