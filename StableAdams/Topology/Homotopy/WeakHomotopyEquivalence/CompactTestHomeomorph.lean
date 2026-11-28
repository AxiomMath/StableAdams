module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-!
# Compact-test homeomorphisms are weak homotopy equivalences

A continuous bijection `f : A → B` whose inverse is continuous along every compact Hausdorff
test map into `B` (e.g. the comparison of a space with a kification, or the realization–product
comparison) is a weak homotopy equivalence: paths, cubes and their homotopies are maps from compact
Hausdorff spaces, so they lift uniquely through `f`.
-/

open scoped Topology.Homotopy unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- A compact-test homeomorphism: a continuous bijection whose inverse is continuous along all
compact Hausdorff test maps. -/
structure IsCTHomeo (f : A → B) : Prop where
  continuous : Continuous f
  bijective : Function.Bijective f
  test : ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (h : T → B),
    Continuous h → Continuous (Function.surjInv bijective.2 ∘ h)

namespace IsCTHomeo

variable {f : A → B} (hf : IsCTHomeo f)
include hf

/-- The inverse, as a function. -/
noncomputable def inv : B → A := Function.surjInv hf.bijective.2

lemma apply_inv (b : B) : f (hf.inv b) = b := Function.surjInv_eq hf.bijective.2 b

lemma inv_apply (a : A) : hf.inv (f a) = a := hf.bijective.1 (hf.apply_inv (f a))

/-- Tests in universe `0` (cubes, intervals) via `ULift`. -/
lemma test₀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (h : T → B)
    (hh : Continuous h) : Continuous (hf.inv ∘ h) := by
  have := hf.test (ULift.{u} T) (h ∘ ULift.down) (hh.comp continuous_uliftDown)
  exact this.comp continuous_uliftUp

/-- Compact-test homeomorphisms are weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence : IsWeakHomotopyEquivalence ⟨f, hf.continuous⟩ := by
  refine ⟨⟨fun a a' haa' => ?_, fun b => ?_⟩, fun n x => ⟨fun a a' haa' => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction a' with | mk a' => ?_
    simp only [zerothMap_mk] at haa'
    obtain ⟨γ⟩ := Quotient.exact haa'
    refine ZerothHomotopy.sound ⟨⟨hf.inv ∘ γ, hf.test₀ _ _ γ.continuous⟩, ?_, ?_⟩
    · simp [hf.inv_apply]
    · simp [hf.inv_apply]
  · induction b with | mk b => ?_
    exact ⟨.mk (hf.inv b), by simp [hf.apply_inv]⟩
  · induction a using Quotient.inductionOn with | h p => ?_
    induction a' using Quotient.inductionOn with | h p' => ?_
    apply Quotient.sound
    obtain ⟨H⟩ : ContinuousMap.HomotopicRel (genLoopMap ⟨f, hf.continuous⟩ x p).1
        (genLoopMap ⟨f, hf.continuous⟩ x p').1 (Cube.boundary (Fin (n + 1))) :=
      Quotient.exact haa'
    refine ⟨{ toFun := hf.inv ∘ H, continuous_toFun := hf.test₀ _ _ H.continuous
              map_zero_left := fun y => ?_, map_one_left := fun y => ?_,
              prop' := fun t y hy => ?_ }⟩
    · simp only [Function.comp_apply, H.apply_zero]
      exact hf.inv_apply _
    · simp only [Function.comp_apply, H.apply_one]
      exact hf.inv_apply _
    · change hf.inv (H (t, y)) = p y
      rw [H.eq_fst t hy]
      exact hf.inv_apply _
  · induction b using Quotient.inductionOn with | h p => ?_
    have hp : ∀ y ∈ Cube.boundary (Fin (n + 1)),
        (⟨hf.inv ∘ p.1, hf.test₀ _ _ p.1.continuous⟩ : C(Fin (n + 1) → I, A)) y = x := by
      intro y hy
      change hf.inv (p.1 y) = x
      rw [p.2 y hy]
      exact hf.inv_apply x
    refine ⟨Quotient.mk _ ⟨_, hp⟩, ?_⟩
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    ext y
    exact hf.apply_inv _

omit hf in
/-- Homeomorphisms are compact-test homeomorphisms. -/
lemma _root_.Homeomorph.isCTHomeo (e : A ≃ₜ B) : IsCTHomeo e := by
  refine ⟨e.continuous, e.bijective, fun T _ _ _ h hh => ?_⟩
  have : Function.surjInv e.bijective.2 = e.symm := by
    funext b
    apply e.injective
    exact (Function.surjInv_eq e.bijective.2 b).trans (e.apply_symm_apply b).symm
  rw [this]
  exact e.symm.continuous.comp hh

omit hf in
lemma comp {g : B → C} {f : A → B} (hg : IsCTHomeo g) (hf : IsCTHomeo f) :
    IsCTHomeo (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.bijective.comp hf.bijective,
    fun T _ _ _ h hh => ?_⟩
  have e : Function.surjInv (hg.bijective.comp hf.bijective).2 = hf.inv ∘ hg.inv := by
    funext c
    apply (hg.bijective.comp hf.bijective).1
    refine (Function.surjInv_eq (hg.bijective.comp hf.bijective).2 c).trans ?_
    simp [hf.apply_inv, hg.apply_inv]
  rw [e]
  have h1 := hg.test T h hh
  exact hf.test T _ h1

omit hf in
lemma prodMap {A' B' : Type u} [TopologicalSpace A'] [TopologicalSpace B'] {f : A → B}
    {f' : A' → B'} (hf : IsCTHomeo f) (hf' : IsCTHomeo f') : IsCTHomeo (Prod.map f f') := by
  refine ⟨hf.continuous.prodMap hf'.continuous, hf.bijective.prodMap hf'.bijective,
    fun T _ _ _ h hh => ?_⟩
  have e : Function.surjInv (hf.bijective.prodMap hf'.bijective).2 = Prod.map hf.inv hf'.inv := by
    funext c
    apply (hf.bijective.prodMap hf'.bijective).1
    refine (Function.surjInv_eq (hf.bijective.prodMap hf'.bijective).2 c).trans ?_
    exact Prod.ext (hf.apply_inv c.1).symm (hf'.apply_inv c.2).symm
  rw [e]
  exact (hf.test T _ (continuous_fst.comp hh)).prodMk (hf'.test T _ (continuous_snd.comp hh))

end IsCTHomeo

end StableAdams.GammaSpaceHomotopyTheory
