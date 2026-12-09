module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrewise weak equivalences of trivial bundles

Generic simplicial lemmas, in the convention `ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact`:

* `weak_of_hc_id`: a strict square whose bottom map is an identity and which is homotopy
  cartesian has a weak top map;
* `derivedFibre_cancel`: right cancellation at one vertex: in a ladder whose left square and outer
  rectangle are homotopy cartesian, the derived-fibre map of the right square is weak over every
  vertex in the image of the left base (the vertexwise form of
  `SegalSpectrification.isHomotopyCartesian_paste_right`);
* **`weak_of_fibrewise`**: a map `Ψ : U × K → U × K` over `K` (the second projection) is a weak
  equivalence as soon as each of its restrictions `x ↦ pr₁ Ψ(x, k)` to the fibre over a vertex
  `k` is a weak equivalence. No Kan hypothesis is made on `U` or `K`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

attribute [local instance] KanQuillen.modelCategory

/-- **A homotopy cartesian square over an identity has a weak top map.** -/
theorem weak_of_hc_id {X Y K : SSet.{u}} (p : X ⟶ K) (q : Y ⟶ K) (Φ : X ⟶ Y)
    (w : p ≫ 𝟙 K = Φ ≫ q) (h : IsHomotopyCartesian sSetFact (𝟙 K) q p Φ w) :
    SSetW.IsWeakEquivalence Φ := by
  have hc : SSetW.IsWeakEquivalence (comparison sSetFact (𝟙 K) q p Φ w) :=
    (weakEquivalences_iff_sSetW _).1 h
  have hs : IsIso (pullback.snd (𝟙 K) (fibRepP sSetFact q)) := inferInstance
  have hcs : SSetW.IsWeakEquivalence (Φ ≫ fibRepI sSetFact q) := by
    rw [← comparison_snd sSetFact (𝟙 K) q p Φ w]
    exact hc.comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_left (PuncturedCellRetraction.isWeakEquivalence_fibRepI q) hcs

/-- **Right cancellation at one vertex.** -/
theorem derivedFibre_cancel {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hl : IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl)
    (ho : IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
      (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]))
    (b₀ : Y₀ _⦋0⦌) :
    SSetW.IsWeakEquivalence (PuncturedCellRetraction.derivedFibreMap v₁ v₂ f₁ g₁ wr (g₀.app _ b₀)) := by
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_fibres] at hl ho
  have hcomp : PuncturedCellRetraction.derivedFibreMap v₀ v₁ f₀ g₀ wl b₀ ≫
      PuncturedCellRetraction.derivedFibreMap v₁ v₂ f₁ g₁ wr (g₀.app _ b₀) =
      PuncturedCellRetraction.derivedFibreMap v₀ v₂ (f₀ ≫ f₁) (g₀ ≫ g₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) b₀ := by
    unfold PuncturedCellRetraction.derivedFibreMap
    rw [hPullbackMap_comp]
    exact PuncturedCellRetraction.hPullbackMap_congr _ _ _ _ _ _ _ (Category.comp_id _) rfl rfl
  exact SSetW.IsWeakEquivalence.of_comp_right (hl b₀) (hcomp ▸ ho b₀)

/-- The vertex of `Δ[0]`. -/
abbrev pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

lemma const_app_zero {K : SSet.{u}} (k : K _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K).app _ x = k := by
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id_apply]

/-- The fibre inclusion `x ↦ (x, k)`. -/
abbrev fibIncl (U : SSet.{u}) {K : SSet.{u}} (k : K _⦋0⦌) : U ⟶ U ⊗ K :=
  lift (𝟙 U) (SSet.stdSimplex.isTerminalObj₀.from U ≫ SSet.const k)

/-- **Fibrewise criterion for trivial bundles.** A map `Ψ : U × K → U × K` over `K` whose
restriction to the fibre over every vertex `k` is a weak equivalence is a weak equivalence. -/
theorem weak_of_fibrewise {U K : SSet.{u}} (Ψ : U ⊗ K ⟶ U ⊗ K) (hΨ : Ψ ≫ snd U K = snd U K)
    (h : ∀ k : K _⦋0⦌, SSetW.IsWeakEquivalence (fibIncl U k ≫ Ψ ≫ fst U K)) :
    SSetW.IsWeakEquivalence Ψ := by
  have hZ : ∀ L, Subsingleton ((Δ[0] : SSet.{u}).obj L) := fun _ =>
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective (by
      rw [SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv a),
        SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv b)])⟩
  have w : snd U K ≫ 𝟙 K = Ψ ≫ snd U K := by rw [Category.comp_id, hΨ]
  refine weak_of_hc_id (snd U K) (snd U K) Ψ w ?_
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_fibres]
  intro k
  set t := SSet.stdSimplex.isTerminalObj₀.from U
  set ψ := fibIncl U k ≫ Ψ ≫ fst U K
  have hL := isHomotopyCartesian_prod hZ t (SSet.const k)
  have wl : t ≫ SSet.const k = fibIncl U k ≫ snd U K := by simp
  have hψ : (fibIncl U k ≫ Ψ) ≫ 𝟙 _ = ψ ≫ fibIncl U k := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [ψ]
    · simp only [Category.comp_id, Category.assoc, hΨ, lift_snd]
      rw [← Category.assoc ψ]
      congr 1
  have hO : IsHomotopyCartesian sSetFact (SSet.const k ≫ 𝟙 K) (snd U K) t
      (fibIncl U k ≫ Ψ)
      (by rw [← Category.assoc, wl, Category.assoc, w, Category.assoc]) := by
    refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
      (𝟙 _) (𝟙 _) (𝟙 _) ψ (by simp) (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hψ (SSetW.isWeakEquivalence_id _)
      (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _) (h k)).2 hL
  have key := derivedFibre_cancel (fibIncl U k) Ψ (SSet.const k) (𝟙 K) t (snd U K) (snd U K)
    wl w hL hO pt0
  rw [const_app_zero] at key
  exact key

/-- The square `U × K → U × K'` (`U ◁ f`) over `f` with the projections is a pullback. -/
lemma isPullback_whiskerLeft_snd (U : SSet.{u}) {K K' : SSet.{u}} (f : K ⟶ K') :
    IsPullback (U ◁ f) (snd U K) (snd U K') f := by
  refine PointedSimplicialSetModel.isPullback_of_app (by simp) fun n => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun φ => NatTrans.app φ n) (by simp : U ◁ f ≫ snd U K' = snd U K ≫ f)
  · intro x₁ x₂ ⟨h₁, h₂⟩
    change (x₁.1, f.app n x₁.2) = (x₂.1, f.app n x₂.2) at h₁
    exact Prod.ext (Prod.mk.inj h₁).1 h₂
  · rintro ⟨x, y⟩ c e
    refine ⟨(x, c), ?_, rfl⟩
    change (x, f.app n c) = (x, y)
    rw [show y = f.app n c from e]

/-- **Homotopy cartesian squares of trivial bundles from fibrewise weak equivalences.** For
`f : K → K'` and `Φ : U × K → U × K'` over `f`, if every fibre map `x ↦ pr₁ Φ(x, k)` (at a
vertex `k`) is a weak equivalence, the square `Φ` over `f` (vertical maps the projections) is
homotopy cartesian. -/
theorem hc_of_fibrewise {U K K' : SSet.{u}} (f : K ⟶ K') (Φ : U ⊗ K ⟶ U ⊗ K')
    (hΦ : snd U K ≫ f = Φ ≫ snd U K')
    (h : ∀ k : K _⦋0⦌, SSetW.IsWeakEquivalence (fibIncl U k ≫ Φ ≫ fst U K')) :
    IsHomotopyCartesian sSetFact f (snd U K') (snd U K) Φ hΦ := by
  let Ψ : U ⊗ K ⟶ U ⊗ K := lift (Φ ≫ fst U K') (snd U K)
  have hΨs : Ψ ≫ snd U K = snd U K := lift_snd _ _
  have hΨ : SSetW.IsWeakEquivalence Ψ := weak_of_fibrewise Ψ hΨs fun k => by
    have : Ψ ≫ fst U K = Φ ≫ fst U K' := lift_fst _ _
    rw [this]
    exact h k
  have h0 : IsHomotopyCartesian sSetFact (𝟙 K) (snd U K) (snd U K) (𝟙 _) (by simp) :=
    SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp (IsPullback.of_horiz_isIso ⟨by simp⟩)
      (isSharp_snd U K)
  have w1 : snd U K ≫ 𝟙 K = Ψ ≫ snd U K := by rw [Category.comp_id, hΨs]
  have h1 : IsHomotopyCartesian sSetFact (𝟙 K) (snd U K) (snd U K) Ψ w1 :=
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
      (𝟙 _) Ψ (𝟙 _) (𝟙 _) (by simp) (by rw [Category.comp_id, hΨs]) (by simp) (by simp)
      (SSetW.isWeakEquivalence_id _) hΨ (SSetW.isWeakEquivalence_id _)
      (SSetW.isWeakEquivalence_id _)).1 h0
  have w2 : snd U K ≫ f = (U ◁ f) ≫ snd U K' := by simp
  have h2 : IsHomotopyCartesian sSetFact f (snd U K') (snd U K) (U ◁ f) w2 :=
    SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_whiskerLeft_snd U f)
      (isSharp_snd U K')
  have hp := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste Ψ (U ◁ f) (𝟙 K) f (snd U K) (snd U K)
    (snd U K') w1 w2 h1 h2
  have hb : Ψ ≫ (U ◁ f) = Φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [Ψ]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, hΨs, hΦ]
  exact (isHomotopyCartesian_congr _ (Category.id_comp f) hb).1 hp

end StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence
