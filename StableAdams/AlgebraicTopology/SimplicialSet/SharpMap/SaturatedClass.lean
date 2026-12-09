module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.OverPullbackPreservesColimits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change along a map and saturated classes of maps over the base

For `p : X ⟶ B` in `SSet`, write `PB p : Over B ⥤ SSet` for base change along `p`
(`Over.pullback p ⋙ Over.forget X`, preserving all colimits by `ProperModelDerivedPullback.preservesColimits_overPullback`).
`Qf p` is the class of maps `i : K ⟶ L` such that for every structure `L → B` (and the induced one
on `K`) the base-changed map `K ×_B X ⟶ L ×_B X` is weak. `Qm p := Qf p ⊓ monomorphisms`.

* `pb_colim_conj`: the base change of a map induced between colimits is conjugate to the `colimMap`
  of the base-changed diagrams (colimits are universal);
* `Qm` is stable under coproducts, cobase change, transfinite compositions of shape `ℕ`, retracts
  (`Qm_coproducts`, `Qm_cobaseChange`, `Qm_transfinite`, `Qm_retracts`), using the mono-gluing
  theorems of `SimplicialModelFunctionComplex`;
* `Qf_of_rlp_I`: trivial fibrations lie in `Qf` (base change preserves them).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore

variable {X B : SSet.{u}} (p : X ⟶ B)

/-- Base change along `p`. -/
noncomputable abbrev PB : Over B ⥤ SSet.{u} := Over.pullback p ⋙ Over.forget X

instance : PreservesColimitsOfSize.{u, u} (PB p) := by
  dsimp [PB]; infer_instance

instance : PreservesColimitsOfSize.{0, 0} (PB p) := preservesColimitsOfSize_shrink.{0, u, 0, u} _

/-- The class of maps whose base changes along `p` (for all structure maps) are weak. -/
def Qf : MorphismProperty SSet.{u} := fun K L i =>
  ∀ (a : K ⟶ B) (a' : L ⟶ B) (w : i ≫ a' = a),
    SSetW.IsWeakEquivalence ((PB p).map (Over.homMk i w : Over.mk a ⟶ Over.mk a'))

/-- `Qf` together with monomorphy. -/
def Qm : MorphismProperty SSet.{u} := Qf p ⊓ monomorphisms SSet.{u}

lemma PB_map_mono' {Y Z : Over B} (f : Y ⟶ Z) (h : Mono f.left) : Mono ((PB p).map f) :=
  ProperModelDerivedPullback.mono_overPullback_map_left p f

lemma Qf_of_isIso {K L : SSet.{u}} (i : K ⟶ L) [IsIso i] : Qf p i := by
  intro a a' w
  have : IsIso (Over.homMk i w : Over.mk a ⟶ Over.mk a') := by
    have : IsIso ((Over.forget B).map (Over.homMk i w : Over.mk a ⟶ Over.mk a')) :=
      inferInstanceAs (IsIso i)
    exact isIso_of_reflects_iso _ (Over.forget B)
  exact SSetW.isWeakEquivalence_of_isIso _

lemma Qf_comp {K L M : SSet.{u}} {i : K ⟶ L} {j : L ⟶ M} (hi : Qf p i) (hj : Qf p j) :
    Qf p (i ≫ j) := by
  intro a a'' w
  have e : (Over.homMk (i ≫ j) w : Over.mk a ⟶ Over.mk a'') =
      (Over.homMk i (by rw [← w, Category.assoc]; rfl) : Over.mk a ⟶ Over.mk (j ≫ a'')) ≫
        (Over.homMk j : Over.mk (j ≫ a'') ⟶ Over.mk a'') := by
    ext; rfl
  rw [e, Functor.map_comp]
  exact (hi _ _ _).comp (hj _ _ _)

/-! ### Base change of maps between colimits -/

section Colim

variable {J : Type*} [Category J] [HasColimitsOfShape J SSet.{u}]
  [PreservesColimitsOfShape J (PB p)] {F₁ F₂ : J ⥤ SSet.{u}} {c₁ : Cocone F₁} {c₂ : Cocone F₂}
  (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) (f : F₁ ⟶ F₂) (a : c₂.pt ⟶ B)

/-- The induced map between colimit points. -/
noncomputable abbrev descMap : c₁.pt ⟶ c₂.pt := h₁.desc (Cocone.mk _ (f ≫ c₂.ι))

lemma overNat_w (j : J) : f.app j ≫ (c₂.ι ≫ (Functor.const J).map a).app j =
    (c₁.ι ≫ (Functor.const J).map (descMap h₁ f ≫ a)).app j := by
  change f.app j ≫ c₂.ι.app j ≫ a = c₁.ι.app j ≫ descMap h₁ f ≫ a
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact (h₁.fac (Cocone.mk _ (f ≫ c₂.ι)) j).symm

/-- The lifted natural transformation in `Over B`. -/
noncomputable def overNat :
    Over.lift F₁ (c₁.ι ≫ (Functor.const J).map (descMap h₁ f ≫ a)) ⟶
      Over.lift F₂ (c₂.ι ≫ (Functor.const J).map a) where
  app j := Over.homMk (f.app j) (overNat_w h₁ f a j)
  naturality j j' g := Over.OverMorphism.ext (f.naturality g)

include h₂ in
/-- **Universality**: the base change of the induced map is conjugate to the `colimMap` of the
base-changed diagrams. -/
theorem pb_colim_conj
    (hw : SSetW.IsWeakEquivalence (colimMap (Functor.whiskerRight (overNat h₁ f a) (PB p)))) :
    SSetW.IsWeakEquivalence ((PB p).map (Over.homMk (descMap h₁ f) rfl :
      Over.mk (descMap h₁ f ≫ a) ⟶ Over.mk a)) := by
  let d₁ := (PB p).mapCocone (Over.liftCocone c₁ (descMap h₁ f ≫ a))
  let d₂ := (PB p).mapCocone (Over.liftCocone c₂ a)
  have hd₁ : IsColimit d₁ := isColimitOfPreserves (PB p) (Over.isColimitLiftCocone _ _ h₁)
  have hd₂ : IsColimit d₂ := isColimitOfPreserves (PB p) (Over.isColimitLiftCocone _ _ h₂)
  let e₁ := colimit.isoColimitCocone ⟨d₁, hd₁⟩
  let e₂ := colimit.isoColimitCocone ⟨d₂, hd₂⟩
  refine TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj e₁.symm e₂.symm ?_ hw
  refine hd₁.hom_ext fun j => ?_
  have h1 : d₁.ι.app j ≫ e₁.inv = colimit.ι _ j :=
    colimit.isoColimitCocone_ι_inv ⟨d₁, hd₁⟩ j
  have h2 : d₂.ι.app j ≫ e₂.inv = colimit.ι _ j :=
    colimit.isoColimitCocone_ι_inv ⟨d₂, hd₂⟩ j
  change d₁.ι.app j ≫ _ ≫ e₂.inv = d₁.ι.app j ≫ e₁.inv ≫ _
  rw [reassoc_of% h1, ι_colimMap, ← h2]
  have key : (Over.liftCocone c₁ (descMap h₁ f ≫ a)).ι.app j ≫
      (Over.homMk (descMap h₁ f) rfl : Over.mk (descMap h₁ f ≫ a) ⟶ Over.mk a) =
      (overNat h₁ f a).app j ≫ (Over.liftCocone c₂ a).ι.app j :=
    Over.OverMorphism.ext (h₁.fac (Cocone.mk _ (f ≫ c₂.ι)) j)
  change (PB p).map _ ≫ (PB p).map _ ≫ e₂.inv = (PB p).map _ ≫ (PB p).map _ ≫ e₂.inv
  erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, key]

end Colim

/-- `Qf` for a map induced between colimits, given weakness of the base-changed `colimMap`s. -/
lemma Qf_colim {J : Type*} [Category J] [HasColimitsOfShape J SSet.{u}]
    [PreservesColimitsOfShape J (PB p)] {F₁ F₂ : J ⥤ SSet.{u}} {c₁ : Cocone F₁} {c₂ : Cocone F₂}
    (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) (f : F₁ ⟶ F₂) (φ : c₁.pt ⟶ c₂.pt)
    (hφ : ∀ j, c₁.ι.app j ≫ φ = f.app j ≫ c₂.ι.app j)
    (H : ∀ a : c₂.pt ⟶ B,
      SSetW.IsWeakEquivalence (colimMap (Functor.whiskerRight (overNat h₁ f a) (PB p)))) :
    Qf p φ := by
  obtain rfl : φ = descMap h₁ f := h₁.hom_ext fun j => by rw [hφ, h₁.fac]; rfl
  intro a₀ a w
  subst w
  exact pb_colim_conj p h₁ h₂ f a (H a)

/-! ### Closure properties -/

instance Qm_coproducts (ι : Type u) : (Qm p).IsStableUnderCoproductsOfShape ι where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    refine ⟨Qf_colim p h₁ h₂ f φ hφ fun a => ?_, ?_⟩
    · refine SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_of_direct.{u, u} (fun _ => 0)
        (fun _ _ g hg => SimplicialModelFunctionComplex.discrete_deg.{u} g hg) _ (fun j => ?_)
        (SimplicialModelFunctionComplex.mono_latchMap_discrete.{u, u} _) (SimplicialModelFunctionComplex.mono_latchMap_discrete.{u, u} _)
      exact (hf j).1 _ _ (overNat_w h₁ f a j)
    · exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := monomorphisms SSet.{u})
        (J := Discrete ι) X₁ X₂ c₁ c₂ h₁ h₂ f (fun j => (hf j).2) φ hφ

instance : IsStableUnderCoproducts.{u} (Qm p) where

instance Qm_cobaseChange : (Qm p).IsStableUnderCobaseChange where
  of_isPushout {A A' B₀ B'} {f g f' g'} sq hf := by
    refine ⟨?_, (monomorphisms SSet.{u}).of_isPushout sq hf.2⟩
    have : Mono f := hf.2
    have sq₁ : IsPushout (𝟙 A) g g (𝟙 B₀) := IsPushout.of_horiz_isIso ⟨by simp⟩
    let α : span (𝟙 A) g ⟶ span f g := spanHomMk (𝟙 A) f (𝟙 B₀)
    refine Qf_colim p sq₁.isColimit sq.flip.isColimit α f' ?_ fun a => ?_
    · rintro (_ | _ | _)
      · simp [α]; exact sq.w
      · simp [α]; exact sq.w
      · rfl
    · refine @SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_span _ _
        (PB_map_mono' p _ (show Mono (𝟙 A) by infer_instance))
        (PB_map_mono' p _ (show Mono f by infer_instance)) _ ?_
      rintro (_ | _ | _)
      · exact Qf_of_isIso p (𝟙 A) _ _ (overNat_w sq₁.isColimit α a _)
      · exact hf.1 _ _ (overNat_w sq₁.isColimit α a _)
      · exact Qf_of_isIso p (𝟙 B₀) _ _ (overNat_w sq₁.isColimit α a _)

instance Qm_transfinite : (Qm p).IsStableUnderTransfiniteCompositionOfShape ℕ where
  le := by
    rintro X₀ Y f ⟨h⟩
    refine ⟨?_, (monomorphisms SSet.{u}).transfiniteCompositionsOfShape_le ℕ _
      ⟨h.ofLE inf_le_right⟩⟩
    rw [← h.fac]
    refine Qf_comp p (Qf_of_isIso p _) ?_
    have hmono : ∀ n, Mono (h.F.map (homOfLE (Nat.le_succ n))) := fun n =>
      (h.map_mem n (not_isMax n)).2
    have hq : ∀ n, Qf p (h.F.map (homOfLE (Nat.zero_le n))) := by
      intro n
      induction n with
      | zero =>
        have : homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) := Subsingleton.elim _ _
        rw [this, CategoryTheory.Functor.map_id]
        exact Qf_of_isIso p _
      | succ n ih =>
        have : homOfLE (Nat.zero_le (n + 1)) =
            homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
        rw [this, CategoryTheory.Functor.map_comp]
        exact Qf_comp p ih (h.map_mem n (not_isMax n)).1
    let f₀ : (Functor.const ℕ).obj (h.F.obj ⊥) ⟶ h.F :=
      { app := fun n => h.F.map (homOfLE bot_le)
        naturality := fun n m g => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
            ← Functor.map_comp]
          rfl }
    refine Qf_colim p (isColimitConstCocone ℕ (h.F.obj ⊥)) h.isColimit f₀ (h.incl.app ⊥)
      (fun n => ?_) fun a => ?_
    · have := h.incl.naturality (homOfLE (bot_le : ⊥ ≤ n))
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
      simp only [constCocone, Functor.const_obj_obj, Category.id_comp]
      exact this.symm
    · refine SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat (fun n => ?_) (fun n => ?_) _ (fun n => ?_)
      · exact PB_map_mono' p _ (show Mono (𝟙 (h.F.obj ⊥)) by infer_instance)
      · exact PB_map_mono' p _ (hmono n)
      · exact hq n _ _ (overNat_w (isColimitConstCocone ℕ (h.F.obj ⊥)) f₀ a n)

attribute [local instance] KanQuillen.modelCategory in
instance Qm_retracts : (Qm p).IsStableUnderRetracts where
  of_retract {X₁ Y₁ X₂ Y₂ f g} h hg := by
    refine ⟨fun a₀ a w => ?_, (monomorphisms SSet.{u}).of_retract h hg.2⟩
    have hil : h.i.left ≫ g = f ≫ h.i.right := h.i.w
    have hrl : h.r.left ≫ f = g ≫ h.r.right := h.r.w
    have hir : h.i.right ≫ h.r.right = 𝟙 _ := Arrow.hom.congr_right h.retract
    have hil' : h.i.left ≫ h.r.left = 𝟙 _ := Arrow.hom.congr_left h.retract
    let F₁ : Over.mk a₀ ⟶ Over.mk a := Over.homMk f w
    let F₂ : Over.mk (g ≫ h.r.right ≫ a) ⟶ Over.mk (h.r.right ≫ a) := Over.homMk g rfl
    let iL : Over.mk a₀ ⟶ Over.mk (g ≫ h.r.right ≫ a) := Over.homMk h.i.left (by
      change h.i.left ≫ g ≫ h.r.right ≫ a = a₀
      rw [← Category.assoc, hil, Category.assoc, ← Category.assoc h.i.right, hir,
        Category.id_comp, w])
    let iR : Over.mk a ⟶ Over.mk (h.r.right ≫ a) := Over.homMk h.i.right (by
      change h.i.right ≫ h.r.right ≫ a = a
      rw [← Category.assoc, hir, Category.id_comp])
    let rL : Over.mk (g ≫ h.r.right ≫ a) ⟶ Over.mk a₀ := Over.homMk h.r.left (by
      change h.r.left ≫ a₀ = g ≫ h.r.right ≫ a
      rw [← w, ← Category.assoc, hrl, Category.assoc])
    let rR : Over.mk (h.r.right ≫ a) ⟶ Over.mk a := Over.homMk h.r.right rfl
    let R : RetractArrow F₁ F₂ :=
      { i := Arrow.homMk iL iR (Over.OverMorphism.ext hil)
        r := Arrow.homMk rL rR (Over.OverMorphism.ext hrl)
        retract := Arrow.hom_ext _ _ (Over.OverMorphism.ext hil') (Over.OverMorphism.ext hir) }
    exact (weakEquivalences SSet.{u}).of_retract (R.map (PB p)) (hg.1 _ _ _)

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore
