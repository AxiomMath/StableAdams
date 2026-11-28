module

public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.TensorHomAdjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses

@[expose] public section

/-!
# Weighting by cosimplicial objects as a parametrized adjunction

`(F, K) ↦ F ⊗ K` and `(F, T) ↦ H(F, T)` form an adjunction with a parameter, so the Leibniz
(relative) weighted map of `τ : F → G` and `i : K → L` lifts against `p` exactly when `i` lifts
against the relative restriction map of `τ` and `p`.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Frame

universe v u

open SSet

variable {M : Type u} [Category.{v} M] [HasColimitsOfSize.{0, v} M]

/-- **`τ ⊗ K : F ⊗ K → G ⊗ K`.** -/
noncomputable def tensorNat {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) : tensorFunctor F ⟶ tensorFunctor G where
  app K := colimMap (Functor.whiskerLeft (simpπ K) τ)
  naturality K L f := colimit.hom_ext fun e => by
    erw [ι_tensorFunctor_map_assoc, ι_colimMap, ι_colimMap_assoc, ι_tensorFunctor_map]
    rfl

lemma ι_tensorNat_app {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) (K : SSet.{v}) (e : Simp K) :
    colimit.ι (simpπ K ⋙ F) e ≫ (tensorNat τ).app K = τ.app _ ≫ colimit.ι (simpπ K ⋙ G) e :=
  ι_colimMap _ _

/-- **The weighting bifunctor** `(F, K) ↦ F ⊗ K`. -/
noncomputable abbrev tensorBif : (SimplexCategory ⥤ M) ⥤ SSet.{v} ⥤ M where
  obj F := tensorFunctor F
  map τ := tensorNat τ
  map_id F := by
    ext K : 2
    refine colimit.hom_ext fun e => (ι_tensorNat_app _ _ _).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp τ σ := by
    ext K : 2
    refine colimit.hom_ext fun e => (ι_tensorNat_app _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (ι_tensorNat_app τ K e)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (ι_tensorNat_app σ K e)).symm
    exact (Category.assoc _ _ _)

/-- **`H(τ, T) : H(G, T) → H(F, T)`**, precomposition with `τ`. -/
def homNat {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) : homFunctor G ⟶ homFunctor F where
  app T :=
    { app := fun U => ↾fun φ => τ.app U.unop ≫ φ
      naturality := fun U V θ => by
        ext φ
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) (τ.naturality θ.unop).symm)).trans
          (Category.assoc _ _ _) }
  naturality T T' g := by
    ext U φ
    exact (Category.assoc _ _ _).symm

/-- **The restriction bifunctor** `(F, T) ↦ H(F, T)`. -/
abbrev homBif : (SimplexCategory ⥤ M)ᵒᵖ ⥤ M ⥤ SSet.{v} where
  obj F := homFunctor F.unop
  map τ := homNat τ.unop
  map_id F := by
    ext T U φ
    exact Category.id_comp _
  map_comp τ σ := by
    ext T U φ
    exact Category.assoc _ _ _

lemma tensorAdj_homEquiv (F : SimplexCategory ⥤ M) (K : SSet.{v}) (T : M) :
    (tensorAdj F).homEquiv K T = tensorHomEquiv F K T := by
  unfold tensorAdj Adjunction.adjunctionOfEquivLeft
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) K) T

/-- **Weighting and restriction form an adjunction with a parameter.** -/
noncomputable def tensorPAdj : (tensorBif : (SimplexCategory ⥤ M) ⥤ SSet.{v} ⥤ M) ⊣₂ homBif :=
  ParametrizedAdjunction.mk' (fun F => tensorAdj F) (fun {F G} τ {K} {T} g => by
    rw [tensorAdj_homEquiv, tensorAdj_homEquiv]
    ext U x
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (ι_tensorNat_app τ K _)).trans
      (Category.assoc _ _ _)))

/-! ### Relative weighted maps -/

section Lifting

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

local notation "R" => SimplexReedy.reedy

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

lemma tensorStdSimplexIso_natural {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) (n : ℕ) :
    (tensorNat τ).app (Δ[n] : SSet.{v}) ≫ (tensorStdSimplexIso G n).hom = (tensorStdSimplexIso F n).hom ≫ τ.app ⦋n⦌ := by
  refine colimit.hom_ext fun e => ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (ι_tensorNat_app τ _ e)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ι_tensorStdSimplexIso_hom G n e)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (ι_tensorStdSimplexIso_hom F n e)).symm
  exact (τ.naturality _).symm

lemma tensorBoundaryIso_natural {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) (n : ℕ) :
    Reedy.latchFMap R τ ⦋n⦌ ≫ (tensorBoundaryIso G n).inv =
      (tensorBoundaryIso F n).inv ≫ (tensorNat τ).app (bdry.{v} n) := by
  refine Reedy.latching_hom_ext R _ le_rfl fun a => ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Reedy.latchι_latchingMap R _ le_rfl a)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (latchι_tensorBoundaryIso_inv G n a)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (latchι_tensorBoundaryIso_inv F n a)).symm
  exact (ι_tensorNat_app τ (bdry.{v} n) ((latchToSimp.{v} n).obj a)).symm

lemma tensor_boundary_latchMap' (F : SimplexCategory ⥤ M) (n : ℕ) :
    (tensorBoundaryIso F n).inv ≫ (tensorFunctor F).map (boundary.{v} n).ι =
      Reedy.latchMap R F ⦋n⦌ ≫ (tensorStdSimplexIso F n).inv := by
  rw [← tensor_boundary_latchMap F n]
  simp

/-- **The relative weighted boundary map is the relative latching map.** -/
noncomputable def bdrySq {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) (n : ℕ) :
    (tensorBif : (SimplexCategory ⥤ M) ⥤ SSet.{v} ⥤ M).PushoutObjObj τ (boundary.{v} n).ι where
  pt := pushout (Reedy.latchMap R F ⦋n⦌) (Reedy.latchFMap R τ ⦋n⦌)
  inl := (tensorBoundaryIso G n).hom ≫ pushout.inr _ _
  inr := (tensorStdSimplexIso F n).hom ≫ pushout.inl _ _
  isPushout := (IsPushout.of_hasPushout (Reedy.latchMap R F ⦋n⦌) (Reedy.latchFMap R τ ⦋n⦌)).flip.of_iso
    (tensorBoundaryIso F n).symm (tensorBoundaryIso G n).symm (tensorStdSimplexIso F n).symm (Iso.refl _)
    (tensorBoundaryIso_natural τ n) (tensor_boundary_latchMap' F n).symm (by simp) (by simp)
  ι := Reedy.relLatch R τ ⦋n⦌ ≫ (tensorStdSimplexIso G n).inv
  inl_ι := by
    change ((tensorBoundaryIso G n).hom ≫ pushout.inr _ _) ≫ Reedy.relLatch R τ ⦋n⦌ ≫ (tensorStdSimplexIso G n).inv = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Reedy.inr_relLatch R τ ⦋n⦌)))).trans ?_
    rw [← tensor_boundary_latchMap G n]
    simp
  inr_ι := by
    change ((tensorStdSimplexIso F n).hom ≫ pushout.inl _ _) ≫ Reedy.relLatch R τ ⦋n⦌ ≫ (tensorStdSimplexIso G n).inv = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Reedy.inl_relLatch R τ ⦋n⦌)))).trans ?_
    rw [← Category.assoc, ← tensorStdSimplexIso_natural τ n]
    simp

variable [ModelCategory M]

/-- The relative restriction map of `τ` and `p`. -/
noncomputable abbrev relRestr {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) {T S : M} (p : T ⟶ S) :=
  Functor.PullbackObjObj.ofHasPullback (homBif : (SimplexCategory ⥤ M)ᵒᵖ ⥤ M ⥤ SSet.{v}) τ p

/-- If the relative boundary maps of `τ` lift against `p`, the relative restriction map of `τ` and `p`
lifts against every monomorphism. -/
lemma relRestr_rlp_mono {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) {T S : M} (p : T ⟶ S)
    (h : ∀ n, HasLiftingProperty (bdrySq.{v} τ n).ι p) : (monomorphisms SSet.{v}).rlp (relRestr τ p).π := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (tensorPAdj.hasLiftingProperty_iff (bdrySq τ n) (relRestr τ p)).1 (h n)

/-- **For a Reedy trivial cofibration `τ`, every relative weighted boundary map is a trivial
cofibration.** -/
theorem bdrySq_trivialCofibration {F G : SimplexCategory ⥤ M} (τ : F ⟶ G)
    (hτ : Reedy.reedyCof R M τ ∧ Reedy.reedyW M τ) (n : ℕ) : trivialCofibrations M (bdrySq.{v} τ n).ι := by
  have h := (Reedy.reedyTrivCof_iff R τ).1 hτ ⦋n⦌
  rw [mem_trivialCofibrations_iff] at h ⊢
  obtain ⟨hc, hw⟩ := h
  exact ⟨(cofibration_iff _).2 ((cofibrations M).comp_mem _ _ ((cofibration_iff _).1 hc)
      ((cofibrations M).of_isIso (tensorStdSimplexIso G n).inv)),
    (weakEquivalence_iff _).2 ((weakEquivalences M).comp_mem _ _ ((weakEquivalence_iff _).1 hw)
      ((weakEquivalences M).of_isIso (tensorStdSimplexIso G n).inv))⟩

end Lifting

end Frame

end StableAdams.SectionedFibrationClassification
