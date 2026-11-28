module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Restriction
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.Quasicategory.Localization.UniversalProperty
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.KanFiber
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivalence edges of the localization are isomorphisms of the ordinary localization

* `vkv`, `vkvInv`, `vkvInv_kv`, `vkvInv_whisker`, `yE_app_zero`, `range_vtx_le`, **`lift_ell_exists`** (generic): every
  `W`-inverting map `q : N A → E` into a quasicategory factors EXACTLY as `ℓ ≫ F` through `L(A, W)` (the
  unconditional trivial fibration HammockNerveUniversalProperty `restrictionCoreTrivFib`, lifted against `∅ ⊂ Δ[0]`);
* `nQ`, `nQ_mk₁`, `isEquivEdge_map'`, `iso_of_nerve_equivEdge`: the nerve of the localization
  functor `W.Q`; simplicial maps preserve equivalence edges, and an equivalence edge of a nerve is
  an isomorphism (Mathlib `nerve.homEquiv_comp`);
* **`iso_of_equivEdge`**: an equivalence edge `ℓa → ℓb` of `L(A, W)` gives an isomorphism `W.Q a ≅ W.Q b` in the
  ordinary localization `W⁻¹A` (factor the nerve of `W.Q` through `ℓ`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

universe v w u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

/-- The vertex of `Fun(A, B)` of a map. -/
abbrev vkv {A B : SSet.{u}} (f : A ⟶ B) : (Fun A B) _⦋0⦌ := (fst A (Δ[0] : SSet.{u}) ≫ f : A ⊗ Δ[0] ⟶ B)

/-- The map of a vertex of `Fun(A, B)`. -/
def vkvInv {A B : SSet.{u}} (p : (Fun A B) _⦋0⦌) : A ⟶ B :=
  lift (𝟙 A) (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫ (p : A ⊗ Δ[0] ⟶ B)

lemma vkvInv_kv {A B : SSet.{u}} (q : A ⟶ B) : vkvInv (vkv q) = q := by
  change lift (𝟙 A) _ ≫ fst A (Δ[0] : SSet.{u}) ≫ q = q
  rw [lift_fst_assoc, Category.id_comp]

lemma vkvInv_whisker {X Y D : SSet.{u}} (g : X ⟶ Y) (p : (Fun Y D) _⦋0⦌) :
    vkvInv (show (Fun X D) _⦋0⦌ from (g ▷ _) ≫ (p : Y ⊗ Δ[0] ⟶ D)) = g ≫ vkvInv p := by
  let p' : Y ⊗ Δ[0] ⟶ D := p
  change lift (𝟙 X) (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫ (g ▷ _) ≫ p' =
    g ≫ lift (𝟙 Y) (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫ p'
  rw [← Category.assoc, ← Category.assoc]
  congr 1

lemma yE_app_zero {X : SSet.{u}} (x : X _⦋0⦌) (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv.symm x).app _ y = x := by
  obtain rfl : y = SSet.yonedaEquiv (𝟙 _) := Subsingleton.elim _ _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

section Lift

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]
  (E : SSet.{max w v}) [E.Quasicategory]

omit [W.IsMultiplicative] in
lemma range_vtx_le (q : nerve A ⟶ E) (hq : ∀ w ∈ markN W, IsEquivEdge (SSet.Edge.mk' (q.app _ w))) :
    Subcomplex.range (SSet.yonedaEquiv.symm (vkv q)) ≤ coreW W E := by
  refine le_inf ?_ (range_le_core _ fun e => ?_)
  · rintro U _ ⟨σ, rfl⟩
    refine (lift_cond_iff (nerve A) (markN W) E (SSet.yonedaEquiv.symm (vkv q))).2 (fun y => ?_) U σ
    rw [yE_app_zero]
    intro w hw
    change IsEquivEdge (SSet.Edge.mk' (onEdge (nerve A) E (CTest.toV q) w))
    rw [toV_onEdge (K := nerve A) (D := E)]
    exact hq w hw
  · obtain rfl : e = (Δ[0] : SSet.{max w v}).σ 0 (SSet.yonedaEquiv (𝟙 _)) := Subsingleton.elim _ _
    change IsEquivEdge (SSet.Edge.mk' ((SSet.yonedaEquiv.symm (vkv q)).app _
      ((Δ[0] : SSet.{max w v}).map (SimplexCategory.σ 0).op _)))
    rw [NatTrans.naturality_apply, yE_app_zero]
    exact isEquivEdge_degen _

/-- **Exact factorization through `ℓ`** of every `W`-inverting map into a quasicategory. -/
theorem lift_ell_exists (q : nerve A ⟶ E) (hq : ∀ w ∈ markN W, IsEquivEdge (SSet.Edge.mk' (q.app _ w))) :
    ∃ F : LL W ⟶ E, ell W ≫ F = q := by
  have hp := HammockNerveUniversalProperty.restrictionCoreTrivFib W E
  have hi : monomorphisms SSet.{max w v} ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex).ι) :=
    MorphismProperty.monomorphisms.infer_property _
  have := hp _ hi
  let b : (Δ[0] : SSet.{max w v}) ⟶ (coreW W E : SSet.{max w v}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm (vkv q)) (range_vtx_le W E q hq)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{max w v}).Subcomplex).ι (pW W E) b :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨vkvInv (SSet.yonedaEquiv (sq.lift ≫ (core (Fun (LL W) E)).ι)), ?_⟩
  have h2 := congrArg (fun g => SSet.yonedaEquiv (g ≫ (coreW W E).ι)) sq.fac_right
  simp only [Category.assoc, pW_ι, b, Subcomplex.lift_ι] at h2
  rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
  rw [← vkvInv_whisker, ← vkvInv_kv q, ← h2]
  rfl

end Lift

section Iso

variable {B : Type w} [SmallCategory B]

/-- Equivalence edges are preserved by simplicial maps. -/
lemma isEquivEdge_map' {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] (φ : X ⟶ Y) {x y : X _⦋0⦌}
    {f : X.Edge x y} (hf : IsEquivEdge f) : IsEquivEdge (f.map φ) := by
  have : IsIso (cls f) := hf
  change IsIso (cls (f.map φ))
  rw [← hMap_cls]
  exact (hMap φ).map_isIso (cls f)

/-- **An equivalence edge of a nerve is an isomorphism.** -/
lemma iso_of_nerve_equivEdge {x y : ComposableArrows B 0} {f : (nerve B).Edge x y} (hf : IsEquivEdge f) :
    Nonempty (nerveEquiv x ≅ nerveEquiv y) := by
  obtain ⟨g, ⟨t1⟩, ⟨t2⟩⟩ := (isEquivEdge_iff f).1 hf
  have h1 := nerve.homEquiv_comp t1
  have h2 := nerve.homEquiv_comp t2
  rw [nerve.homEquiv_id] at h1 h2
  exact ⟨⟨nerve.homEquiv f, nerve.homEquiv g, h1, h2⟩⟩

end Iso

section Loc

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- The nerve of the localization functor. -/
def nQ : nerve A ⟶ (nerve W.Localization : SSet.{max w v}) where
  app _ := ↾fun X => (W.Q.mapComposableArrows _).obj X

omit [W.IsMultiplicative] in
lemma nQ_mk₁ (w : (nerve A) _⦋1⦌) :
    (nQ W).app _ w = ComposableArrows.mk₁ (W.Q.map (w : ComposableArrows A 1).hom) :=
  ComposableArrows.ext₁ rfl rfl (by dsimp only; rfl)

/-- **Equivalence edges of `L(A, W)` between `ℓ`-vertices are isomorphisms of `W⁻¹A`.** -/
theorem iso_of_equivEdge {a b : A}
    (e : (LL W).Edge ((ell W).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve A) _⦋0⦌)) ((ell W).app (op ⦋0⦌) (nerveEquiv.symm b : (nerve A) _⦋0⦌)))
    (he : IsEquivEdge e) : Nonempty (W.Q.obj a ≅ W.Q.obj b) := by
  obtain ⟨F, hF⟩ := lift_ell_exists W (nerve W.Localization) (nQ W) (fun w hw => by
    rw [nQ_mk₁]
    have : IsIso (W.Q.map (w : ComposableArrows A 1).hom) := Localization.inverts W.Q W _ hw
    exact LeftFibTot.isEquivEdge_nerve_iso _)
  obtain ⟨i⟩ := iso_of_nerve_equivEdge (isEquivEdge_map' F he)
  have ha : F.app _ ((ell W).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve A) _⦋0⦌)) = (nQ W).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve A) _⦋0⦌) := by
    rw [← hF]; rfl
  have hb : F.app _ ((ell W).app (op ⦋0⦌) (nerveEquiv.symm b : (nerve A) _⦋0⦌)) = (nQ W).app (op ⦋0⦌) (nerveEquiv.symm b : (nerve A) _⦋0⦌) := by
    rw [← hF]; rfl
  rw [ha, hb] at i
  exact ⟨i⟩

end Loc

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
