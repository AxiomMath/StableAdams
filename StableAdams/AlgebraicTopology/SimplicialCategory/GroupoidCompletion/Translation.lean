module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentCategory
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Translation by a `π₀`-invertible vertex is a weak equivalence

Generic, for any simplicial category `C` (`Category.{u}`, `SSet.{u}`-enriched):

* `evV φ v`: a map `K ⊗ Z ⟶ L` evaluated at a vertex `v` of `Z`; an edge `e : v₀ → v₁` gives a
  simplicial homotopy `evH φ e` between the evaluations, hence homotopic realizations
  (`evV_homotopic_of_edge`), and vertices in one component give homotopic realizations
  (`evV_homotopic_of_mk`);
* `preV y f : C(b, y) ⟶ C(a, y)`, `σ ↦ f ∘ σ`, for a vertex `f ∈ C(a, b)_0`; it composes as `f`
  does (`preV_comp`, `preV_id`);
* **`preV_weak`**: if the class of `f` in `π₀ C` is invertible, translation by `f` is a weak
  equivalence (a homotopy inverse is translation by any representative of the inverse class).

These are the elementary homotopy-inverse inputs of the Dwyer–Kan argument; they use only
simplicial homotopies through edges, no strict inverses.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation

open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.SectionedFibrationClassification.Binerve

/-! ### Evaluation at a vertex -/

section Eval

variable {K Z L : SSet.{u}}

/-- `k ↦ φ(k, v)`. -/
def evV (φ : K ⊗ Z ⟶ L) (v : Z _⦋0⦌) : K ⟶ L := lift (𝟙 K) (SSet.const v) ≫ φ

lemma const_yoneda_edge {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) (i : Fin 2) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm i) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e.edge) : K ⟶ Z) := by
  rw [SSet.const_comp]
  congr 1

lemma vtx0_eq {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) :
    Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = v₀ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext k
    fin_cases k
    rfl
  rw [h]
  exact e.src_eq

lemma vtx1_eq {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) :
    Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = v₁ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext k
    fin_cases k
    rfl
  rw [h]
  exact e.tgt_eq

/-- The homotopy through an edge. -/
def evH (φ : K ⊗ Z ⟶ L) {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) : K ⊗ Δ[1] ⟶ L :=
  (K ◁ SSet.yonedaEquiv.symm e.edge) ≫ φ

lemma evH_ι₀ (φ : K ⊗ Z ⟶ L) {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) :
    SSet.ι₀ ≫ evH φ e = evV φ v₀ := by
  unfold evH evV SSet.ι₀
  rw [← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, const_yoneda_edge, vtx0_eq, lift_snd]

lemma evH_ι₁ (φ : K ⊗ Z ⟶ L) {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) :
    SSet.ι₁ ≫ evH φ e = evV φ v₁ := by
  unfold evH evV SSet.ι₁
  rw [← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, const_yoneda_edge, vtx1_eq, lift_snd]

lemma evV_homotopic_of_edge (φ : K ⊗ Z ⟶ L) {v₀ v₁ : Z _⦋0⦌} (e : SSet.Edge v₀ v₁) :
    ((SSet.toTop.map (evV φ v₀)).hom).Homotopic (SSet.toTop.map (evV φ v₁)).hom :=
  KanQuillen.homotopic_of_homotopy (evH φ e) (evH_ι₀ φ e) (evH_ι₁ φ e)

/-- **Vertices in one component give homotopic realizations.** -/
theorem evV_homotopic_of_mk (φ : K ⊗ Z ⟶ L) {v₀ v₁ : Z _⦋0⦌}
    (h : SSet.π₀.mk v₀ = SSet.π₀.mk v₁) :
    ((SSet.toTop.map (evV φ v₀)).hom).Homotopic (SSet.toTop.map (evV φ v₁)).hom := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact evV_homotopic_of_edge φ hab.some
  | refl a => exact ContinuousMap.Homotopic.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end Eval

/-! ### Translations in a simplicial category -/

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- **Pre-composition** `σ ↦ f ∘ σ`. -/
def preV (y : C) {a b : C} (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌) :
    (EnrichedCategory.Hom (V := SSet.{u}) b y) ⟶ EnrichedCategory.Hom a y :=
  evV ((β_ _ _).hom ≫ eComp SSet.{u} a b y) f

lemma preV_app (y : C) {a b : C} (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (σ : (EnrichedCategory.Hom (V := SSet.{u}) b y).obj n) :
    (preV y f).app n σ = (eComp SSet.{u} a b y).app n
      ((EnrichedCategory.Hom (V := SSet.{u}) a b).map (SimplexCategory.const n.unop ⦋0⦌ 0).op f, σ) :=
  rfl

lemma degV_comp {a b c : C} (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌)
    (g : (EnrichedCategory.Hom (V := SSet.{u}) b c) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    (EnrichedCategory.Hom (V := SSet.{u}) a c).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (lcomp 0 f g) =
      (eComp SSet.{u} a b c).app n
        ((EnrichedCategory.Hom (V := SSet.{u}) a b).map (SimplexCategory.const n.unop ⦋0⦌ 0).op f,
          (EnrichedCategory.Hom (V := SSet.{u}) b c).map (SimplexCategory.const n.unop ⦋0⦌ 0).op g) :=
  DegreewiseHammockComparison.Hammock.eComp_natural a b c _ f g

lemma degV_id (a : C) (n : SimplexCategoryᵒᵖ) :
    (EnrichedCategory.Hom (V := SSet.{u}) a a).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (lid 0 a) = lid n.unop.len a :=
  DegreewiseHammockComparison.Hammock.eId_natural a _

lemma preV_comp (y : C) {a b c : C} (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌)
    (g : (EnrichedCategory.Hom (V := SSet.{u}) b c) _⦋0⦌) :
    preV y g ≫ preV y f = preV y (lcomp 0 f g) := by
  ext n σ
  change (preV y f).app n ((preV y g).app n σ) = (preV y (lcomp 0 f g)).app n σ
  rw [preV_app, preV_app, preV_app, degV_comp]
  exact (lcomp_assoc n.unop.len (O := C) _ _ σ).symm

lemma preV_id (y a : C) : preV y (lid 0 a) = 𝟙 (EnrichedCategory.Hom (V := SSet.{u}) a y) := by
  ext n σ
  change (preV y (lid 0 a)).app n σ = σ
  rw [preV_app, degV_id]
  exact lid_comp n.unop.len (O := C) σ

lemma preV_homotopic (y : C) {a b : C} {f f' : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌}
    (h : (mk0 f : (toPi0 a : Pi0 C) ⟶ toPi0 b) = mk0 f') :
    ((SSet.toTop.map (preV y f)).hom).Homotopic (SSet.toTop.map (preV y f')).hom :=
  evV_homotopic_of_mk _ h

lemma realize_comp {A B D : SSet.{u}} (p : A ⟶ B) (q : B ⟶ D) :
    (SSet.toTop.map (p ≫ q)).hom = (SSet.toTop.map q).hom.comp (SSet.toTop.map p).hom := by
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp]

lemma realize_id (A : SSet.{u}) : (SSet.toTop.map (𝟙 A)).hom = ContinuousMap.id _ := by
  rw [CategoryTheory.Functor.map_id, TopCat.hom_id]

/-- **Pre-composition with a `π₀`-invertible vertex is a weak equivalence.** -/
theorem preV_weak (y : C) {a b : C} (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌)
    (hf : IsIso (mk0 f : (toPi0 a : Pi0 C) ⟶ toPi0 b)) :
    SSetW.IsWeakEquivalence (preV y f) := by
  obtain ⟨g, hg⟩ := mk0_surjective (inv (mk0 f : (toPi0 a : Pi0 C) ⟶ toPi0 b))
  have h1 : (mk0 (lcomp 0 f g) : (toPi0 a : Pi0 C) ⟶ toPi0 a) = mk0 (lid 0 a) := by
    rw [← mk0_comp, hg, IsIso.hom_inv_id, mk0_id]
  have h2 : (mk0 (lcomp 0 g f) : (toPi0 b : Pi0 C) ⟶ toPi0 b) = mk0 (lid 0 b) := by
    rw [← mk0_comp, hg, IsIso.inv_hom_id, mk0_id]
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map (preV y g)).hom) ?_ ?_
  · rw [← realize_comp, preV_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (preV_homotopic y h2).symm ?_
    rw [preV_id, realize_id]
    exact IsWeakHomotopyEquivalence.id
  · rw [← realize_comp, preV_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (preV_homotopic y h1).symm ?_
    rw [preV_id, realize_id]
    exact IsWeakHomotopyEquivalence.id

end StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation
