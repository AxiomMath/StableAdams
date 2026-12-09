module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composition of categorical equivalences `IsCatEquivJ`

`J`-homotopy (`JRel a b`, that is `Nonempty (JHomotopy a b)`) between maps into a quasicategory is
reflexive and transitive (`jRel_refl`, `jRel_trans`) and a congruence for composition (`jRel_pre`,
`jRel_post`). Hence `J`-homotopy equivalences between quasicategories (`IsJEquiv`) compose
(`isJEquiv_comp`), and so do the categorical equivalences `JInv.IsCatEquivJ` of arbitrary simplicial
sets, which are tested by precomposition into every quasicategory (`isCatEquivJ_iff`):

* `isCatEquivJ_of_iso`: isomorphisms are categorical equivalences;
* `isCatEquivJ_comp`: composites of categorical equivalences are categorical equivalences.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace JHomotopyEquivalence

open SSet QCat JInv CTest

/-- `J`-homotopy, as a relation. -/
def JRel {K Z : SSet.{u}} (a b : K ⟶ Z) : Prop := Nonempty (JHomotopy a b)

section Rel

variable {K L M Z : SSet.{u}}

lemma jRel_refl (a : K ⟶ Z) : JRel a a :=
  ⟨{ H := fst _ _ ≫ a
     h₀ := by rw [lift_fst_assoc, Category.id_comp]
     h₁ := by rw [lift_fst_assoc, Category.id_comp] }⟩

lemma jRel_trans [Z.Quasicategory] {a b c : K ⟶ Z} (h₁ : JRel a b) (h₂ : JRel b c) : JRel a c := by
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  have e₁ := (jClass_eq_iff_eqRel K Z _ _).2 (eqRel_of_jHomotopy H₁)
  have e₂ := (jClass_eq_iff_eqRel K Z _ _).2 (eqRel_of_jHomotopy H₂)
  obtain ⟨e, he⟩ := (jClass_eq_iff_eqRel K Z _ _).1 (e₁.trans e₂)
  exact jHomotopy_of_edge a c e he

lemma lift_const_whisker (u : L ⟶ K) (i : Fin 2) :
    lift (𝟙 L) (SSet.const (jVertex.{u} i)) ≫ (u ▷ J.{u}) = u ≫ lift (𝟙 K) (SSet.const (jVertex i)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma jRel_pre (u : L ⟶ K) {a b : K ⟶ Z} (h : JRel a b) : JRel (u ≫ a) (u ≫ b) := by
  obtain ⟨H⟩ := h
  exact ⟨{ H := (u ▷ J.{u}) ≫ H.H
           h₀ := by rw [← Category.assoc, lift_const_whisker, Category.assoc, H.h₀]
           h₁ := by rw [← Category.assoc, lift_const_whisker, Category.assoc, H.h₁] }⟩

lemma jRel_post {a b : K ⟶ L} (h : JRel a b) (v : L ⟶ Z) : JRel (a ≫ v) (b ≫ v) := by
  obtain ⟨H⟩ := h
  exact ⟨{ H := H.H ≫ v
           h₀ := by rw [← Category.assoc, H.h₀]
           h₁ := by rw [← Category.assoc, H.h₁] }⟩

lemma jRel_congr (u : L ⟶ K) {a b : K ⟶ M} (h : JRel a b) (v : M ⟶ Z) : JRel (u ≫ a ≫ v) (u ≫ b ≫ v) :=
  jRel_pre u (jRel_post h v)

end Rel

/-- A **`J`-homotopy equivalence** `φ : P → Q`: a map `ψ : Q → P` with `φ ψ ≃ 1` and `ψ φ ≃ 1`. -/
def IsJEquiv {P Q : SSet.{u}} (φ : P ⟶ Q) : Prop := ∃ ψ : Q ⟶ P, JRel (φ ≫ ψ) (𝟙 P) ∧ JRel (ψ ≫ φ) (𝟙 Q)

section JEquiv

variable {P Q S : SSet.{u}} [P.Quasicategory] [Q.Quasicategory] [S.Quasicategory]

omit [Q.Quasicategory] in
lemma isJEquiv_comp {φ : P ⟶ Q} {χ : Q ⟶ S} (hφ : IsJEquiv φ) (hχ : IsJEquiv χ) : IsJEquiv (φ ≫ χ) := by
  obtain ⟨σ, h₁, h₂⟩ := hφ
  obtain ⟨τ, h₃, h₄⟩ := hχ
  refine ⟨τ ≫ σ, ?_, ?_⟩
  · have e := jRel_congr φ h₃ σ
    simp only [Category.assoc, Category.id_comp] at e ⊢
    exact jRel_trans e h₁
  · have e := jRel_congr τ h₂ χ
    simp only [Category.assoc, Category.id_comp] at e ⊢
    exact jRel_trans e h₄

end JEquiv

section CatEquiv

variable {X Y Z : SSet.{u}}

lemma pre_comp (D : SSet.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) : pre D (f ≫ g) = pre D g ≫ pre D f :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : Z ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change ((f ≫ g) ▷ _) ≫ Φ' = (f ▷ _) ≫ (g ▷ _) ≫ Φ'
    rw [comp_whiskerRight, Category.assoc])

lemma isCatEquivJ_iff (f : X ⟶ Y) : IsCatEquivJ f ↔ ∀ (D : SSet.{u}) [D.Quasicategory], IsJEquiv (pre D f) :=
  Iff.rfl

/-- **Isomorphisms are categorical equivalences.** -/
theorem isCatEquivJ_of_iso (e : X ≅ Y) : IsCatEquivJ e.hom := by
  refine isCatEquivJ_of_jInverse e.hom e.inv ?_ ?_
  · rw [e.inv_hom_id]; exact (jRel_refl _).some
  · rw [e.hom_inv_id]; exact (jRel_refl _).some

/-- **Composites of categorical equivalences are categorical equivalences.** -/
theorem isCatEquivJ_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCatEquivJ f) (hg : IsCatEquivJ g) :
    IsCatEquivJ (f ≫ g) := fun D _ => by
  rw [pre_comp D f g]
  exact isJEquiv_comp (hg D) (hf D)

end CatEquiv

end JHomotopyEquivalence

end StableAdams.SectionedFibrationClassification
