module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of `J`-classes along a categorical equivalence

For maps `t : A ⟶ A'`, `v : A' ⟶ B` of simplicial sets and a quasicategory `D`:

* `classRestr_comp`: `[B, D]_J → [A', D]_J → [A, D]_J` composes to restriction along `t ≫ v`;
* **`classRestr_bijective_of_t2`**: if `A`, `A'` are quasicategories and `t` is a categorical
  equivalence (`CET.T2`), then `t^* : [A', D]_J → [A, D]_J` is bijective;
* `onEdge_pre`: the value of `x ∘ t` on an edge `w` of `A` is the value of `x` on `t(w)`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest StableAdams.SectionedFibrationClassification.Core
  StableAdams.SectionedFibrationClassification.CET StableAdams.SectionedFibrationClassification.FunComplex

section Generic

variable {A A' B : SSet.{u}} (D : SSet.{u}) [D.Quasicategory]

lemma jClass_surjective (K : SSet.{u}) (c : JClasses K D) : ∃ x, jClass K D x = c :=
  Quotient.inductionOn c fun a => ⟨a.pt, rfl⟩

omit [D.Quasicategory] in
lemma pre_comp_app (t : A ⟶ A') (v : A' ⟶ B) (x : (Fun B D) _⦋0⦌) :
    (JInv.pre D (t ≫ v)).app _ x = (JInv.pre D t).app _ ((JInv.pre D v).app _ x) := by
  rw [show JInv.pre D (t ≫ v) = JInv.pre D v ≫ JInv.pre D t from HammockUniversalProperty.restr_comp3 D t v]
  rfl

lemma classRestr_comp (t : A ⟶ A') (v : A' ⟶ B) (c : JClasses B D) :
    classRestr (t ≫ v) D c = classRestr t D (classRestr v D c) := by
  obtain ⟨x, rfl⟩ := jClass_surjective D B c
  rw [classRestr_jClass, classRestr_jClass, classRestr_jClass, pre_comp_app]

lemma cr_cv' (t : A ⟶ A') (x : (Fun A' D) _⦋0⦌) :
    (CoreRes.cr D t).app _ (cv x) = cv ((JInv.pre D t).app _ x) := rfl

/-- **A categorical equivalence induces a bijection on `J`-classes of maps into every
quasicategory.** -/
theorem classRestr_bijective_of_t2 [A.Quasicategory] [A'.Quasicategory] (t : A ⟶ A') (ht : T2 t) :
    Function.Bijective (classRestr t D) := by
  have h4 := t3_t4 t (t2_t3 t ht) D
  constructor
  · intro c₁ c₂ hc
    obtain ⟨x, rfl⟩ := jClass_surjective D A' c₁
    obtain ⟨y, rfl⟩ := jClass_surjective D A' c₂
    rw [classRestr_jClass, classRestr_jClass, jClass_eq_iff] at hc
    rw [jClass_eq_iff]
    apply h4.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, cr_cv', cr_cv', hc]
  · intro c
    obtain ⟨y, rfl⟩ := jClass_surjective D A c
    obtain ⟨p, hp⟩ := h4.2 (SSet.π₀.mk (cv y))
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective p
    have hv : v = cv v.1 := rfl
    refine ⟨jClass A' D v.1, ?_⟩
    rw [classRestr_jClass, jClass_eq_iff, ← cr_cv', ← hv, ← SSet.mapπ₀_mk, hp]

variable [B.Quasicategory]

omit [D.Quasicategory] [B.Quasicategory] in
lemma onEdge_pre (t : A ⟶ A') (x : (Fun A' D) _⦋0⦌) (w : A _⦋1⦌) :
    onEdge A D ((JInv.pre D t).app _ x) w = onEdge A' D x (t.app _ w) := rfl

end Generic

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection
