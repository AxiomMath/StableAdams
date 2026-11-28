module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-homotopy is symmetric and transitive

`J`-homotopy of maps `K ⟶ D` into a quasicategory is symmetric and transitive (`jHom_symm`,
`jHom_trans`), through equivalence edges of `Fun(K, D)` and their classes (`jClass_eq_iff_eqRel`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
 StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest

section JRel

variable {K D : SSet.{u}} [D.Quasicategory]

lemma eqRel_symm_fun {x y : (Fun K D) _⦋0⦌} (h : EqRel (Fun K D) x y) : EqRel (Fun K D) y x :=
  (jClass_eq_iff_eqRel K D y x).1 ((jClass_eq_iff_eqRel K D x y).2 h).symm

lemma eqRel_trans_fun {x y z : (Fun K D) _⦋0⦌} (h₁ : EqRel (Fun K D) x y) (h₂ : EqRel (Fun K D) y z) :
    EqRel (Fun K D) x z :=
  (jClass_eq_iff_eqRel K D x z).1
    (((jClass_eq_iff_eqRel K D x y).2 h₁).trans ((jClass_eq_iff_eqRel K D y z).2 h₂))

lemma jHom_of_eqRel {a b : K ⟶ D} (h : EqRel (Fun K D) (CTest.toV a) (CTest.toV b)) :
    Nonempty (JHomotopy a b) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨H, -⟩ := StableAdams.GammaSpaceHomotopyTheory.JHomotopyOfEquivalenceEdge.jHomotopy_of_edge_restr a b e he
  exact ⟨H⟩

lemma jHom_symm {a b : K ⟶ D} (h : Nonempty (JHomotopy a b)) : Nonempty (JHomotopy b a) :=
  jHom_of_eqRel (eqRel_symm_fun (eqRel_of_jHomotopy h.some))

lemma jHom_trans {a b c : K ⟶ D} (h₁ : Nonempty (JHomotopy a b)) (h₂ : Nonempty (JHomotopy b c)) :
    Nonempty (JHomotopy a c) :=
  jHom_of_eqRel (eqRel_trans_fun (eqRel_of_jHomotopy h₁.some) (eqRel_of_jHomotopy h₂.some))

end JRel

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
