module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences of quasicategories: two-out-of-three and precomposition

The categorical-equivalence notion is the project's `J`-inverse test `CET.T2` (an inverse up to
actual `J`-homotopies, equivalent to `T1`, `T3`, `T4` and implying `JInv.IsCatEquivJ` by
`categorical_equivalence_functor_core_test`).

* `cr_comp`: core restriction is contravariantly functorial;
* `t2_comp`, `t2_of_comp_left`, `t2_of_comp_right`: two-out-of-three for `CET.T2` between
  quasicategories (through `T3`, i.e. Kan–Quillen two-out-of-three on all core restrictions);
* `t2_pre`: a `J`-inverse `f` gives a `T2` precomposition `f^* : E^Y → E^X` for every quasicategory
  `E` (with the transported `J`-homotopies);
* `coreMap_weak_of_t2`: a `T2` map of quasicategories is weak on cores.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CET StableAdams.SectionedFibrationClassification.JInv StableAdams.SectionedFibrationClassification.Core SSet

lemma restr_comp3 (D : SSet.{u}) {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    ProductCone.restr (X := D) (a ≫ b) = pre D b ≫ pre D a :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : Z ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change ((a ≫ b) ▷ _) ≫ Φ' = (a ▷ _) ≫ (b ▷ _) ≫ Φ'
    rw [comp_whiskerRight, Category.assoc])

lemma cr_comp (D : SSet.{u}) [D.Quasicategory] {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    CoreRes.cr D (a ≫ b) = CoreRes.cr D b ≫ CoreRes.cr D a := by
  change coreMap (ProductCone.restr (X := D) (a ≫ b)) = _
  rw [show ProductCone.restr (X := D) (a ≫ b) = pre D b ≫ pre D a from restr_comp3 D a b,
    CET.coreMap_comp]

variable {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]

/-- **Two-out-of-three (composite).** -/
theorem t2_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : T2 f) (hg : T2 g) : T2 (f ≫ g) := by
  refine (categorical_equivalence_functor_core_test (f ≫ g)).2.1.2 fun D _ => ?_
  rw [cr_comp]
  exact (t2_t3 g hg D).comp (t2_t3 f hf D)

/-- **Two-out-of-three (right factor).** -/
theorem t2_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : T2 f) (hfg : T2 (f ≫ g)) : T2 g := by
  refine (categorical_equivalence_functor_core_test g).2.1.2 fun D _ => ?_
  have h := t2_t3 _ hfg D
  rw [cr_comp] at h
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (t2_t3 f hf D) h

/-- **Two-out-of-three (left factor).** -/
theorem t2_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : T2 g) (hfg : T2 (f ≫ g)) : T2 f := by
  refine (categorical_equivalence_functor_core_test f).2.1.2 fun D _ => ?_
  have h := t2_t3 _ hfg D
  rw [cr_comp] at h
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (t2_t3 g hg D) h

omit [X.Quasicategory] [Y.Quasicategory] in
/-- **Precomposition with a categorical equivalence is a categorical equivalence** of full functor
quasicategories, with inverse the precomposition with the inverse. -/
theorem t2_pre {f : X ⟶ Y} (hf : T2 f) (E : SSet.{u}) [E.Quasicategory] : T2 (pre E f) := by
  obtain ⟨g, ⟨B⟩, ⟨A⟩⟩ := hf
  obtain ⟨-, -, hY, hX, -⟩ := jInverse_precomp E f g A B
  exact ⟨pre E g, hY, hX⟩

/-- **A categorical equivalence of quasicategories is a weak equivalence on cores.** -/
theorem coreMap_weak_of_t2 {f : X ⟶ Y} (hf : T2 f) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (coreMap f) := by
  obtain ⟨g, ⟨B⟩, ⟨A⟩⟩ := hf
  have h1 := simpHom_of_J (coreJHom B)
  have h2 := simpHom_of_J (coreJHom A)
  rw [CET.coreMap_comp, CET.coreMap_id] at h1 h2
  exact (simplicial_homotopy_equivalence_weak _ _ h1 h2).1

end StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty
