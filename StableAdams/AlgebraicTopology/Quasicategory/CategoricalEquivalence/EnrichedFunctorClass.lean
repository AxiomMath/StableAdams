module

public import StableAdams.AlgebraicTopology.SimplicialCategory.PathObjectCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of `J`-classes and the path category

* `classRestr_toV`: for `u : K ⟶ L` and a map `g : L ⟶ D` into a quasicategory, restriction along
  `u` sends the class of `g` in `[L, D]_J` to the class of `u ≫ g` in `[K, D]_J`.
* `PT T`: the path category `P(𝟙_T)` of a simplicial category `T` (Mathlib `SimplicialCategory`,
  objects and homs in `Type u`), as a Mathlib simplicial category.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory MorphismProperty MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
 StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

section Phi

variable (A : Type u) [Category.{u} A] [SimplicialCategory A]
  (T : Type u) [Category.{u} T] [SimplicialCategory T]

variable {A T}

lemma classRestr_toV {K L D : SSet.{u}} [D.Quasicategory] (u : K ⟶ L) (g : L ⟶ D) :
    classRestr u D (jClass L D (toV g)) = jClass K D (toV (u ≫ g)) := by
  rw [classRestr_jClass]
  congr 1

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

end Phi

section Path

variable (T : Type u) [Category.{u} T] [SimplicialCategory T]

/-- **The path category of `T`**, `P(𝟙_T)` as a Mathlib simplicial category. -/
abbrev PT : Type u := ForgetEnrichment SSet.{u} (PC (EnrichedFunctor.id SSet.{u} T))

variable [hT : ∀ a b : T, KanComplex (sHom a b : SSet.{u})]

end Path

end StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence
