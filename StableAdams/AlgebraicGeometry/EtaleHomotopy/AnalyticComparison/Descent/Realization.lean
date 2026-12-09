module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal-singular-to-realization comparison for the analytic simplicial space

For a simplicial complex scheme `X : SimplicialObject (Over Spec ℂ)`, let `Z := X ⋙ ptFunctor` be
its analytic simplicial space, `k ↦ X_k^{an}` (`StableAdams.AlgebraicPermutativeCategories.ptFunctor`). Its
realization is the coend `Q Z` (`StableAdams.SimplicialSpaceRealization.Q`), the quotient of
`∐ Z_n × Δⁿ`.

* `singX_eq_diag`: `singX ptFunctor X = diag Sing (X^{an})` is literally
  `StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (singBis Z)` (`rfl`). Both diagonals act by
  `(F.map θ).app ≫ (F.obj _).map θ`.
* `cMap X : singX ptFunctor X ⟶ Sing (Q Z)` is the adjoint of the continuous
  `qZ Z : |diag Sing Z| → Q Z` (`qZ [σ, t] = [σ(t), t]`): the unit `diag Sing Z ⟶ Sing |diag Sing Z|`
  followed by `Sing (qZ Z)`.
* `cMap_natural`: naturality for maps `f : Y ⟶ X` over `Spec ℂ`, from `qZ_natural`.
* `sing_weq`: the singular complex of a weak homotopy equivalence of spaces is a weak equivalence
  of simplicial sets.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable (X : SimplicialObject (Over SpecC))

/-- The analytic simplicial space `k ↦ X_k^{an}`. -/
abbrev Zan : SimplexCategoryᵒᵖ ⥤ TopCat.{0} := X ⋙ ptFunctor

/-- The diagonal singular object `singX ptFunctor X` is the diagonal of `singBis`. -/
theorem singX_eq_diag : singX ptFunctor X = diag.obj (singBis (Zan X)) := rfl

/-- The realization `|X^{an}| = Q Z`, as a topological space. -/
abbrev realAn : TopCat.{0} := TopCat.of (Q (Zan X))

/-- **The comparison** `diag Sing (X^{an}) ⟶ Sing |X^{an}|`: the adjoint of `qZ`. -/
def cMap : singX ptFunctor X ⟶ TopCat.toSSet.obj (realAn X) :=
  sSetTopAdj.unit.app (diag.obj (singBis (Zan X))) ≫
    TopCat.toSSet.map (TopCat.ofHom (qZ (Zan X)))

variable [∀ n, IsLocallyNoetherian ((Xs X).obj n)] (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌))
  (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

/-- Singular complexes of weak homotopy equivalences are weak equivalences. -/
lemma sing_weq {T T' : TopCat.{0}} (f : T ⟶ T') (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map f) := by
  change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map (TopCat.toSSet.map f)).hom
  have hε := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit T
  have hε' := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit T'
  have hsq : (sSetTopAdj.counit.app T').hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom =
      f.hom.comp (sSetTopAdj.counit.app T).hom := by
    rw [← TopCat.hom_comp, ← TopCat.hom_comp]
    exact congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((sSetTopAdj.counit.app T').hom.comp
      (SSet.toTop.map (TopCat.toSSet.map f)).hom) := by
    rw [hsq]
    exact hf.comp hε
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left hε' h2

variable {X}

/-! ### Naturality -/

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **Naturality of the comparison** in maps of simplicial schemes over `Spec ℂ`. -/
theorem cMap_natural {Y : SimplicialObject (Over SpecC)} (f : Y ⟶ X) :
    cMap Y ≫ TopCat.toSSet.map (TopCat.ofHom (map (Functor.whiskerRight f ptFunctor))) =
      (tripleF ptFunctor).map (Functor.whiskerRight f (Functor.const SimplexCategoryᵒᵖ)) ≫ cMap X := by
  have hq : TopCat.ofHom (qZ (Zan Y)) ≫ TopCat.ofHom (map (Functor.whiskerRight f ptFunctor)) =
      SSet.toTop.map (diag.map (singMap (Functor.whiskerRight f ptFunctor))) ≫
        TopCat.ofHom (qZ (Zan X)) := by
    ext x
    exact (qZ_natural (Functor.whiskerRight f ptFunctor) x).symm
  change sSetTopAdj.unit.app (diag.obj (singBis (Zan Y))) ≫
      (TopCat.toSSet.map (TopCat.ofHom (qZ (Zan Y))) ≫
        TopCat.toSSet.map (TopCat.ofHom (map (Functor.whiskerRight f ptFunctor)))) =
    diag.map (singMap (Functor.whiskerRight f ptFunctor)) ≫
      (sSetTopAdj.unit.app (diag.obj (singBis (Zan X))) ≫ TopCat.toSSet.map (TopCat.ofHom (qZ (Zan X))))
  rw [← Functor.map_comp, hq, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (sSetTopAdj.unit.naturality (diag.map (singMap (Functor.whiskerRight f ptFunctor)))).symm

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
