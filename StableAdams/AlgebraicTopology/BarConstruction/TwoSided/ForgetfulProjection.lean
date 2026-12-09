module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.DiagonalActionIso
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.SingularDiagonalComparison
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.LevelwiseWeakInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forgetful projection `B(E, H, X) → B(*, H, X)`

`forgetFun P β` is the internal functor `(e, h, x) ↦ (*, h, x)` (an instance of
`StableAdams.SimplicialSpaceRealization.BarSingular.barFunctor`); `forgetMap = (forgetFun).nerveMap` is a simplicial map.
For contractible `E` it is a levelwise homotopy equivalence (`levelHomotopyEquiv`): a chosen point
`e₀` gives the inverse `(*, h, x) ↦ (e₀, h, x)` of the degree's spaces and a contraction of `E`
gives the two homotopy-inverse equations. These inverses need not commute with faces. By proper
levelwise weak invariance (`StableAdams.SimplicialSpaceRealization.isWeak_map_of_levelwise`) the realized projection is a
weak homotopy equivalence (`isWeak_forget`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Simplicial unitInterval

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar StableAdams.SimplicialSpaceRealization.BarLatch

variable {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [TopologicalSpace X] (P : PrincipalBundle E B H) (β : ContLeftAction H X)

/-- The terminal right `H`-space `*` with the CGWH data of `H` from `P`. -/
abbrev ptAct : ContRightAction PUnit.{u + 1} H := pointRightAction P.α.cgG P.α.whG P.α.continuous_mul

/-- `B(*, H, X)` as a category. -/
abbrev pointBarCat : ContArrowCat.{u} := (ptAct P).twoSidedCat β

/-- **`B(*, H, X)`**. -/
abbrev pointBar : SimplexCategoryᵒᵖ ⥤ TopCat.{u} := (pointBarCat P β).internalNerve

/-- The forgetful internal functor `(e, h, x) ↦ (*, h, x)`. -/
def forgetFun : ContArrowFunctor (coefBarCat P β) (pointBarCat P β) :=
  StableAdams.SimplicialSpaceRealization.BarSingular.barFunctor P.α β (ptAct P) β (ContinuousMap.const E PUnit.unit)
    (MonoidHom.id H) continuous_id (ContinuousMap.id X) (fun _ _ => rfl) (fun _ _ => rfl)

/-- **The forgetful projection** `B(E, H, X) ⟶ B(*, H, X)`, a simplicial map. -/
abbrev forgetMap : coefBar P β ⟶ pointBar P β := (forgetFun P β).nerveMap

theorem ofLevel₂_forget {n : ℕ} (F : (coefBarCat P β).Level n) :
    (ptAct P).ofLevel₂ β ((forgetFun P β).levelMap n F) =
      (PUnit.unit, (P.α.ofLevel₂ β F).2.1, (P.α.ofLevel₂ β F).2.2) := rfl

/-! ### Levelwise homotopy equivalence -/

section Level

variable {P β} (n : ℕ)

/-- `(e, h, x)` coordinates are continuous. -/
theorem continuous_ofLevel₂_val {X₀ G₀ Y₀ : Type u} [TopologicalSpace X₀] [TopologicalSpace G₀]
    [TopologicalSpace Y₀] [Monoid G₀] (α₀ : ContRightAction X₀ G₀) (β₀ : ContLeftAction G₀ Y₀) :
    Continuous fun F : (α₀.twoSidedCat β₀).Level n => α₀.ofLevel₂ β₀ F :=
  continuous_kspace_val.comp (α₀.continuous_ofLevel₂ β₀)

/-- The level inverse `(*, h, x) ↦ (e₀, h, x)`. -/
def levelInv (e₀ : E) : C((pointBarCat P β).Level n, (coefBarCat P β).Level n) :=
  ⟨fun F => P.α.toLevel₂ β (e₀, ((ptAct P).ofLevel₂ β F).2.1, ((ptAct P).ofLevel₂ β F).2.2),
    (P.α.continuous_toLevel₂ β).comp (continuous_kk (continuous_const.prodMk
      (continuous_snd.comp (continuous_ofLevel₂_val n _ β))))⟩

/-- The level projection. -/
def levelProj : C((coefBarCat P β).Level n, (pointBarCat P β).Level n) :=
  ⟨(forgetFun P β).levelMap n, (forgetFun P β).continuous_levelMap n⟩

theorem levelProj_levelInv (e₀ : E) (F : (pointBarCat P β).Level n) :
    levelProj n (levelInv n e₀ F) = F := by
  have inj : Function.Injective ((ptAct P).ofLevel₂ β (n := n)) :=
    Function.LeftInverse.injective ((ptAct P).toLevel₂_ofLevel₂ β)
  apply inj
  change (PUnit.unit, (P.α.ofLevel₂ β (P.α.toLevel₂ β _)).2.1, (P.α.ofLevel₂ β (P.α.toLevel₂ β _)).2.2) = _
  rw [P.α.ofLevel₂_toLevel₂]

/-- The homotopy `levelInv ∘ levelProj ≃ id` from a contraction of `E`. -/
def levelHomotopy {e₀ : E} (K : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.const E e₀)) :
    ContinuousMap.Homotopy (ContinuousMap.id ((coefBarCat P β).Level n))
      ((levelInv n e₀).comp (levelProj n)) where
  toFun q := P.α.toLevel₂ β (K (q.1, (P.α.ofLevel₂ β q.2).1), (P.α.ofLevel₂ β q.2).2.1,
    (P.α.ofLevel₂ β q.2).2.2)
  continuous_toFun := by
    have : UCompactlyGeneratedSpace.{u} (I × (coefBarCat P β).Level n) := by
      have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I ((coefBarCat P β).Level n)
      exact uCompactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm _ _).continuous
        (Homeomorph.prodComm _ _).isQuotientMap.eq_coinduced
    have hc := continuous_ofLevel₂_val n P.α β
    refine (P.α.continuous_toLevel₂ β).comp (continuous_kk ?_)
    exact (K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp (hc.comp continuous_snd)))).prodMk
      (continuous_snd.comp (hc.comp continuous_snd))
  map_zero_left F := by
    change P.α.toLevel₂ β (K (0, _), _, _) = F
    rw [K.apply_zero]
    exact P.α.toLevel₂_ofLevel₂ β F
  map_one_left F := by
    change P.α.toLevel₂ β (K (1, _), _, _) = _
    rw [K.apply_one]
    rfl

/-- **Each degree of the forgetful projection is a homotopy equivalence** for contractible `E`. -/
def levelHomotopyEquiv [ContractibleSpace E] :
    ContinuousMap.HomotopyEquiv ((coefBarCat P β).Level n) ((pointBarCat P β).Level n) :=
  let h := id_nullhomotopic E
  { toFun := levelProj n
    invFun := levelInv n h.choose
    left_inv := ⟨(levelHomotopy n h.choose_spec.some).symm⟩
    right_inv := by
      refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
      ext F
      exact (levelProj_levelInv n _ F).symm }

end Level

variable (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} ({1} : Set H))

include hu in
theorem isProper_coefBar : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (coefBar P β) :=
  StableAdams.SimplicialSpaceRealization.BarLatch.isProper_twoSidedBar P.α β hu

include hu in
theorem isProper_pointBar : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (pointBar P β) :=
  StableAdams.SimplicialSpaceRealization.BarLatch.isProper_twoSidedBar (ptAct P) β hu

include hu in
/-- **The realized forgetful projection `|B(E, H, X)| → |B(*, H, X)|` is a weak homotopy
equivalence** for contractible `E`. -/
theorem isWeak_forget [ContractibleSpace E] :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.map (forgetMap P β)) :=
  StableAdams.SimplicialSpaceRealization.isWeak_map_of_levelwise (forgetMap P β)
    (StableAdams.SimplicialSpaceRealization.BarLatch.isCGWHSimplicial_nerve _)
    (StableAdams.SimplicialSpaceRealization.BarLatch.isCGWHSimplicial_nerve _) (isProper_coefBar P β hu)
    (isProper_pointBar P β hu) fun n =>
      StableAdams.SimplicialSpaceRealization.isWeak_of_homotopyEquiv (levelHomotopyEquiv (P := P) (β := β) n.unop.len)

end StableAdams.ArithmeticFractureSquare.DerivedBar
