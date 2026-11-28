module

public import StableAdams.AlgebraicTopology.ModelCategory.LocalizationRightHomotopy
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial row fibration replacement of bisimplicial maps

For a map
`p : E ⟶ Y` of bisimplicial sets (`BisSet = Δᵒᵖ ⥤ SSet`, outer index first, rows `E_q`):

* `rowFact p`: the factorization `E ⟶ E' ⟶ Y` obtained by applying the chosen functorial
  Kan–Quillen (trivial cofibration, fibration) factorization `ProperModelDerivedPullback.sSetFact` objectwise
  (`LocalizationRightHomotopy.functorCategoryFactorization`, Mathlib's functor-category construction); outer
  operators of `E'` are the images of the strictly commuting squares of `p`;
* `rowFact_i_trivialCofibration`, `rowFact_p_fibration`: each `i_q` is a trivial cofibration and
  each `p'_q` a Kan fibration; the base `Y` is unchanged (`rowFact_fac`);
* `rowFact_homotopyCartesian`: if all outer naturality squares of `p` are homotopy cartesian, so
  are those of `p'` (strict map of squares, weak on the upper corners, identity on the base);
* `rowFact_diag_weak`: `diag i` is a weak equivalence (rowwise diagonal invariance).

No Kan hypothesis on rows or fibrancy of the base is used.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

attribute [local instance] KanQuillen.modelCategory

/-- The objectwise functorial factorization on bisimplicial sets. -/
noncomputable def bisFact : FunctorialFactorizationData
    ((trivialCofibrations SSet.{u}).functorCategory SimplexCategoryᵒᵖ)
    ((fibrations SSet.{u}).functorCategory SimplexCategoryᵒᵖ) :=
  LocalizationRightHomotopy.functorCategoryFactorization sSetFact SimplexCategoryᵒᵖ

/-- **The row fibration replacement** of a bisimplicial map. -/
noncomputable def rowFact {E Y : BisSet.{u}} (p : E ⟶ Y) : MapFactorizationData
    ((trivialCofibrations SSet.{u}).functorCategory SimplexCategoryᵒᵖ)
    ((fibrations SSet.{u}).functorCategory SimplexCategoryᵒᵖ) p :=
  bisFact.factorizationData p

variable {E Y : BisSet.{u}} (p : E ⟶ Y)

lemma rowFact_fac : (rowFact p).i ≫ (rowFact p).p = p := (rowFact p).fac

lemma rowFact_i_trivialCofibration (q : SimplexCategoryᵒᵖ) :
    trivialCofibrations SSet.{u} ((rowFact p).i.app q) := (rowFact p).hi q

lemma rowFact_p_fibration (q : SimplexCategoryᵒᵖ) :
    fibrations SSet.{u} ((rowFact p).p.app q) := (rowFact p).hp q

lemma rowFact_p_kan (q : SimplexCategoryᵒᵖ) :
    SSet.modelCategoryQuillen.J.rlp ((rowFact p).p.app q) := by
  rw [← SSet.modelCategoryQuillen.fibrations_eq]
  exact rowFact_p_fibration p q

lemma rowFact_i_weak (q : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence ((rowFact p).i.app q) :=
  (KanQuillen.weakEquivalence_iff _).1
    ((weakEquivalence_iff _).2 (rowFact_i_trivialCofibration p q).2)

/-- The outer naturality square of `p` at `θ : q ⟶ q'`, as a homotopy cartesian condition
(upper corners `E_q → E_{q'}`, base `Y_q → Y_{q'}`). -/
def OuterHC {E Y : BisSet.{u}} (p : E ⟶ Y) {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') : Prop :=
  IsHomotopyCartesian sSetFact (Y.map θ) (p.app q') (p.app q) (E.map θ) (p.naturality θ).symm

lemma app_fac (q : SimplexCategoryᵒᵖ) : (rowFact p).i.app q ≫ (rowFact p).p.app q = p.app q := by
  rw [← NatTrans.comp_app, rowFact_fac]

/-- **Homotopy cartesian outer squares are preserved by the replacement.** -/
theorem rowFact_homotopyCartesian {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') :
    OuterHC p θ ↔ OuterHC (rowFact p).p θ := by
  refine sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (𝟙 _) ((rowFact p).i.app q') (𝟙 _) ((rowFact p).i.app q) (by simp)
    (by rw [Category.comp_id, app_fac]) (by rw [Category.comp_id, app_fac])
    ((rowFact p).i.naturality θ) (SSetW.isWeakEquivalence_id _) (rowFact_i_weak p q')
    (SSetW.isWeakEquivalence_id _) (rowFact_i_weak p q)

/-- **The diagonal of `i` is weak.** -/
theorem rowFact_diag_weak : SSetW.IsWeakEquivalence (diag.map (rowFact p).i) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ (rowFact_i_weak p)

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
