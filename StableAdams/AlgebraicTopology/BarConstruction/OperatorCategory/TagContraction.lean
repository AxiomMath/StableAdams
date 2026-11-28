module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.SimplexPullback
public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.Discrete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tag contraction of a discrete operator category and the last-fibre inclusion

* `discTagContraction`: the tag fibres of a discrete operator category `discCat B` are points.
* `lastPB X τ : X(τ r) → pullback (tproj X) (τHat τ)`, the inclusion of the last fibre into the actual pullback
  of `T_D X → N B` along the base simplex (constant strings with identity operators); `lastPB_fst`: followed by the
  first projection it is the vertex-fibre inclusion `ιF X (τ r)`; `lastPB_weak`: it is a Kan–Quillen weak
  equivalence for every tag-contractible `D`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

open StableAdams.GammaSpaceHomotopyTheory

/-- **The tag contraction of a discrete operator category.** -/
def discTagContraction (B : Type u) [Category.{u} B] : TagContraction (discCat B) where
  c _ _ _ t := t
  tag_c _ _ _ _ := rfl
  res_c _ _ _ _ := rfl
  h g _ := g
  tag_h _ _ := rfl
  res_h _ _ _ _ _ := rfl
  h_zero _ _ _ := rfl
  h_one _ _ _ := rfl

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D) {r : ℕ} (τ : ComposableArrows B r)

/-- **The last-fibre inclusion into the actual pullback** `pullback (tproj X) (τHat τ)`. -/
noncomputable def lastPB : X.X (τ.obj (Fin.last r)) ⟶ pullback (tproj X) (τHat τ) := lastIncl X τ ≫ (pIso X τ).hom

/-- Followed by the first projection, the last-fibre inclusion is the vertex-fibre inclusion at `τ r`. -/
theorem lastPB_fst : lastPB X τ ≫ pullback.fst (tproj X) (τHat τ) = ιF X (τ.obj (Fin.last r)) := by
  rw [lastPB, Category.assoc, pIso_hom_fst]
  ext U y
  refine ComposableArrows.ext (fun _ => rfl) fun _ _ => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **The last-fibre inclusion into the pullback over a base simplex is weak** (tag-contractible `D`). -/
theorem lastPB_weak (T : TagContraction D) : SSetW.IsWeakEquivalence (lastPB X τ) :=
  (lastIncl_weak X τ T).comp (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.SectionedFibrationClassification.OpRec
