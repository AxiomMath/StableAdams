module

public import Mathlib.CategoryTheory.Limits.Shapes.End
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplexCategory
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The skeletal coend filtration of a bisimplicial set

For a bisimplicial set
`E : BisSet = Δᵒᵖ ⥤ SSet` (outer simplicial diagram of inner simplicial sets):

* `skelDiag E n : (Δ_{≤n})ᵒᵖ ⥤ Δ_{≤n} ⥤ SSet`, `(j, k) ↦ E_j × Δ[k]`, with all operators between
  the objects `[0], …, [n]`; `skelF E n = F_n E` its coend (Mathlib `coend`);
  `skelFm1 = F_{-1} E = ∅`;
* `skelDiagInf E`, `skelFInf E = F_∞ E`: the unrestricted coend;
* `chart E n j hj : E_j × Δ[j] ⟶ F_n E` (`j ≤ n`): the quotient leg;
* `chart_rel`: the coend relation in inner degree `r`: for `α : [i] ⟶ [j]`, `x ∈ (E_j)_r`,
  `β ∈ Δ[i]_r`, the classes of `(E(α) x, β)` and `(x, α ∘ β)` agree;
* `outerLatch E n`: the outer latching object `L_n E` of the fixed ordinary Reedy convention on
  `Δᵒᵖ` (`ReedyFunctorialFactorization.SimplexReedy.reedyOp`: proper surjections out of `[n]`), with its
  latching map `outerLatchMap`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable (E : BisSet.{u})

/-- The inclusion `Δ_{≤n} ⥤ Δ`. -/
abbrev truncIncl (n : ℕ) : SimplexCategory.Truncated n ⥤ SimplexCategory :=
  SimplexCategory.Truncated.inclusion n

/-- `(j, k) ↦ E_j × Δ[k]` on `Δ_{≤n}`. -/
noncomputable def skelDiag (n : ℕ) :
    (SimplexCategory.Truncated n)ᵒᵖ ⥤ SimplexCategory.Truncated n ⥤ SSet.{u} :=
  ((truncIncl n).op ⋙ E ⋙ curriedTensor SSet.{u}) ⋙
    (Functor.whiskeringLeft _ _ _).obj (truncIncl n ⋙ SSet.stdSimplex)

/-- `(j, k) ↦ E_j × Δ[k]` on all of `Δ`. -/
noncomputable def skelDiagInf : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ SSet.{u} :=
  (E ⋙ curriedTensor SSet.{u}) ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex

lemma skelDiag_obj_obj (n : ℕ) (j k : SimplexCategory.Truncated n) :
    ((skelDiag E n).obj (op j)).obj k = E.obj (op j.obj) ⊗ SSet.stdSimplex.obj k.obj := rfl

/-- **`F_n E`**, the coend of `E_j × Δ[j]` over `0 ≤ j ≤ n`. -/
noncomputable def skelF (n : ℕ) : SSet.{u} := coend (skelDiag E n)

/-- **`F_∞ E`**, the unrestricted coend. -/
noncomputable def skelFInf : SSet.{u} := coend (skelDiagInf E)

/-- **The chart** `E_j × Δ[j] ⟶ F_n E` for `j ≤ n`, the quotient leg. -/
noncomputable def chart (n j : ℕ) (hj : j ≤ n) :
    E.obj (op ⦋j⦌) ⊗ Δ[j] ⟶ skelF E n :=
  coend.ι (skelDiag E n) ⟨⦋j⦌, hj⟩

/-- The unrestricted chart `E_j × Δ[j] ⟶ F_∞ E`. -/
noncomputable def chartInf (j : ℕ) : E.obj (op ⦋j⦌) ⊗ Δ[j] ⟶ skelFInf E :=
  coend.ι (skelDiagInf E) ⦋j⦌

/-- **The coend relation in inner degree `r`**: `(E(α) x, β) ∼ (x, α β)`. -/
theorem chart_rel {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (α : ⦋i⦌ ⟶ ⦋j⦌)
    (r : SimplexCategoryᵒᵖ) (x : (E.obj (op ⦋j⦌)).obj r) (β : Δ[i].obj r) :
    (chart E n i hi).app r ((E.map α.op).app r x, β) =
      (chart E n j hj).app r (x, (SSet.stdSimplex.map α).app r β) := by
  have h := coend.condition (skelDiag E n) (i := ⟨⦋i⦌, hi⟩) (j := ⟨⦋j⦌, hj⟩) (ObjectProperty.homMk α)
  exact congrArg (fun φ => φ.app r (x, β)) h

/-- **The outer latching object `L_n E`** in the fixed Reedy convention on `Δᵒᵖ` (colimit over
the proper surjections out of `[n]`). -/
noncomputable abbrev outerLatch (n : ℕ) : SSet.{u} :=
  ReedyFunctorialFactorization.Reedy.latchF ReedyFunctorialFactorization.SimplexReedy.reedyOp E (op ⦋n⦌)

/-- The outer latching map `L_n E ⟶ E_n`. -/
noncomputable abbrev outerLatchMap (n : ℕ) : outerLatch E n ⟶ E.obj (op ⦋n⦌) :=
  ReedyFunctorialFactorization.Reedy.latchMap ReedyFunctorialFactorization.SimplexReedy.reedyOp E (op ⦋n⦌)

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
