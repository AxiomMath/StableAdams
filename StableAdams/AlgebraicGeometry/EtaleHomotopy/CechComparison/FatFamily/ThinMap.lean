module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Thin maps as fat families, and fat homotopy classes

For a bisimplicial set `Y : SimplicialObject SSet` (horizontal index `q`), let `diag Y` be its
diagonal. The canonical maps `δ_q : Y_q ⊗ Δ[q] ⟶ diag Y`, `(y, s) ↦ s^* y` (horizontal action),
restrict a map `g : diag Y ⊗ L ⟶ E` to a fat family `thinFam g`, compatible along all maps of
`SimplexCategory` (`compatAll_thinFam`) and natural in `Y` (`pull_thinFam`).

* `FatHtpy f f'`: a fat homotopy, i.e. a fully compatible fat family on `L ⊗ Δ[1]` restricting to
  `f` and `f'`;
* `FatCls Y E`: fully compatible fat families on `Δ[0]` modulo (the equivalence relation generated
  by) fat homotopy;
* `thinCls Y E : (toHo (diag Y) ⟶ toHo E) → FatCls Y E` for a Kan complex `E`: the class of the
  restriction of any representative, well defined because maps that agree in `Ho` are
  simplicially homotopic (`toHo_map_eq_iff_homotopy`) and a homotopy restricts to a fat homotopy.

`FatThinBij Y E` is the statement that `thinCls Y E` is bijective: the classical comparison of
the diagonal (equivalently, the thin realization) of a bisimplicial set with its fat realization,
on homotopy classes of maps into a Kan complex. It is not proved here; it is recorded as an exact
interface request.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace Fat

variable (Y : SimplicialObject SSet.{u})

/-- The diagonal of a bisimplicial set. -/
abbrev diag : SSet.{u} := StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj Y

variable {Y} in
lemma diag_map_apply {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (x : (Y.obj n).obj n) :
    (diag Y).map φ x = (Y.obj n').map φ ((Y.map φ).app n x) := rfl

/-- `δ_q ⊗ L : Y_q ⊗ (Δ[q] ⊗ L) ⟶ diag Y ⊗ L`, `(y, s, l) ↦ (s^* y, l)`. -/
def δL (L : SSet.{u}) (q : ℕ) : Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L) ⟶ diag Y ⊗ L where
  app n := TypeCat.ofHom fun x => ((Y.map (stdSimplex.objEquiv x.2.1).op).app n x.1, x.2.2)
  naturality n n' φ := by
    ext ⟨y, s, l⟩
    refine Prod.ext ?_ rfl
    change (Y.map (φ.unop ≫ stdSimplex.objEquiv s).op).app n' ((Y.obj (op ⦋q⦌)).map φ y) =
      (Y.obj n').map φ ((Y.map φ).app n ((Y.map (stdSimplex.objEquiv s).op).app n y))
    rw [op_comp, Functor.map_comp, NatTrans.comp_app]
    change (Y.map φ).app n' ((Y.map (stdSimplex.objEquiv s).op).app n' ((Y.obj (op ⦋q⦌)).map φ y)) = _
    rw [NatTrans.naturality_apply (Y.map (stdSimplex.objEquiv s).op) φ y]
    exact NatTrans.naturality_apply (Y.map φ) φ _

variable {E L : SSet.{u}}

/-- **The restriction of a thin map to a fat family.** -/
def thinFam (g : diag Y ⊗ L ⟶ E) : FatFam Y L E := fun q => δL Y L q ≫ g

variable {Y}

@[reassoc] lemma δL_compat {q' q : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) :
    (Y.map θ.op ▷ (Δ[q'] ⊗ L)) ≫ δL Y L q' =
      (Y.obj (op ⦋q⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ δL Y L q := by
  ext n ⟨y, s, l⟩
  · change (Y.map (stdSimplex.objEquiv s).op).app n ((Y.map θ.op).app n y) =
      (Y.map (stdSimplex.objEquiv s ≫ θ).op).app n y
    rw [op_comp, Functor.map_comp]
    rfl
  · rfl

/-- **Thin maps restrict to fully compatible fat families.** -/
lemma compatAll_thinFam (g : diag Y ⊗ L ⟶ E) : CompatAll (thinFam Y g) := by
  intro p q' q θ _ _
  simp only [thinFam]
  rw [δL_compat_assoc]

/-- The diagonal of a map of bisimplicial sets. -/
abbrev diagMap {Y' : SimplicialObject SSet.{u}} (φ : Y' ⟶ Y) : diag Y' ⟶ diag Y :=
  StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.map φ

@[reassoc] lemma δL_nat {Y' : SimplicialObject SSet.{u}} (φ : Y' ⟶ Y) (q : ℕ) :
    (φ.app (op ⦋q⦌) ▷ (Δ[q] ⊗ L)) ≫ δL Y L q = δL Y' L q ≫ (diagMap φ ▷ L) := by
  ext n ⟨y, s, l⟩
  · change (Y.map (stdSimplex.objEquiv s).op).app n ((φ.app (op ⦋q⦌)).app n y) =
      (φ.app n).app n ((Y'.map (stdSimplex.objEquiv s).op).app n y)
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← φ.naturality]
  · rfl

/-- **Naturality of the restriction.** -/
lemma pull_thinFam {Y' : SimplicialObject SSet.{u}} (φ : Y' ⟶ Y) (g : diag Y ⊗ L ⟶ E) :
    pull φ (thinFam Y g) = thinFam Y' ((diagMap φ ▷ L) ≫ g) := by
  funext q
  simp only [pull, thinFam]
  rw [δL_nat_assoc]

lemma par_thinFam {L' : SSet.{u}} (k : L' ⟶ L) (g : diag Y ⊗ L ⟶ E) :
    par k (thinFam Y g) = thinFam Y ((diag Y ◁ k) ≫ g) := rfl

/-! ### Fat homotopy classes -/

variable [KanComplex E]

open HomotopicalAlgebra in
lemma toHo_map_surjective' (S : SSet.{u}) :
    Function.Surjective (toHo.map : (S ⟶ E) → (toHo.obj S ⟶ toHo.obj E)) := by
  let := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory.{u}
  have : IsFibrant E := (isFibrant_iff _).2 inferInstance
  have : IsCofibrant S := by
    rw [isCofibrant_iff]
    exact SSet.modelCategoryQuillen.cofibration_of_mono _
  have : toHo.{u}.IsLocalization (weakEquivalences SSet.{u}) :=
    (inferInstance : (SSetW.weakEquivalences.{u}).Q.IsLocalization SSetW.weakEquivalences)
  exact map_surjective_of_isLocalization toHo.{u} S E

end Fat

end StableAdams.EtaleHomotopyType
