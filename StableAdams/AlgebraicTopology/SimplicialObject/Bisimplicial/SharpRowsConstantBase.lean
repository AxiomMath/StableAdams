module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp rows over a constant outer base (`bisimplicial-sharp-rows-over-constant-base`)

For a bisimplicial set `Z` (outer degree `m`, rows `Z_m = Z.obj m`) with an actual map
`π : Z ⟶ const C` to a simplicial set `C` that is constant in the outer direction:

* `diagπ π : diag Z ⟶ C`, the diagonal map, `(π_n)_n` in degree `n`;
* `rowPb π a`: for `a : A ⟶ C`, the bisimplicial set of rowwise strict pullbacks `Z_m ×_C A`, whose outer operators
  are the actual induced arrows `pullback.map (Z(θ)) 1 1`; `rowFst`, `rowSnd`;
* **`isPullback_diagRowPb`**: the diagonal of the rowwise pullbacks, with `diag(rowFst)` and the diagonal second
  projection, is a strict pullback of `diagπ π` along `a`. In degree `n` it is literally `Z_{n,n} ×_{C_n} A_n`, with
  the same operators. `diagRowPbIso` is the comparison with the chosen pullback;
* `rowPbMap π u`: the rowwise maps `Z_m ×_C A → Z_m ×_C A'` (`sharpMap`) for `u : A ⟶ A'` over `C`;
  `sharpMap_diag_eq`: under `diagRowPbIso`, `sharpMap (diagπ π) a a' u` is `diag(rowPbMap π u)`;
* **`isSharp_diag_of_rows`**: if every row `π_m : Z_m ⟶ C` is sharp (`StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.IsSharp`, the full
  arbitrary base-change quantifier), then `diagπ π` is sharp. The proof uses
  `StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise`.

No outer face is assumed weak or homotopy cartesian, no action is assumed free, and the diagonal is not assumed to
be a Kan fibration. Empty `A`, `A'` are included.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel

universe u

namespace StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows

attribute [local instance] KanQuillen.modelCategory

variable {Z : BisSet.{u}} {C : SSet.{u}} (π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj C)

theorem π_nat {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') : Z.map θ ≫ π.app m' = π.app m :=
  (π.naturality θ).trans (Category.comp_id _)

/-- **The diagonal map** `diag Z ⟶ C`. -/
def diagπ : diag.obj Z ⟶ C where
  app n := (π.app n).app n
  naturality n n' θ := by
    change ((Z.map θ).app n ≫ (Z.obj n').map θ) ≫ (π.app n').app n' = (π.app n).app n ≫ C.map θ
    rw [Category.assoc, (π.app n').naturality θ, ← Category.assoc, ← NatTrans.comp_app, π_nat]
    rfl

/-! ### Rowwise pullbacks -/

variable {A : SSet.{u}} (a : A ⟶ C)

/-- The outer operator of the rowwise pullbacks. -/
def rowPbMapθ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') : pullback (π.app m) a ⟶ pullback (π.app m') a :=
  pullback.map (π.app m) a (π.app m') a (Z.map θ) (𝟙 A) (𝟙 C) ((Category.comp_id _).trans (π_nat π θ).symm) (by simp)

@[reassoc (attr := simp)]
theorem rowPbMapθ_fst {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    rowPbMapθ π a θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Z.map θ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem rowPbMapθ_snd {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    rowPbMapθ π a θ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [rowPbMapθ, pullback.map, pullback.lift_snd, Category.comp_id]

/-- **The rowwise strict pullbacks** `m ↦ Z_m ×_C A`. -/
def rowPb : BisSet.{u} where
  obj m := pullback (π.app m) a
  map θ := rowPbMapθ π a θ
  map_id m := by
    apply pullback.hom_ext
    · rw [rowPbMapθ_fst, Z.map_id, Category.comp_id, Category.id_comp]
    · rw [rowPbMapθ_snd, Category.id_comp]
  map_comp θ θ' := by
    apply pullback.hom_ext
    · rw [rowPbMapθ_fst, Category.assoc, rowPbMapθ_fst, rowPbMapθ_fst_assoc, Z.map_comp]
    · rw [rowPbMapθ_snd, Category.assoc, rowPbMapθ_snd, rowPbMapθ_snd]

/-- The first projections. -/
def rowFst : rowPb π a ⟶ Z where
  app m := pullback.fst (π.app m) a
  naturality m m' θ := by
    exact rowPbMapθ_fst π a θ

/-- The diagonal second projection `diag(Z ×_C A) ⟶ A`. -/
def rowSnd : diag.obj (rowPb π a) ⟶ A where
  app n := (pullback.snd (π.app n) a).app n
  naturality n n' θ := by
    have h1 := (pullback.snd (π.app n') a).naturality θ
    have h2 := NatTrans.congr_app (rowPbMapθ_snd π a θ) n
    rw [NatTrans.comp_app] at h2
    exact (Category.assoc _ _ _).trans ((congrArg (fun f => (rowPbMapθ π a θ).app n ≫ f) h1).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ A.map θ) h2)))

theorem diagRowPb_w : diag.map (rowFst π a) ≫ diagπ π = rowSnd π a ≫ a := by
  ext n : 1
  change (pullback.fst (π.app n) a).app n ≫ (π.app n).app n = (pullback.snd (π.app n) a).app n ≫ a.app n
  rw [← NatTrans.comp_app, pullback.condition, NatTrans.comp_app]

/-- A commuting square of simplicial sets which is a pullback in every degree is a pullback. -/
theorem isPullback_of_app {P X Y W : SSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ W} {g : Y ⟶ W}
    (w : fst ≫ f = snd ≫ g) (h : ∀ n, IsPullback (fst.app n) (snd.app n) (f.app n) (g.app n)) :
    IsPullback fst snd f g :=
  IsPullback.of_isLimit (evaluationJointlyReflectsLimits _ fun n =>
    (isLimitMapConePullbackConeEquiv ((evaluation _ _).obj n) w).symm (h n).isLimit)

/-- **The strict pullback of the diagonal map is the diagonal of the rowwise pullbacks**, with the actual
projections and operators. -/
theorem isPullback_diagRowPb : IsPullback (diag.map (rowFst π a)) (rowSnd π a) (diagπ π) a := by
  refine isPullback_of_app (diagRowPb_w π a) fun n => ?_
  exact (IsPullback.of_hasPullback (π.app n) a).map ((evaluation _ _).obj n)

/-- The comparison with the chosen strict pullback. -/
def diagRowPbIso : diag.obj (rowPb π a) ≅ pullback (diagπ π) a := (isPullback_diagRowPb π a).isoPullback

@[reassoc (attr := simp)]
theorem diagRowPbIso_hom_fst : (diagRowPbIso π a).hom ≫ pullback.fst _ _ = diag.map (rowFst π a) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem diagRowPbIso_hom_snd : (diagRowPbIso π a).hom ≫ pullback.snd _ _ = rowSnd π a :=
  IsPullback.isoPullback_hom_snd _

/-! ### Rowwise base change -/

variable {A' : SSet.{u}} (a' : A' ⟶ C) (u : A ⟶ A') (hu : u ≫ a' = a)

/-- The rowwise strict pullback maps `Z_m ×_C A → Z_m ×_C A'`. -/
def rowPbMap : rowPb π a ⟶ rowPb π a' where
  app m := sharpMap (π.app m) a a' u hu
  naturality m m' θ := by
    change rowPbMapθ π a θ ≫ sharpMap (π.app m') a a' u hu = sharpMap (π.app m) a a' u hu ≫ rowPbMapθ π a' θ
    apply pullback.hom_ext
    · rw [Category.assoc, sharpMap_fst, rowPbMapθ_fst, Category.assoc, rowPbMapθ_fst, sharpMap_fst_assoc]
    · rw [Category.assoc, sharpMap_snd, rowPbMapθ_snd_assoc, Category.assoc, rowPbMapθ_snd, sharpMap_snd]

theorem rowPbMap_rowFst : rowPbMap π a a' u hu ≫ rowFst π a' = rowFst π a := by
  ext m : 1
  exact sharpMap_fst (π.app m) a a' u hu

theorem diag_rowPbMap_rowSnd : diag.map (rowPbMap π a a' u hu) ≫ rowSnd π a' = rowSnd π a ≫ u := by
  ext n : 1
  change (sharpMap (π.app n) a a' u hu).app n ≫ (pullback.snd (π.app n) a').app n = (pullback.snd (π.app n) a).app n ≫ u.app n
  rw [← NatTrans.comp_app, sharpMap_snd, NatTrans.comp_app]

/-- **The sharp map of the diagonal is the diagonal of the rowwise sharp maps.** -/
theorem sharpMap_diag_eq :
    sharpMap (diagπ π) a a' u hu = (diagRowPbIso π a).inv ≫ diag.map (rowPbMap π a a' u hu) ≫ (diagRowPbIso π a').hom := by
  apply pullback.hom_ext
  · rw [sharpMap_fst, Category.assoc, Category.assoc, diagRowPbIso_hom_fst, ← diag.map_comp, rowPbMap_rowFst,
      ← diagRowPbIso_hom_fst, Iso.inv_hom_id_assoc]
  · rw [sharpMap_snd, Category.assoc, Category.assoc, diagRowPbIso_hom_snd, diag_rowPbMap_rowSnd,
      ← diagRowPbIso_hom_snd_assoc, Iso.inv_hom_id_assoc]

/-- **`bisimplicial-sharp-rows-over-constant-base`**: if every row `Z_m ⟶ C` is sharp, the diagonal `diag Z ⟶ C` is
sharp. -/
theorem isSharp_diag_of_rows (h : ∀ m, IsSharp (π.app m)) : IsSharp (diagπ π) := by
  intro A A' a a' u hu hw
  have hrows : ∀ m, SSetW.IsWeakEquivalence ((rowPbMap π a a' u hu).app m) := fun m => h m a a' u hu hw
  have hdiag : SSetW.IsWeakEquivalence (diag.map (rowPbMap π a a' u hu)) :=
    Diagonal.diag_weakEquivalence_of_levelwise _ hrows
  rw [sharpMap_diag_eq π a a' u hu]
  refine (weakEquivalences SSet.{u}).comp_mem _ _ ?_ ((weakEquivalences SSet.{u}).comp_mem _ _ hdiag ?_)
  · exact MorphismProperty.of_isIso _ _
  · exact MorphismProperty.of_isIso _ _

end StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows
