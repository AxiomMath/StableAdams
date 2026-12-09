module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.GroupCompletionSquare
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ContractibleCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.EnrichedFunctorComposition
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group-completion transfer: homwise weakness from the classifying spaces

For a simplicial functor `F : C ⥤ D` (`EnrichedFunctor SSet.{u}`) between simplicial categories
whose `π₀` are groupoids:

* `degFun F q : C_q ⥤ D_q` and its naturality in `q` (`degFun_opF`);
* `nerveMapB F : N(C_•) ⟶ N(D_•)`, `overMapB F y : N(C_• ↓ y) ⟶ N(D_• ↓ F y)`;
* **`weak_of_diag_nerve`**: if `diag N(F_•) : diag N(C_•) → diag N(D_•)` is weak, then `F` is
  homwise weak;
* **`weak_of_nerve_levelwise`**: in particular if every `N(F_q) : N(C_q) → N(D_q)` is weak.

Proof: the group-completion squares of `C` and `D` (`hc_chi`) are homotopy cartesian; `F` maps
the first to the second; the map of homotopy pullbacks is weak (right properness, the corners
`Δ[0]`, the weakly contractible `diag N(C_• ↓ y)` and the classifying spaces), hence so is `F`
on `C(x, y)` (two-out-of-three).
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

attribute [local instance] KanQuillen.modelCategory

variable {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] (F : EnrichedFunctor SSet.{u} C D)

/-- **`F_q : C_q ⥤ D_q`**. -/
def degFun (q : ℕ) : Deg C q ⥤ Deg D q where
  obj X := (F.obj X : D)
  map {X Y} f := (F.map X Y).app (op ⦋q⦌) f
  map_id X := congrArg (fun φ => φ.app (op ⦋q⦌) PUnit.unit) (F.map_id X)
  map_comp {X Y Z} f g := EnrichedFunctorComposition.map_comp_app F X Y Z (op ⦋q⦌) f g

lemma degFun_map (q : ℕ) {X Y : Deg C q} (f : X ⟶ Y) :
    (degFun F q).map f = (F.map X Y).app (op ⦋q⦌) f := rfl

lemma degFun_opF {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    degFun F q ⋙ opF θ = opF θ ⋙ degFun F p := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
  show (opF θ).map ((degFun F q).map f) =
    𝟙 ((degFun F p).obj X) ≫ (degFun F p).map ((opF θ).map f) ≫ 𝟙 ((degFun F p).obj Y)
  erw [Category.id_comp, Category.comp_id]
  exact (NatTrans.naturality_apply (F.map X Y) θ.op f).symm

/-- `N(F_•) : N(C_•) ⟶ N(D_•)`, inner-first. -/
def nerveMapI : nerveI C ⟶ nerveI D where
  app q := nerveMap (degFun F q.unop.len)
  naturality q q' θ := by
    change nerveMap (opF θ.unop ⋙ degFun F q'.unop.len) =
      nerveMap (degFun F q.unop.len ⋙ opF θ.unop)
    rw [degFun_opF]

/-- **`N(F_•) : N(C_•) ⟶ N(D_•)`**. -/
abbrev nerveMapB : nerveB C ⟶ nerveB D := (flipFunctor _ _ _).map (nerveMapI F)

lemma post_degFun_opF (y : C) {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (Over.post (X := toDeg q y) (opF θ) ⋙ Over.post (X := toDeg p y) (degFun F p) :
      Over (toDeg q y) ⥤ Over (toDeg p (F.obj y))) =
    Over.post (X := toDeg q y) (degFun F q) ⋙ Over.post (X := toDeg q (F.obj y)) (opF θ) := by
  refine ovFun_ext ?_ fun Z => ?_
  · change Over.forget _ ⋙ (opF θ ⋙ degFun F p) = Over.forget _ ⋙ (degFun F q ⋙ opF θ)
    rw [degFun_opF]
  · show (degFun F p).map ((opF θ).map Z.hom) =
      𝟙 ((degFun F p).obj Z.left) ≫ (opF θ).map ((degFun F q).map Z.hom)
    erw [Category.id_comp]
    exact (NatTrans.naturality_apply (F.map Z.left (toDeg q y)) θ.op Z.hom)

/-- `N(F_• ↓ y) : N(C_• ↓ y) ⟶ N(D_• ↓ F y)`, inner-first. -/
def overMapI (y : C) : overI C y ⟶ overI D (F.obj y) where
  app q := nerveMap (Over.post (X := toDeg _ y) (degFun F q.unop.len) :
    Over (toDeg _ y) ⥤ Over (toDeg _ (F.obj y)))
  naturality q q' θ := by
    change nerveMap (Over.post (X := toDeg _ y) (opF θ.unop) ⋙
        Over.post (X := toDeg _ y) (degFun F q'.unop.len) :
          Over (toDeg _ y) ⥤ Over (toDeg _ (F.obj y))) =
      nerveMap (Over.post (X := toDeg _ y) (degFun F q.unop.len) ⋙
        Over.post (X := toDeg _ (F.obj y)) (opF θ.unop))
    rw [post_degFun_opF]; rfl

/-- **`N(F_• ↓ y)`**. -/
abbrev overMapB (y : C) : overB C y ⟶ overB D (F.obj y) := (flipFunctor _ _ _).map (overMapI F y)

lemma overMapB_projB (y : C) : overMapB F y ≫ projB D (F.obj y) = projB C y ≫ nerveMapB F := rfl

lemma chi_nat (y x : C) :
    chi y x ≫ diag.map (overMapB F y) = F.map x y ≫ chi (F.obj y) (F.obj x) := by
  have h1 : inclB y (pt0 x) ≫ (overMapB F y).app (op ⦋0⦌) =
      F.map x y ≫ inclB (F.obj y) (pt0 (F.obj x)) := by
    ext q f
    exact (toOv_post (degFun F q.unop.len) _ _).trans
      (toOv_congr (G := degCh (pt0 x) q.unop.len ⋙ degFun F q.unop.len)
        (G' := degCh (pt0 (F.obj x)) q.unop.len) (ComposableArrows.ext₀ rfl)
        (h' := (F.map x y).app q f) HEq.rfl)
  have h2 := ConstantPositiveRunCompletion.vertexChart_nat 0 0 (overMapB F y)
  exact (Category.assoc _ _ _).trans ((congrArg (inclB y (pt0 x) ≫ ·) h2.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ConstantPositiveRunCompletion.vertexChart _ 0 0) h1).trans
      (Category.assoc _ _ _))))

lemma basePt_nat (x : C) : basePt x ≫ diag.map (nerveMapB F) = basePt (F.obj x) := by
  rw [basePt, basePt, Category.assoc, ← ConstantPositiveRunCompletion.vertexChart_nat, ← Category.assoc,
    SSet.const_comp]
  congr 2
  exact ComposableArrows.ext₀ rfl

/-- **Group-completion transfer.** A simplicial functor between simplicial categories whose
`π₀` are groupoids is homwise weak as soon as it induces a weak equivalence of classifying spaces
`diag N(C_•) → diag N(D_•)`. -/
theorem weak_of_diag_nerve (hC : Pi0Gpd C) (hD : Pi0Gpd D)
    (hN : SSetW.IsWeakEquivalence (diag.map (nerveMapB F))) (x y : C) :
    SSetW.IsWeakEquivalence (F.map x y) := by
  have sq1 := hc_chi y hC x
  have sq2 := hc_chi (F.obj y) hD (F.obj x)
  have hB : SSetW.IsWeakEquivalence (diag.map (overMapB F y)) :=
    ContractibleTotalLocalization.weak_of_wcontr _ (wcontr_diag_overB y) (wcontr_diag_overB (F.obj y))
  have wb : diag.map (projB C y) ≫ diag.map (nerveMapB F) =
      diag.map (overMapB F y) ≫ diag.map (projB D (F.obj y)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg diag.map (overMapB_projB F y).symm
  have wa : basePt x ≫ diag.map (nerveMapB F) = 𝟙 _ ≫ basePt (F.obj x) := by
    rw [basePt_nat, Category.id_comp]
  have e := comparison_hPullbackMap sSetFact _ _ _ _ (chi_w y x) _ _ _ _ (chi_w (F.obj y) (F.obj x))
    (𝟙 _) (diag.map (overMapB F y)) (diag.map (nerveMapB F)) (F.map x y) wa wb (pt_ext _ _)
    (chi_nat F y x)
  have : WeakEquivalence (diag.map (overMapB F y)) := (KanQuillen.weakEquivalence_iff _).2 hB
  have : WeakEquivalence (diag.map (nerveMapB F)) := (KanQuillen.weakEquivalence_iff _).2 hN
  have hH := PuncturedCellRetraction.weakEquivalence_hPullbackMap sSetFact _ _ _ _ (𝟙 _) (diag.map (overMapB F y))
    (diag.map (nerveMapB F)) wa wb
  have h1 : weakEquivalences SSet.{u} (comparison sSetFact _ _ _ _ (chi_w y x) ≫
      hPullbackMap sSetFact _ _ _ _ (𝟙 _) (diag.map (overMapB F y)) (diag.map (nerveMapB F))
        wa wb) :=
    (weakEquivalences SSet.{u}).comp_mem _ _ sq1 ((weakEquivalence_iff _).1 hH)
  rw [e] at h1
  rw [← SegalSpectrification.weakEquivalences_iff_sSetW]
  exact (weakEquivalences SSet.{u}).of_postcomp _ _ sq2 h1

/-- **Group-completion transfer, levelwise form**: if every `N(F_q) : N(C_q) → N(D_q)` is weak,
`F` is homwise weak (for `π₀ C`, `π₀ D` groupoids). -/
theorem weak_of_nerve_levelwise (hC : Pi0Gpd C) (hD : Pi0Gpd D)
    (hN : ∀ q : ℕ, SSetW.IsWeakEquivalence (nerveMap (degFun F q))) (x y : C) :
    SSetW.IsWeakEquivalence (F.map x y) :=
  weak_of_diag_nerve F hC hD
    (Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun n => hN n.unop.len) x y

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
