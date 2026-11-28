module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Discrete
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Coordinates
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the singular bar of an action

For a continuous right action `α` of `G` on `X`, the `q`-th row of the bisimplicial set
`(p, q) ↦ Sing_q (N_p (X ⋊ G))` is the bar construction of the discrete group `C(Δ^q, G)` acting
pointwise on the set `C(Δ^q, X)` (`rowIso`).  A map of bisimplicial sets which is a rational
homology isomorphism on every row induces one on the diagonal (`quasiIso_diagSSetMap_of_rows`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

open Bar

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem H_eval {T : Type} [TopologicalSpace T] {n : ℕ} (g : Fin n → C(T, G)) (j : Fin (n + 1))
    (t : T) : (Bar.H g j) t = Bar.H (fun i => g i t) j := by
  induction j using Fin.induction with
  | zero => rw [pprod_one', pprod_one']; rfl
  | succ i ih => rw [H_succ, H_succ, ContinuousMap.mul_apply, ih]

theorem pprod_eq_H {n : ℕ} (g : Fin n → G) (j : Fin (n + 1)) :
    ContRightAction.pprod g j = Bar.H g j := rfl

/-! ### Rows of bisimplicial sets -/

/-- The row `p ↦ Z_{p,q}` of a bisimplicial set. -/
abbrev rowSSet (Z : BisimpSet) (q : ℕ) : SSet.{0} := Z ⋙ (evaluation _ _).obj (op ⦋q⦌)

/-- The map of rows induced by a map of bisimplicial sets. -/
abbrev rowSSetMap {Z W : BisimpSet} (f : Z ⟶ W) (q : ℕ) : rowSSet Z q ⟶ rowSSet W q :=
  Functor.whiskerRight f ((evaluation _ _).obj (op ⦋q⦌))

/-- **Diagonal comparison by rows.** -/
theorem quasiIso_diagSSetMap_of_rows {Z W : BisimpSet} (f : Z ⟶ W)
    (h : ∀ q, QuasiIso (SSet.chainComplexMap (rowSSetMap f q) ratCoeff)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) ratCoeff) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIso f)).mp ?_
  exact quasiIso_diag_of_rows _ fun q => h q

/-! ### The rows of an action -/

variable [SequentialSpace G] [T2Space G] {X : Type} [TopologicalSpace X]
  (α : ContRightAction X G) (hact : Continuous fun p : X × G => α.act p.1 p.2)

/-- The pointwise action of `C(Δ^q, G)` on `C(Δ^q, X)`. -/
def rowAction (q : ℕ) : RightAction C(Simp q, X) C(Simp q, G) where
  act x γ := ⟨fun t => α.act (x t) (γ t), hact.comp (x.continuous.prodMk γ.continuous)⟩
  act_one x := by ext t; exact α.act_one _
  act_mul x γ γ' := by ext t; exact α.act_mul _ _ _

/-- The coordinates of a `q`-simplex of the `p`-th level. -/
def rowCoords (q p : ℕ) (e : (TopCat.toSSet.obj (α.actionCat.internalNerve.obj (op ⦋p⦌))) _⦋q⦌) :
    C(Simp q, X) × (Fin p → C(Simp q, G)) :=
  (⟨fun t => (α.ofLevel (TopCat.toSSetObjEquivSet _ _ e t)).1,
      (ContArrowCat.continuous_obj (A := α.actionCat) 0).comp
        (TopCat.toSSetObjEquivSet _ _ e).continuous⟩,
    fun i => ⟨fun t => (α.ofLevel (TopCat.toSSetObjEquivSet _ _ e t)).2 i,
      (continuous_apply i).comp (continuous_snd.comp (continuous_kspace_val.comp
        (α.continuous_ofLevel.comp (TopCat.toSSetObjEquivSet _ _ e).continuous)))⟩)

/-- The `q`-simplex of the `p`-th level with given coordinates. -/
def rowMk (q p : ℕ) (c : C(Simp q, X) × (Fin p → C(Simp q, G))) :
    (TopCat.toSSet.obj (α.actionCat.internalNerve.obj (op ⦋p⦌))) _⦋q⦌ :=
  (TopCat.toSSetObjEquivSet _ _).symm ⟨fun t => α.toLevel (c.1 t, fun i => c.2 i t),
    α.continuous_toLevel.comp
      ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Simp q) (X × (Fin p → G)) _).1
        (c.1.continuous.prodMk (continuous_pi fun i => (c.2 i).continuous)))⟩

theorem rowCoords_rowMk (q p : ℕ) (c : C(Simp q, X) × (Fin p → C(Simp q, G))) :
    rowCoords α q p (rowMk α q p c) = c := by
  have h : ∀ t, (TopCat.toSSetObjEquivSet (α.actionCat.internalNerve.obj (op ⦋p⦌)) (op ⦋q⦌)
      (rowMk α q p c) t : α.actionCat.Level p) = α.toLevel (c.1 t, fun i => c.2 i t) := fun t => by
    rw [rowMk, Equiv.apply_symm_apply]
    rfl
  refine Prod.ext ?_ (funext fun i => ?_)
  · ext t
    change (α.ofLevel (TopCat.toSSetObjEquivSet _ _ (rowMk α q p c) t)).1 = _
    rw [h, α.ofLevel_toLevel]
  · ext t
    change (α.ofLevel (TopCat.toSSetObjEquivSet _ _ (rowMk α q p c) t)).2 i = _
    rw [h, α.ofLevel_toLevel]

theorem rowMk_rowCoords (q p : ℕ)
    (e : (TopCat.toSSet.obj (α.actionCat.internalNerve.obj (op ⦋p⦌))) _⦋q⦌) :
    rowMk α q p (rowCoords α q p e) = e := by
  apply (TopCat.toSSetObjEquivSet (α.actionCat.internalNerve.obj (op ⦋p⦌)) (op ⦋q⦌)).injective
  rw [rowMk, Equiv.apply_symm_apply]
  ext t
  exact α.toLevel_ofLevel (TopCat.toSSetObjEquivSet _ _ e t : α.actionCat.Level p)

theorem rowCoords_map (q : ℕ) {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌)
    (e : (TopCat.toSSet.obj (α.actionCat.internalNerve.obj (op ⦋p⦌))) _⦋q⦌) :
    rowCoords α q p' (((α.actionCat.singBisimplicial).map θ.op).app (op ⦋q⦌) e) =
      barMap (rowAction α hact q) θ (rowCoords α q p e) := by
  let F : Simp q → α.actionCat.Level p := fun t =>
    (TopCat.toSSetObjEquivSet (α.actionCat.internalNerve.obj (op ⦋p⦌)) (op ⦋q⦌) e t)
  refine Prod.ext ?_ (funext fun i => ?_)
  · ext t
    change (α.ofLevel (α.actionCat.levelMap θ (F t))).1 =
      α.act (α.ofLevel (F t)).1 ((Bar.H (rowCoords α q p e).2 (θ.toOrderHom 0)) t)
    rw [ActionLevel.fst_ofLevel_levelMap, H_eval]
    rfl
  · ext t
    change (α.ofLevel (α.actionCat.levelMap θ (F t))).2 i =
      ((Bar.H (rowCoords α q p e).2 (θ.toOrderHom i.castSucc))⁻¹ *
        Bar.H (rowCoords α q p e).2 (θ.toOrderHom i.succ)) t
    rw [ActionLevel.ofLevel_levelMap, ContinuousMap.mul_apply, ContinuousMap.inv_apply, H_eval,
      H_eval]
    rfl

/-- **The rows of `B(G, X)`**: the `q`-th row is the bar construction of `C(Δ^q, G)` acting on
`C(Δ^q, X)`. -/
def actionRowIso (q : ℕ) :
    rowSSet α.actionCat.singBisimplicial q ≅ barSet (rowAction α hact q) :=
  NatIso.ofComponents
    (fun p => {
      hom := ↾rowCoords α q p.unop.len
      inv := ↾rowMk α q p.unop.len
      hom_inv_id := by
        refine ConcreteCategory.hom_ext _ _ fun e => ?_
        exact rowMk_rowCoords α q _ e
      inv_hom_id := by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        exact rowCoords_rowMk α q _ c })
    (fun {p p'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun e => ?_
      exact rowCoords_map α hact q θ.unop e)

theorem actionRowIso_hom_app {q p : ℕ}
    (e : (TopCat.toSSet.obj (α.actionCat.internalNerve.obj (op ⦋p⦌))) _⦋q⦌) :
    (actionRowIso α hact q).hom.app (op ⦋p⦌) e = rowCoords α q p e := rfl

end StableAdams.ConnectiveComplexKTheory
