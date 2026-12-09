module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Coordinates
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into the singular bar of an action from families of partial products

Let `K` be a simplicial set.  A *partial-product datum* `D : PData G K` assigns to every
`m`-simplex `k` of `K` a continuous family `t ↦ (P₀(t), …, P_m(t))` of elements of `G`,
natural in the sense that `P_{θ^* k}(t)_j = P_k(θ_* t)_{θ j}`.  It defines a simplicial map
`D.baseMap : K ⟶ B_sing G` (labels `Pᵢ⁻¹ Pᵢ₊₁`) and, for a continuous right action `α` of `G`
on `X`, a simplicial map `D.phi α : K ⊗ Sing X ⟶ B(G, X)` over it, `(k, y) ↦ (t ↦ y(t) · P₀(t))`.
The cell trivializations of `B(G, X) ⟶ B_sing G` and the homotopies between them are all of this
form.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- A natural continuous family of partial products on the simplices of `K`. -/
structure PData (K : SSet.{0}) where
  /-- The partial products. -/
  P : ∀ {m : ℕ}, K _⦋m⦌ → Simp m → Fin (m + 1) → G
  cont : ∀ {m : ℕ} (k : K _⦋m⦌), Continuous (P k)
  nat : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (k : K _⦋m⦌) (t : Simp m') (j : Fin (m' + 1)),
    P (K.map θ.op k) t j = P k (stdSimplex.map θ t) (θ.toOrderHom j)

variable {G} {K : SSet.{0}} (D : PData G K)

namespace PData

/-- The labels `Pᵢ⁻¹ Pᵢ₊₁`. -/
def lab {m : ℕ} (k : K _⦋m⦌) (t : Simp m) : Fin m → G :=
  fun i => (D.P k t i.castSucc)⁻¹ * D.P k t i.succ

theorem continuous_lab {m : ℕ} (k : K _⦋m⦌) : Continuous (D.lab k) :=
  continuous_pi fun i => ((continuous_apply _).comp (D.cont k)).inv.mul
    ((continuous_apply _).comp (D.cont k))

theorem pprod_lab {m : ℕ} (k : K _⦋m⦌) (t : Simp m) (j : Fin (m + 1)) :
    ActionLevel.H (D.lab k t) j = (D.P k t 0)⁻¹ * D.P k t j :=
  ActionLevel.pprod_telescope (D.P k t) j

/-- The simplex of `B_sing G` with labels `D.lab k`. -/
def base {m : ℕ} (k : K _⦋m⦌) : singBar G _⦋m⦌ :=
  (sEquiv (barCat G) m).symm ⟨fun t => (pointAction G).toLevel (PUnit.unit, D.lab k t),
    (pointAction G).continuous_toLevel.comp
      ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Simp m) (PUnit.{1} × (Fin m → G)) _).1
        (continuous_const.prodMk (D.continuous_lab k)))⟩

theorem labs_base {m : ℕ} (k : K _⦋m⦌) (t : Simp m) : labs G (D.base k) t = D.lab k t := by
  change ((pointAction G).ofLevel (sEquiv (barCat G) m (D.base k) t)).2 = _
  rw [base, Equiv.apply_symm_apply]
  change ((pointAction G).ofLevel ((pointAction G).toLevel (PUnit.unit, D.lab k t))).2 = _
  rw [(pointAction G).ofLevel_toLevel]

theorem labels_eq_of_pprod {m : ℕ} {g g' : Fin m → G}
    (h : ∀ j, ActionLevel.H g j = ActionLevel.H g' j) : g = g' := by
  funext i
  have h1 := h i.succ
  have h0 := h i.castSucc
  change ContRightAction.pprod g i.succ = ContRightAction.pprod g' i.succ at h1
  rw [ContRightAction.pprod_succ, ContRightAction.pprod_succ] at h1
  change ContRightAction.pprod g i.castSucc = ContRightAction.pprod g' i.castSucc at h0
  rw [h0] at h1
  exact mul_left_cancel h1

theorem base_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (k : K _⦋m⦌) :
    (singBar G).map θ.op (D.base k) = D.base (K.map θ.op k) := by
  refine bar_ext fun t => labels_eq_of_pprod fun j => ?_
  rw [pprod_labs_map, labs_base, labs_base, pprod_lab, pprod_lab, pprod_lab, D.nat, D.nat]
  group

/-- The simplicial map `K ⟶ B_sing G` of the labels. -/
def baseMap : K ⟶ singBar G where
  app m := ↾fun k => D.base (m := m.unop.len) k
  naturality {m m'} θ := by
    ext k
    exact (D.base_map θ.unop k).symm

theorem baseMap_app {m : ℕ} (k : K _⦋m⦌) : D.baseMap.app (op ⦋m⦌) k = D.base k := rfl

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

/-- Singular simplices of `X` as continuous maps. -/
abbrev singEquiv (X : Type) [TopologicalSpace X] (m : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ ≃ C(Simp m, X) :=
  TopCat.toSSetObjEquivSet (TopCat.of X) (op ⦋m⦌)

include hact in
theorem continuous_act_comp {T : Type} [TopologicalSpace T] {x : T → X} {g : T → G}
    (hx : Continuous x) (hg : Continuous g) : Continuous fun t => α.act (x t) (g t) :=
  hact.comp (hx.prodMk hg)

/-- The first-vertex path `t ↦ y(t) · P₀(t)`. -/
def phiPath {m : ℕ} (k : K _⦋m⦌) (y : C(Simp m, X)) : C(Simp m, X) :=
  ⟨fun t => α.act (y t) (D.P k t 0),
    continuous_act_comp α hact y.continuous ((continuous_apply 0).comp (D.cont k))⟩

/-- The simplex `(k, y) ↦ (t ↦ y(t) · P₀(t))` of `B(G, X)` over `D.base k`. -/
def phiSimplex {m : ℕ} (k : K _⦋m⦌) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    α.actionCat.singNerve _⦋m⦌ :=
  mkE (D.phiPath α hact k (singEquiv X m y)) (D.base k)

theorem phiSimplex_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (k : K _⦋m⦌)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    α.actionCat.singNerve.map θ.op (D.phiSimplex α hact k y) =
      D.phiSimplex α hact (K.map θ.op k) ((TopCat.toSSet.obj (TopCat.of X)).map θ.op y) := by
  refine action_ext ?_ ?_
  · ext t
    rw [x0_map, phiSimplex, phiSimplex, x0_mkE, x0_mkE, bundleProj_mkE, labs_base, pprod_lab]
    change α.act (α.act _ _) _ = α.act _ _
    rw [← α.act_mul, D.nat]
    congr 1
    · exact (TopCat.toSSetObjEquivSet_naturality_apply θ y t).symm
    group
  · change (bundleProj α).app _ (α.actionCat.singNerve.map θ.op (D.phiSimplex α hact k y)) = _
    rw [NatTrans.naturality_apply, phiSimplex, phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact D.base_map θ k

/-- The simplicial map `K ⊗ Sing X ⟶ B(G, X)`. -/
def phi : K ⊗ TopCat.toSSet.obj (TopCat.of X) ⟶ α.actionCat.singNerve where
  app m := ↾fun p => D.phiSimplex α hact (m := m.unop.len) p.1 p.2
  naturality {m m'} θ := by
    ext p
    exact (D.phiSimplex_map α hact θ.unop p.1 p.2).symm

theorem phi_app {m : ℕ} (k : K _⦋m⦌) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (D.phi α hact).app (op ⦋m⦌) (k, y) = D.phiSimplex α hact k y := rfl

theorem phi_bundleProj : D.phi α hact ≫ bundleProj α = fst _ _ ≫ D.baseMap := by
  ext m ⟨k, y⟩
  change (bundleProj α).app _ (D.phiSimplex α hact (m := m.unop.len) k y) = D.base k
  rw [phiSimplex, bundleProj_mkE]

theorem x0_phiSimplex {m : ℕ} (k : K _⦋m⦌) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (t : Simp m) : x0 (D.phiSimplex α hact k y) t = α.act (singEquiv X m y t) (D.P k t 0) := by
  rw [phiSimplex, x0_mkE]
  rfl

end PData

end StableAdams.ConnectiveComplexKTheory
