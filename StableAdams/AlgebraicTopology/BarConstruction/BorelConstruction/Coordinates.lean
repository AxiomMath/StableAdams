module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.NerveLevels
public import Mathlib.Analysis.Convex.StdSimplex
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinates on the singular bar of an action and its projection to `B_sing G`

For a continuous right action `α` of a group `G` on `X`, the singular nerve `B(G, X)` of the action
category maps to `B_sing G` by the functor forgetting the objects (`actionProj`, `bundleProj`).  An
`m`-simplex `e` of `B(G, X)` is determined by its first-vertex path `x₀ e : Δᵐ → X` and its image
`bundleProj e` in `B_sing G` (`mkE`, `x0_mkE`, `bundleProj_mkE`, `action_ext`), and the simplicial
operators act on the first-vertex path by `x₀(θ^* e)(t) = x₀ e (θ_* t) · H_{θ 0}(θ_* t)` (`x0_map`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]
variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)

/-- The topological standard `m`-simplex of the pinned singular set. -/
abbrev Simp (m : ℕ) : Type := stdSimplex ℝ (Fin (m + 1))

/-- Mathlib's structure model of the standard simplex is homeomorphic to `Simp m`. -/
def simpHomeo (m : ℕ) : Convexity.StdSimplex ℝ (Fin (m + 1)) ≃ₜ Simp m where
  toFun w := ⟨w.weights, fun i => w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i => by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    exact continuous_subtype_val.congr fun x => by ext; simp

theorem simpHomeo_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (w : Convexity.StdSimplex ℝ (Fin (m' + 1))) :
    simpHomeo m (Convexity.StdSimplex.map θ w) = stdSimplex.map θ (simpHomeo m' w) := by
  classical
  ext y
  change (Convexity.StdSimplex.map θ w).weights y = (stdSimplex.map θ (simpHomeo m' w) : _ → ℝ) y
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, ← Finset.sum_eq_of_subset (s₁ := {x | θ x = y}) (by simp)
      _ (fun x _ hx => Finsupp.single_eq_of_ne' (by simpa using hx))]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain rfl : θ x = y := by simpa using hx
  rw [Finsupp.single_eq_same]
  rfl

theorem simpHomeo_symm_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (t : Simp m') :
    Convexity.StdSimplex.map θ ((simpHomeo m').symm t) = (simpHomeo m).symm (stdSimplex.map θ t) := by
  rw [Homeomorph.eq_symm_apply, simpHomeo_map, Homeomorph.apply_symm_apply]

/-- The functor `X ⋊ G ⥤ * ⋊ G` forgetting the objects. -/
def actionProj : ContArrowFunctor α.actionCat (barCat G) where
  obMap _ := PUnit.unit
  morMap p := show PUnit × G from (PUnit.unit, (show X × G from p).2)
  continuous_obMap := continuous_const
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (X × G)) (PUnit.{1} × G) _).1
      (continuous_const.prodMk (continuous_snd.comp continuous_kspace_val))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The projection `B(G, X) ⟶ B_sing G`. -/
abbrev bundleProj : α.actionCat.singNerve ⟶ singBar G := (actionProj α).singNerveMap

/-- Simplices of a singular nerve as continuous maps into the nerve level. -/
def sEquiv (A : ContArrowCat.{0}) (m : ℕ) : A.singNerve _⦋m⦌ ≃ C(Simp m, A.Level m) :=
  (TopCat.toSSetObjEquiv (A.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)).trans
    ((simpHomeo m).continuousMapCongr (Homeomorph.refl _))

theorem sEquiv_map (A : ContArrowCat.{0}) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (e : A.singNerve _⦋m⦌)
    (t : Simp m') :
    sEquiv A m' (A.singNerve.map θ.op e) t = A.levelMap θ (sEquiv A m e (stdSimplex.map θ t)) :=
  congrArg (fun s => A.levelMap θ
    (TopCat.toSSetObjEquiv (A.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌) e s)) (simpHomeo_symm_map θ t)

theorem sEquiv_singNerveMap {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) {m : ℕ}
    (e : A.singNerve _⦋m⦌) (t : Simp m) :
    sEquiv B m (Φ.singNerveMap.app _ e) t = Φ.levelMap m (sEquiv A m e t) :=
  rfl

variable {α}

/-- The first-vertex path of a simplex of `B(G, X)`. -/
def x0 {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) : C(Simp m, X) :=
  ⟨fun t => (α.ofLevel (sEquiv α.actionCat m e t)).1,
    (ContArrowCat.continuous_obj (A := α.actionCat) 0).comp (sEquiv α.actionCat m e).continuous⟩

variable (G) in
/-- The labels of a simplex of `B_sing G`. -/
def labs {m : ℕ} (b : singBar G _⦋m⦌) (t : Simp m) : Fin m → G :=
  ((pointAction G).ofLevel (sEquiv (barCat G) m b t)).2

theorem continuous_labs {m : ℕ} (b : singBar G _⦋m⦌) : Continuous (labs G b) :=
  continuous_snd.comp (continuous_kspace_val.comp
    ((pointAction G).continuous_ofLevel.comp (sEquiv (barCat G) m b).continuous))

theorem labs_bundleProj {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m) :
    labs G ((bundleProj α).app _ e) t = (α.ofLevel (sEquiv α.actionCat m e t)).2 :=
  rfl

/-- The simplex of `B(G, X)` with first-vertex path `x` over the simplex `b` of `B_sing G`. -/
def mkE {m : ℕ} (x : C(Simp m, X)) (b : singBar G _⦋m⦌) : α.actionCat.singNerve _⦋m⦌ :=
  (sEquiv α.actionCat m).symm ⟨fun t => α.toLevel (x t, labs G b t), by
    refine α.continuous_toLevel.comp ?_
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Simp m) (X × (Fin m → G)) _).1
      (x.continuous.prodMk (continuous_labs b))⟩

theorem sEquiv_mkE {m : ℕ} (x : C(Simp m, X)) (b : singBar G _⦋m⦌) (t : Simp m) :
    sEquiv α.actionCat m (mkE x b) t = α.toLevel (x t, labs G b t) := by
  rw [mkE, Equiv.apply_symm_apply]
  rfl

theorem x0_mkE {m : ℕ} (x : C(Simp m, X)) (b : singBar G _⦋m⦌) : x0 (mkE (α := α) x b) = x := by
  ext t
  change (α.ofLevel (sEquiv α.actionCat m (mkE x b) t)).1 = _
  rw [sEquiv_mkE, α.ofLevel_toLevel]

theorem barLevel_eq_of_labs {m : ℕ} {F F' : (barCat G).Level m}
    (h : ((pointAction G).ofLevel F).2 = ((pointAction G).ofLevel F').2) : F = F' := by
  rw [← (pointAction G).toLevel_ofLevel F, ← (pointAction G).toLevel_ofLevel F']
  congr 1
  exact Prod.ext rfl h

theorem bar_ext {m : ℕ} {b b' : singBar G _⦋m⦌} (h : ∀ t, labs G b t = labs G b' t) : b = b' :=
  (sEquiv (barCat G) m).injective (ContinuousMap.ext fun t => barLevel_eq_of_labs (h t))

theorem bundleProj_mkE {m : ℕ} (x : C(Simp m, X)) (b : singBar G _⦋m⦌) :
    (bundleProj α).app _ (mkE (α := α) x b) = b := by
  refine bar_ext fun t => ?_
  rw [labs_bundleProj, sEquiv_mkE, α.ofLevel_toLevel]

theorem actionLevel_eq {m : ℕ} {F F' : α.actionCat.Level m} (h : α.ofLevel F = α.ofLevel F') :
    F = F' := by
  rw [← α.toLevel_ofLevel F, ← α.toLevel_ofLevel F', h]

theorem action_ext {m : ℕ} {e e' : α.actionCat.singNerve _⦋m⦌} (h₁ : x0 e = x0 e')
    (h₂ : (bundleProj α).app _ e = (bundleProj α).app _ e') : e = e' := by
  refine (sEquiv α.actionCat m).injective (ContinuousMap.ext fun t => actionLevel_eq ?_)
  refine Prod.ext (congrFun (congrArg DFunLike.coe h₁) t) ?_
  have := congrArg (fun b => labs G b t) h₂
  simpa only [labs_bundleProj] using this

/-- **The first vertex of `θ^* e`.** -/
theorem x0_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m') :
    x0 (α.actionCat.singNerve.map θ.op e) t =
      α.act (x0 e (stdSimplex.map θ t))
        (ActionLevel.H (labs G ((bundleProj α).app _ e) (stdSimplex.map θ t)) (θ.toOrderHom 0)) := by
  change (α.ofLevel (sEquiv α.actionCat m' (α.actionCat.singNerve.map θ.op e) t)).1 = _
  rw [sEquiv_map, ActionLevel.fst_ofLevel_levelMap]
  rfl

/-- **The labels of `θ^* b`**, in terms of partial products. -/
theorem pprod_labs_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (b : singBar G _⦋m⦌) (t : Simp m')
    (k : Fin (m' + 1)) :
    ActionLevel.H (labs G ((singBar G).map θ.op b) t) k =
      (ActionLevel.H (labs G b (stdSimplex.map θ t)) (θ.toOrderHom 0))⁻¹ *
        ActionLevel.H (labs G b (stdSimplex.map θ t)) (θ.toOrderHom k) :=
  (congrArg (fun F => ActionLevel.H ((pointAction G).ofLevel F).2 k)
    (sEquiv_map (barCat G) θ b t)).trans (ActionLevel.pprod_levelMap (pointAction G) θ _ k)

end StableAdams.ConnectiveComplexKTheory
