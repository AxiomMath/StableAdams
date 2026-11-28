module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.AlgebraicTopology.SimplicialSet.FreeCovering
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite covering of a singular bar by a two-sided bar

Let `H` be a sequential Hausdorff topological group, `W` a finite discrete group and
`π : H →* W` a locally constant homomorphism. `H` acts on the right of `W` by `w · h = w π(h)`;
the singular nerve `E` of this action category (the two-sided bar `B(W, H, *)`) maps to the
singular bar `singBar H` by forgetting the `W`-coordinate, and `W` acts on `E` by left translation
of that coordinate. This is a free simplicial `W`-covering in the sense of
`StableAdams.FreeSimplicialCovering.SimplicialCovering`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification TopologicalSpace Opposite

namespace StableAdams.ConnectiveComplexKTheory

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H]
variable {W : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]

/-- `H` acting on the right of `W` through `π`. -/
def quotAction (π : H →* W) (hπ : Continuous π) : ContRightAction W H where
  act w h := w * π h
  act_one w := by simp
  act_mul w g h := by simp [mul_assoc]
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} W).compactly_generated
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction H).continuous_mul
  continuous_act := by
    have : Continuous fun p : W × H => p.1 * π p.2 :=
      continuous_fst.mul (hπ.comp continuous_snd)
    exact this.comp continuous_kspace_val

variable (π : H →* W) (hπ : Continuous π)

/-- The action category `W ⋊ H`, whose singular nerve is the two-sided bar `B(W, H, *)`. -/
abbrev quotCat : ContArrowCat.{0} := (quotAction π hπ).actionCat

/-- The projection `W ⋊ H → * ⋊ H` forgetting the `W`-coordinate. -/
def quotProj : ContArrowFunctor (quotCat π hπ) (barCat H) where
  obMap _ := PUnit.unit
  morMap p := show PUnit × H from (PUnit.unit, (show W × H from p).2)
  continuous_obMap := continuous_const
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (W × H)) (PUnit.{1} × H) _).1
      (continuous_const.prodMk (continuous_snd.comp continuous_kspace_val))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- Left translation of the `W`-coordinate by `σ`. -/
def quotTrans (σ : W) : ContArrowFunctor (quotCat π hπ) (quotCat π hπ) where
  obMap w := show W from σ * (show W from w)
  morMap p := show W × H from (σ * (show W × H from p).1, (show W × H from p).2)
  continuous_obMap := (continuous_of_discreteTopology : Continuous fun w : W => σ * w)
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (W × H)) (W × H) _).1
      ((continuous_const.mul (continuous_fst.comp continuous_kspace_val)).prodMk
        (continuous_snd.comp continuous_kspace_val))
  src_morMap _ := rfl
  tgt_morMap p := by
    change σ * (show W × H from p).1 * π (show W × H from p).2 =
      σ * ((show W × H from p).1 * π (show W × H from p).2)
    rw [mul_assoc]
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem contArrowFunctor_ext {A B : ContArrowCat.{0}} {F G : ContArrowFunctor A B}
    (h₁ : F.obMap = G.obMap) (h₂ : F.morMap = G.morMap) : F = G := by
  cases F; cases G
  simp only at h₁ h₂
  subst h₁ h₂
  rfl

theorem quotTrans_one : quotTrans π hπ 1 = ContArrowFunctor.id _ :=
  contArrowFunctor_ext (funext fun w => one_mul (show W from w)) (funext fun p => by
    change (show W × H from ((1 : W) * (show W × H from p).1, (show W × H from p).2)) = p
    rw [one_mul]; rfl)

theorem quotTrans_mul (σ τ : W) :
    quotTrans π hπ (σ * τ) = (quotTrans π hπ τ).comp (quotTrans π hπ σ) :=
  contArrowFunctor_ext (funext fun w => mul_assoc σ τ (show W from w)) (funext fun p => by
    change (show W × H from (σ * τ * (show W × H from p).1, (show W × H from p).2)) =
      (show W × H from (σ * (τ * (show W × H from p).1), (show W × H from p).2))
    rw [mul_assoc])

theorem quotTrans_proj (σ : W) :
    (quotTrans π hπ σ).comp (quotProj π hπ) = quotProj π hπ :=
  contArrowFunctor_ext rfl (funext fun _ => rfl)

/-! ### Level coordinates under the functors -/

theorem ofLevel_quotTrans_levelMap (σ : W) {n : ℕ} (F : (quotCat π hπ).Level n) :
    (quotAction π hπ).ofLevel ((quotTrans π hπ σ).levelMap n F) =
      (σ * ((quotAction π hπ).ofLevel F).1, ((quotAction π hπ).ofLevel F).2) := rfl

theorem ofLevel_quotProj_levelMap {n : ℕ} (F : (quotCat π hπ).Level n) :
    (pointAction H).ofLevel ((quotProj π hπ).levelMap n F) =
      (PUnit.unit, ((quotAction π hπ).ofLevel F).2) := rfl

/-! ### The simplicial `W`-set -/

/-- The translation by `σ` on the simplices of the two-sided bar. -/
def quotTransApp (σ : W) (Δ : SimplexCategoryᵒᵖ) :
    (quotCat π hπ).singNerve.obj Δ ⟶ (quotCat π hπ).singNerve.obj Δ :=
  (quotTrans π hπ σ).singNerveMap.app Δ

/-- The simplicial `W`-set of the two-sided bar. -/
def quotSimplicial : SimplicialObject (Action (Type) W) where
  obj Δ :=
    { V := (quotCat π hπ).singNerve.obj Δ
      ρ :=
        { toFun := fun σ => .of (quotTransApp π hπ σ Δ)
          map_one' := by
            refine End.ext ?_
            change (quotTrans π hπ 1).singNerveMap.app Δ = 𝟙 _
            rw [quotTrans_one, ContArrowFunctor.singNerveMap_id]; rfl
          map_mul' := fun σ τ => by
            refine End.ext ?_
            change (quotTrans π hπ (σ * τ)).singNerveMap.app Δ =
              (quotTrans π hπ τ).singNerveMap.app Δ ≫ (quotTrans π hπ σ).singNerveMap.app Δ
            rw [quotTrans_mul, ContArrowFunctor.singNerveMap_comp]; rfl } }
  map {Δ Δ'} f :=
    { hom := (quotCat π hπ).singNerve.map f
      comm := fun σ => ((quotTrans π hπ σ).singNerveMap.naturality f).symm }
  map_id Δ := by
    apply Action.Hom.ext
    exact (quotCat π hπ).singNerve.map_id Δ
  map_comp f g := by
    apply Action.Hom.ext
    exact (quotCat π hπ).singNerve.map_comp f g

/-- The covering projection `B(W, H, *) → singBar H`. -/
def quotCovMap : quotSimplicial π hπ ⋙ Action.forget (Type) W ⟶ singBar H where
  app Δ := (quotProj π hπ).singNerveMap.app Δ
  naturality _ _ f := (quotProj π hπ).singNerveMap.naturality f

/-! ### The covering axioms -/

/-- The domain of singular simplices in degree `Δ`. -/
abbrev SimpDom (Δ : SimplexCategoryᵒᵖ) := stdSimplex ℝ (Fin (Δ.unop.len + 1))

instance (Δ : SimplexCategoryᵒᵖ) : PreconnectedSpace (SimpDom Δ) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected

instance (Δ : SimplexCategoryᵒᵖ) : Nonempty (SimpDom Δ) :=
  ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

/-- Singular simplices of the two-sided bar as continuous maps. -/
abbrev quotEval (Δ : SimplexCategoryᵒᵖ) :=
  TopCat.toSSetObjEquivSet ((quotCat π hπ).internalNerve.obj Δ) Δ

/-- Singular simplices of the bar as continuous maps. -/
abbrev barEval (Δ : SimplexCategoryᵒᵖ) :=
  TopCat.toSSetObjEquivSet ((barCat H).internalNerve.obj Δ) Δ

theorem quotEval_trans (σ : W) {Δ : SimplexCategoryᵒᵖ} (x : (quotCat π hπ).singNerve.obj Δ)
    (t : SimpDom Δ) :
    quotEval π hπ Δ (quotTransApp π hπ σ Δ x) t =
      (quotTrans π hπ σ).levelMap _ (quotEval π hπ Δ x t) := rfl

theorem barEval_proj {Δ : SimplexCategoryᵒᵖ} (x : (quotCat π hπ).singNerve.obj Δ)
    (t : SimpDom Δ) :
    barEval Δ ((quotCovMap π hπ).app Δ x) t =
      (quotProj π hπ).levelMap _ (quotEval π hπ Δ x t) := rfl

/-- The `W`-coordinate (first vertex) of a singular simplex of the two-sided bar. -/
def quotCoord {Δ : SimplexCategoryᵒᵖ} (x : (quotCat π hπ).singNerve.obj Δ) (t : SimpDom Δ) : W :=
  ((quotAction π hπ).ofLevel (quotEval π hπ Δ x t)).1

theorem continuous_quotCoord {Δ : SimplexCategoryᵒᵖ} (x : (quotCat π hπ).singNerve.obj Δ) :
    Continuous (quotCoord π hπ x) :=
  (continuous_fst.comp continuous_kspace_val).comp
    ((quotAction π hπ).continuous_ofLevel.comp (quotEval π hπ Δ x).continuous)

theorem quotCoord_const {Δ : SimplexCategoryᵒᵖ} (x : (quotCat π hπ).singNerve.obj Δ)
    (t t' : SimpDom Δ) : quotCoord π hπ x t = quotCoord π hπ x t' :=
  PreconnectedSpace.constant inferInstance (continuous_quotCoord π hπ x)


theorem quot_free (Δ : SimplexCategoryᵒᵖ) (σ : W) (x : (quotCat π hπ).singNerve.obj Δ)
    (h : quotTransApp π hπ σ Δ x = x) : σ = 1 := by
  obtain ⟨t⟩ : Nonempty (SimpDom Δ) := inferInstance
  have := congrArg (fun y => quotCoord π hπ y t) h
  change σ * quotCoord π hπ x t = quotCoord π hπ x t at this
  exact mul_eq_right.mp this

theorem quot_inv (Δ : SimplexCategoryᵒᵖ) (σ : W) (x : (quotCat π hπ).singNerve.obj Δ) :
    (quotCovMap π hπ).app Δ (quotTransApp π hπ σ Δ x) = (quotCovMap π hπ).app Δ x := by
  change ((quotTrans π hπ σ).singNerveMap ≫ (quotProj π hπ).singNerveMap).app Δ x = _
  rw [← ContArrowFunctor.singNerveMap_comp, quotTrans_proj]
  rfl

theorem quot_orbit (Δ : SimplexCategoryᵒᵖ) (a b : (quotCat π hπ).singNerve.obj Δ)
    (h : (quotCovMap π hπ).app Δ a = (quotCovMap π hπ).app Δ b) :
    ∃ σ : W, quotTransApp π hπ σ Δ a = b := by
  obtain ⟨t₀⟩ : Nonempty (SimpDom Δ) := inferInstance
  refine ⟨quotCoord π hπ b t₀ * (quotCoord π hπ a t₀)⁻¹, ?_⟩
  apply (quotEval π hπ Δ).injective
  ext t
  have key : ∀ F G : (quotCat π hπ).Level Δ.unop.len,
      (quotAction π hπ).ofLevel F = (quotAction π hπ).ofLevel G → F = G := fun F G hFG => by
    rw [← (quotAction π hπ).toLevel_ofLevel F, ← (quotAction π hπ).toLevel_ofLevel G, hFG]
  apply key
  refine Prod.ext ?_ ?_
  · change _ * quotCoord π hπ a t = quotCoord π hπ b t
    rw [quotCoord_const π hπ a t t₀, quotCoord_const π hπ b t t₀, inv_mul_cancel_right]
  · have := congrArg (fun y => ((pointAction H).ofLevel (barEval Δ y t)).2) h
    exact this

/-- The lift of a bar simplex with `W`-coordinate `1`. -/
def quotLiftMap {Δ : SimplexCategoryᵒᵖ} (y : (singBar H).obj Δ) :
    C(SimpDom Δ, (quotCat π hπ).Level Δ.unop.len) where
  toFun t := (quotAction π hπ).toLevel ((1 : W), ((pointAction H).ofLevel (barEval Δ y t)).2)
  continuous_toFun := by
    have f1 := (pointAction H).continuous_ofLevel.comp (barEval Δ y).continuous
    have f2 : Continuous fun p : KSpace (PUnit.{1} × (Fin Δ.unop.len → H)) =>
        (show KSpace (W × (Fin Δ.unop.len → H)) from
          ((1 : W), (show PUnit.{1} × (Fin Δ.unop.len → H) from p).2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (W × (Fin Δ.unop.len → H)) _).1
        (continuous_const.prodMk (continuous_snd.comp continuous_kspace_val))
    exact (quotAction π hπ).continuous_toLevel.comp (f2.comp f1)

theorem quot_surj (Δ : SimplexCategoryᵒᵖ) : Function.Surjective ((quotCovMap π hπ).app Δ) := by
  intro y
  refine ⟨(quotEval π hπ Δ).symm (quotLiftMap π hπ y), ?_⟩
  apply (barEval Δ).injective
  ext t
  have key : ∀ F G : (barCat H).Level Δ.unop.len,
      (pointAction H).ofLevel F = (pointAction H).ofLevel G → F = G := fun F G hFG => by
    rw [← (pointAction H).toLevel_ofLevel F, ← (pointAction H).toLevel_ofLevel G, hFG]
  apply key
  refine Prod.ext (Subsingleton.elim _ _) ?_
  change ((quotAction π hπ).ofLevel ((quotAction π hπ).toLevel
    ((1 : W), ((pointAction H).ofLevel (barEval Δ y t)).2))).2 = _
  rw [(quotAction π hπ).ofLevel_toLevel]

/-- **The two-sided bar `B(W, H, *)` is a free simplicial `W`-covering of `singBar H`.** -/
def quotCovering [Fintype W] : StableAdams.FreeSimplicialCovering.SimplicialCovering W where
  S := quotSimplicial π hπ
  T := singBar H
  q := quotCovMap π hπ
  surj := quot_surj π hπ
  orbit := quot_orbit π hπ
  inv n g a := quot_inv π hπ n g a
  free n g a := quot_free π hπ n g a

end StableAdams.ConnectiveComplexKTheory
