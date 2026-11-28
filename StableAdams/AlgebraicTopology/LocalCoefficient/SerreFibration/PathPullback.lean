module

public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path monodromy through the topological pullback over the path

For a map `p : E ⟶ B` whose singular map is a Kan fibration and a path `γ : I → B`, the path
monodromy `monodromy R n p γ` is defined through the *simplicial* pullback
`Δ[1] ×_{Sing B} Sing E` along the singular edge of `γ`. This file shows that the same
monodromy is obtained from the *topological* pullback

  `P_γ = I ×_{γ, B} E = {(t, e) | γ t = p e} ⊆ I × E`

(with `I` lifted to the universe of `B` as `TopCat.I = ULift I`), through the span of its two
fibre inclusions `j_t : p⁻¹(γ t) ⟶ P_γ`, `e ↦ (t, e)`, `t = 0, 1`:

* the singular map of `topPullbackπ p γ : P_γ ⟶ I` is a Kan fibration whenever `Sing p` is
  (base change);
* `Sing` of the pullback square is a pullback square (`isPullback_toSSet_topPullback`), so the
  canonical map `cellToTopPullback p γ : Δ[1] ×_{Sing B} Sing E ⟶ Sing P_γ` (induced by the
  identity singular edge `Δ[1] ⟶ Sing I`) exhibits the simplicial pullback as the base change
  of `Sing P_γ ⟶ Sing I` along `Δ[1] ⟶ Sing I`;
* `Δ[1] ⟶ Sing I` is a weak equivalence (it is Mathlib's `toSSetObjI`, the adjunct of the
  homeomorphism `|Δ[1]| ≅ I`), so by right properness of the Kan–Quillen structure
  `cellToTopPullback` is a weak equivalence, hence a homology isomorphism;
* the fibre inclusions of the two spans correspond (`spanLeg_comp_cellToTopPullback`), so the
  topological fibre inclusions are homology isomorphisms (`isIso_nH_topFibreIncl_zero`,
  `isIso_nH_topFibreIncl_one`) and `monodromy R n p γ = (j₁)_*⁻¹ ∘ (j₀)_*`
  (`monodromy_eq_topPullback_span`).
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel

/-! ### The topological pullback over a path -/

section Top

variable {E B : TopCat.{u}} (p : E ⟶ B) (γ : C(I, B))

/-- The identity of `I`, as a map into `TopCat.I = ULift I`. -/
def unitIntervalUp : C(I, TopCat.I.{u}) := ⟨ULift.up, continuous_uliftUp⟩

/-- A path `γ : I → B`, as a morphism `TopCat.I ⟶ B`. -/
def pathTop : TopCat.I.{u} ⟶ B :=
  TopCat.ofHom (γ.comp ⟨ULift.down, continuous_uliftDown⟩)

@[simp]
lemma pathTop_apply (t : I) : pathTop γ (ULift.up t) = γ t := rfl

/-- **The topological pullback** `P_γ = I ×_{γ, B} E = {(t, e) | γ t = p e} ⊆ I × E`. -/
abbrev TopPullback : TopCat.{u} := (TopCat.pullbackCone (pathTop γ) p).pt

/-- The projection `P_γ ⟶ I`. -/
abbrev topPullbackπ : TopPullback p γ ⟶ TopCat.I.{u} := TopCat.pullbackFst (pathTop γ) p

/-- The projection `P_γ ⟶ E`. -/
abbrev topPullbackE : TopPullback p γ ⟶ E := TopCat.pullbackSnd (pathTop γ) p

/-- `P_γ` is the pullback of `p` along `γ` in `TopCat`. -/
lemma isPullback_topPullback :
    IsPullback (topPullbackE p γ) (topPullbackπ p γ) p (pathTop γ) :=
  (IsPullback.of_isLimit (TopCat.pullbackConeIsLimit (pathTop γ) p)).flip

/-- The fibre inclusion `j_t : p⁻¹(x) ⟶ P_γ`, `e ↦ (t, e)`, for `γ t = x`. -/
def topFibreIncl (t : I) {x : B} (hx : γ t = x) : fiberTop p x ⟶ TopPullback p γ :=
  TopCat.ofHom ⟨fun e => ⟨(ULift.up t, e.1), by
    change γ t = p e.1
    rw [hx]; exact e.2.symm⟩, by fun_prop⟩

@[reassoc (attr := simp)]
lemma topFibreIncl_topPullbackE (t : I) {x : B} (hx : γ t = x) :
    topFibreIncl p γ t hx ≫ topPullbackE p γ = fiberTopι p x :=
  rfl

@[reassoc (attr := simp)]
lemma topFibreIncl_topPullbackπ (t : I) {x : B} (hx : γ t = x) :
    topFibreIncl p γ t hx ≫ topPullbackπ p γ = TopCat.const (ULift.up t) :=
  rfl

end Top

/-! ### The singular complex of the topological pullback -/

section Sing

variable {E B : TopCat.{u}} (p : E ⟶ B) (γ : C(I, B))

/-- `Sing` of the pullback square is a pullback square. -/
lemma isPullback_toSSet_topPullback :
    IsPullback (TopCat.toSSet.map (topPullbackE p γ)) (TopCat.toSSet.map (topPullbackπ p γ))
      (TopCat.toSSet.map p) (TopCat.toSSet.map (pathTop γ)) :=
  (isPullback_topPullback p γ).map TopCat.toSSet

/-- `Sing P_γ ⟶ Sing I` is a Kan fibration whenever `Sing p` is. -/
instance fibration_toSSet_topPullbackπ [Fibration (TopCat.toSSet.map p)] :
    Fibration (TopCat.toSSet.map (topPullbackπ p γ)) := by
  rw [modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_toSSet_topPullback p γ)
    ((modelCategoryQuillen.fibration_iff _).1 inferInstance)

/-- The identity singular edge `Δ[1] ⟶ Sing I`. -/
abbrev intervalEdge : (Δ[1] : SSet.{u}) ⟶ TopCat.toSSet.obj TopCat.I.{u} :=
  charMap (pathSimplex unitIntervalUp.{u})

lemma charMap_pathSimplex_eq :
    charMap (pathSimplex γ) = intervalEdge ≫ TopCat.toSSet.map (pathTop γ) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  simp only [Equiv.apply_symm_apply]
  rfl

lemma intervalEdge_app_vtxAt_zero :
    intervalEdge.{u}.app _ (vtxAt 0) = vtx (ULift.up (0 : I)) :=
  charMap_vtxAt_zero_eq rfl

lemma intervalEdge_app_vtxAt_one :
    intervalEdge.{u}.app _ (vtxAt 1) = vtx (ULift.up (1 : I)) :=
  charMap_vtxAt_one_eq rfl

/-- The identity singular edge is Mathlib's `toSSetObjI`, the adjunct of `|Δ[1]| ≅ I`. -/
lemma intervalEdge_eq_toSSetObjI : intervalEdge.{u} = stdSimplex.toSSetObjI.{u} := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, stdSimplex.toSSetObjI, Adjunction.homEquiv_unit,
    yonedaEquiv_comp]
  apply toSSet_ext
  intro z
  rw [toSSetObjEquiv_pathSimplex]
  change _ = stdSimplex.toTopObjIsoI.hom (TopCat.toSSetObjEquiv _ (op ⦋1⦌)
    ((sSetTopAdj.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) (yonedaEquiv (𝟙 _)))
    ((Convexity.StdSimplex.toStdSimplexSet _).symm z))
  rw [toSSetObjEquiv_sSetTopAdj_unit_app_app, characteristicMap, Equiv.symm_apply_apply,
    CategoryTheory.Functor.map_id]
  apply ULift.ext
  change edgeCoord z = Convexity.StdSimplex.homeomorphI (SimplexCategory.toTopHomeo ⦋1⦌
    ((SimplexCategory.toTopHomeo ⦋1⦌).symm ((Convexity.StdSimplex.toStdSimplexSet _).symm z)))
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- **The identity singular edge `Δ[1] ⟶ Sing I` is a weak equivalence.** -/
theorem isWeakEquivalence_intervalEdge : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence intervalEdge.{u} := by
  rw [intervalEdge_eq_toSSetObjI, stdSimplex.toSSetObjI, Adjunction.homEquiv_unit]
  exact (isWeakEquivalence_unit _).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-- **The comparison map** `Δ[1] ×_{Sing B} Sing E ⟶ Sing P_γ` from the singular pullback over
the edge of `γ` to the singular complex of the topological pullback. -/
def cellToTopPullback :
    Cell (TopCat.toSSet.map p) (pathSimplex γ) ⟶ TopCat.toSSet.obj (TopPullback p γ) :=
  (isPullback_toSSet_topPullback p γ).lift (cellX _ _) (cellπ _ _ ≫ intervalEdge) (by
    rw [cell_w, charMap_pathSimplex_eq, Category.assoc])

@[reassoc (attr := simp)]
lemma cellToTopPullback_E :
    cellToTopPullback p γ ≫ TopCat.toSSet.map (topPullbackE p γ) = cellX _ _ :=
  (isPullback_toSSet_topPullback p γ).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma cellToTopPullback_π :
    cellToTopPullback p γ ≫ TopCat.toSSet.map (topPullbackπ p γ) = cellπ _ _ ≫ intervalEdge :=
  (isPullback_toSSet_topPullback p γ).lift_snd _ _ _

/-- The simplicial pullback is the base change of `Sing P_γ ⟶ Sing I` along `Δ[1] ⟶ Sing I`. -/
lemma isPullback_cellToTopPullback :
    IsPullback (cellToTopPullback p γ) (cellπ _ _) (TopCat.toSSet.map (topPullbackπ p γ))
      intervalEdge := by
  refine IsPullback.of_right (h₁₂ := TopCat.toSSet.map (topPullbackE p γ))
    (h₂₂ := TopCat.toSSet.map (pathTop γ)) (v₁₃ := TopCat.toSSet.map p) ?_
    (cellToTopPullback_π p γ) (isPullback_toSSet_topPullback p γ)
  rw [cellToTopPullback_E, ← charMap_pathSimplex_eq]
  exact cellIsPullback _ _

/-- **The comparison map is a weak equivalence** (right properness). -/
theorem isWeakEquivalence_cellToTopPullback [Fibration (TopCat.toSSet.map p)] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cellToTopPullback p γ) :=
  StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration
    (isPullback_cellToTopPullback p γ).flip isWeakEquivalence_intervalEdge

variable (R : Type u) [CommRing R] (n : ℕ)

instance isIso_nH_cellToTopPullback [Fibration (TopCat.toSSet.map p)] :
    IsIso (nH R n (cellToTopPullback p γ)) := by
  refine isIso_nH_of_isIso_homologyMap R n _ fun i => ?_
  have := quasiIso_chainComplexMap_of_weakEquivalence (cellToTopPullback p γ) (isWeakEquivalence_cellToTopPullback p γ) R
  exact (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance

/-- **The two spans correspond**: the simplicial fibre inclusion followed by the comparison map
is `Sing` of the topological fibre inclusion. -/
lemma spanLeg_comp_cellToTopPullback (j : Fin 2) (t : I) {x : B}
    (hx : (charMap (pathSimplex γ)).app _ (vtxAt j) = vtx x) (ht : γ t = x)
    (hj : intervalEdge.{u}.app _ (vtxAt j) = vtx (ULift.up t)) :
    spanLeg p γ j hx ≫ cellToTopPullback p γ = TopCat.toSSet.map (topFibreIncl p γ t ht) := by
  refine (isPullback_toSSet_topPullback p γ).hom_ext ?_ ?_
  · rw [Category.assoc, cellToTopPullback_E, ← Functor.map_comp, topFibreIncl_topPullbackE,
      spanLeg, Category.assoc, fibreToCellAt_cellX, fibreIso_hom_ι]
  · rw [Category.assoc, cellToTopPullback_π, ← Functor.map_comp, topFibreIncl_topPullbackπ,
      spanLeg, Category.assoc, fibreToCellAt_cellπ_assoc, const_comp, comp_const, hj]
    rfl

lemma spanLeg_zero_comp_cellToTopPullback {x : B} (hx : γ 0 = x) :
    spanLeg p γ 0 (charMap_vtxAt_zero_eq hx) ≫ cellToTopPullback p γ =
      TopCat.toSSet.map (topFibreIncl p γ 0 hx) :=
  spanLeg_comp_cellToTopPullback p γ 0 0 _ hx intervalEdge_app_vtxAt_zero

lemma spanLeg_one_comp_cellToTopPullback {y : B} (hy : γ 1 = y) :
    spanLeg p γ 1 (charMap_vtxAt_one_eq hy) ≫ cellToTopPullback p γ =
      TopCat.toSSet.map (topFibreIncl p γ 1 hy) :=
  spanLeg_comp_cellToTopPullback p γ 1 1 _ hy intervalEdge_app_vtxAt_one

/-- **The topological fibre inclusion `j₀ : p⁻¹(γ 0) ⟶ P_γ` is a homology isomorphism.** -/
instance isIso_nH_topFibreIncl_zero [Fibration (TopCat.toSSet.map p)] {x : B} (hx : γ 0 = x) :
    IsIso (nH R n (TopCat.toSSet.map (topFibreIncl p γ 0 hx))) := by
  rw [← spanLeg_zero_comp_cellToTopPullback, nH_comp]
  infer_instance

/-- **The topological fibre inclusion `j₁ : p⁻¹(γ 1) ⟶ P_γ` is a homology isomorphism.** -/
instance isIso_nH_topFibreIncl_one [Fibration (TopCat.toSSet.map p)] {y : B} (hy : γ 1 = y) :
    IsIso (nH R n (TopCat.toSSet.map (topFibreIncl p γ 1 hy))) := by
  rw [← spanLeg_one_comp_cellToTopPullback, nH_comp]
  infer_instance

/-- **The topological-span monodromy** `(j₁)_*⁻¹ ∘ (j₀)_*` through `H_n(Sing P_γ)`. -/
def topSpanMonodromy [Fibration (TopCat.toSSet.map p)] {x y : B} (hx : γ 0 = x) (hy : γ 1 = y) :
    NH R n (TopCat.toSSet.obj (fiberTop p x)) ≅ NH R n (TopCat.toSSet.obj (fiberTop p y)) :=
  asIso (nH R n (TopCat.toSSet.map (topFibreIncl p γ 0 hx))) ≪≫
    (asIso (nH R n (TopCat.toSSet.map (topFibreIncl p γ 1 hy)))).symm

/-- The monodromy is characterized by the topological span: `φ ≫ (j₁)_* = (j₀)_*`. -/
lemma monodromy'_hom_comp_topSpan [Fibration (TopCat.toSSet.map p)] {x y : B} (hx : γ 0 = x)
    (hy : γ 1 = y) :
    (monodromy' R n p γ hx hy).hom ≫ nH R n (TopCat.toSSet.map (topFibreIncl p γ 1 hy)) =
      nH R n (TopCat.toSSet.map (topFibreIncl p γ 0 hx)) := by
  rw [← spanLeg_zero_comp_cellToTopPullback, ← spanLeg_one_comp_cellToTopPullback, nH_comp,
    nH_comp, ← Category.assoc, monodromy'_hom_comp_span]

lemma monodromy'_eq_topSpanMonodromy [Fibration (TopCat.toSSet.map p)] {x y : B} (hx : γ 0 = x)
    (hy : γ 1 = y) : monodromy' R n p γ hx hy = topSpanMonodromy p γ R n hx hy := by
  ext1
  rw [← cancel_mono (nH R n (TopCat.toSSet.map (topFibreIncl p γ 1 hy))),
    monodromy'_hom_comp_topSpan]
  simp [topSpanMonodromy]

/-- **The path monodromy is the topological-span transport**: for a path `γ` from `x` to `y`,
`monodromy R n p γ = (j₁)_*⁻¹ ∘ (j₀)_*` for the fibre inclusions `j_t : p⁻¹(γ t) ⟶ I ×_B E`
into the topological pullback over `γ`. -/
theorem monodromy_eq_topPullback_span [Fibration (TopCat.toSSet.map p)] {x y : B}
    (γ : Path x y) :
    monodromy R n p γ = topSpanMonodromy p γ.toContinuousMap R n γ.source γ.target :=
  monodromy'_eq_topSpanMonodromy p γ.toContinuousMap R n γ.source γ.target

lemma monodromy_hom_eq_topPullback_span [Fibration (TopCat.toSSet.map p)] {x y : B}
    (γ : Path x y) :
    (monodromy R n p γ).hom =
      nH R n (TopCat.toSSet.map (topFibreIncl p γ.toContinuousMap 0 γ.source)) ≫
        inv (nH R n (TopCat.toSSet.map (topFibreIncl p γ.toContinuousMap 1 γ.target))) := by
  rw [monodromy_eq_topPullback_span]
  rfl

end Sing

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
