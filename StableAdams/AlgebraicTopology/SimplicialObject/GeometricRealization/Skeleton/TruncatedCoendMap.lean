module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingMap
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Category.CGWH.SequentialColimit
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the truncated coends and passage to the weak union

For a map `f : W ⟶ Z` of simplicial spaces:

* `mapT f N : Q_N(W) → Q_N(Z)`, compatible with the stage inclusions and with `Q(f)`
  (`truncMap_mapT`, `truncToQ_mapT`);
* **`isWeak_map_of_stages`**: for proper simplicial CGWH `W`, `Z`, if every stage map
  `Q_n(f)` is a weak homotopy equivalence, so is `Q(f)`. Maps of cubes and of their boundaries are
  compact and factor through a stage of the closed sequential union (`exists_range_subset`), so the
  constant-track relative lifting property passes to `Q(f)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.Serre

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {W Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : W ⟶ Z)

/-- The induced map of truncated coends. -/
def mapT (N : ℤ) : C(QT W N, QT Z N) where
  toFun := Quot.lift (fun g : GenT W N => mkT N g.1.1 g.1.2 (f.app _ g.2.1) g.2.2) fun _ _ r => by
    cases r with
    | mk α z t =>
      change mkT N _ _ (f.app _ (W.map α.op z)) t = mkT N _ _ (f.app _ z) (simplexMap α t)
      rw [show f.app _ (W.map α.op z) = Z.map α.op (f.app _ z) from
        ConcreteCategory.congr_hom (f.naturality α.op) z]
      exact mkT_rel N _ _ α _ t
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun k =>
    (continuous_mkT N k.1 k.2).comp (((f.app _).hom.continuous.comp continuous_fst).prodMk
      continuous_snd))

theorem mapT_mkT (N : ℤ) (n : SimplexCategory) (hn : (n.len : ℤ) ≤ N) (z : W.obj (op n))
    (t : Δ.{u} n) : mapT f N (mkT N n hn z t) = mkT N n hn (f.app _ z) t := rfl

theorem truncMap_mapT {N N' : ℤ} (h : N ≤ N') (x : QT W N) :
    truncMap Z h (mapT f N x) = mapT f N' (truncMap W h x) := by
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  rfl

theorem truncToQ_mapT (N : ℤ) (x : QT W N) : truncToQ Z N (mapT f N x) = map f (truncToQ W N x) := by
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  rfl

variable (hW : IsCGWHSimplicial W) (hZ : IsCGWHSimplicial Z) (hPW : IsProperSimplicialSpace W)
  (hPZ : IsProperSimplicialSpace Z)

/-- A compact subset of `Q(Z)` lies in a stage. -/
theorem exists_stage {K : Type*} [TopologicalSpace K] [CompactSpace K] {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}
    (hY : IsCGWHSimplicial Y) (hPY : IsProperSimplicialSpace Y) (g : C(K, Q Y)) :
    ∃ n : ℕ, Set.range g ⊆ Set.range (truncToQ Y n) := by
  have hT1 : ∀ n, T1Space ((qDiag Y).obj n) := fun n =>
    ⟨StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.IsWeakHausdorff.isClosed_singleton (cgwh_QT hY hPY n).wh⟩
  exact StableAdams.GammaSpaceHomotopyTheory.TopModel.exists_range_subset (OrderIso.refl ℕ)
    (fun n => isClosedEmbedding_qDiag hY n) hT1 isColimit_qCocone (G := qDiag Y) g

theorem isClosedEmbedding_truncToQ {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (hY : IsCGWHSimplicial Y)
    (n : ℕ) : IsClosedEmbedding (truncToQ Y n) :=
  StableAdams.GammaSpaceHomotopyTheory.TopModel.isClosedEmbedding_ι (OrderIso.refl ℕ) (fun n => isClosedEmbedding_qDiag hY n)
    (isColimit_qCocone (Z := Y)) n

theorem range_truncToQ_mono {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {n m : ℕ} (h : n ≤ m) :
    Set.range (truncToQ Y n) ⊆ Set.range (truncToQ Y m) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨truncMap Y (by exact_mod_cast h) x, truncToQ_truncMap _ x⟩

include hW hZ hPW hPZ in
/-- **Weak equivalences on all stages give a weak equivalence of the weak union.** -/
theorem isWeak_map_of_stages (hst : ∀ n : ℕ, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapT f n)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map f) := by
  refine isWeak_of_clp fun k g a hga => ?_
  haveI : CompactSpace (cubeBoundary k) :=
    isCompact_iff_compactSpace.1 (isClosed_cubeBoundary k).isCompact
  obtain ⟨n, hn⟩ := exists_stage hZ hPZ g
  obtain ⟨m, hm⟩ := exists_stage hW hPW a
  set N := max n m
  have hgN : ∀ y, g y ∈ Set.range (truncToQ Z N) := fun y =>
    range_truncToQ_mono (le_max_left n m) (hn ⟨y, rfl⟩)
  have haN : ∀ s, a s ∈ Set.range (truncToQ W N) := fun s =>
    range_truncToQ_mono (le_max_right n m) (hm ⟨s, rfl⟩)
  let gN := StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange (truncToQ Z N)
    (isClosedEmbedding_truncToQ hZ N).isEmbedding g hgN
  let aN := StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange (truncToQ W N)
    (isClosedEmbedding_truncToQ hW N).isEmbedding a haN
  have hgN' : ∀ y, truncToQ Z N (gN y) = g y := StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange_spec _ _ _ _
  have haN' : ∀ s, truncToQ W N (aN s) = a s := StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange_spec _ _ _ _
  obtain ⟨h, H, hh⟩ := clp_of_isWeak (hst N) k gN aN fun s => by
    apply truncToQ_injective N
    rw [truncToQ_mapT, haN', hgN']
    exact hga s
  refine ⟨(truncToQ W N).comp h, ⟨⟨⟨fun q => truncToQ Z N (H q), by fun_prop⟩, fun y => ?_,
    fun y => ?_⟩, fun t y hy => ?_⟩, fun s => ?_⟩
  · change truncToQ Z N (H (0, y)) = map f (truncToQ W N (h y))
    rw [H.apply_zero, ContinuousMap.comp_apply, truncToQ_mapT]
  · change truncToQ Z N (H (1, y)) = g y
    rw [H.apply_one, hgN']
  · change truncToQ Z N (H (t, y)) = map f (truncToQ W N (h y))
    rw [H.eq_fst t hy, ContinuousMap.comp_apply, truncToQ_mapT]
  · change truncToQ W N (h s) = a s
    rw [hh s, haN']

end StableAdams.SimplicialSpaceRealization
