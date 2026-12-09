module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate retractions of the rigid action categories

For a graded topological permutative category `P` with pointed labels, a rank `I` and pointed
subsets `R`, `S` of `𝐧`:

* `rigidY_mono`: an `R`-rigid coordinate point is `S`-rigid when `R ⊆ S`;
* `actFunctorM`: an equivariant pair over monoids gives a continuous internal functor of action
  categories `X ⋊ G ⟶ Y ⋊ H`;
* `resetX`, `yRetr`: the retraction `(X^I ×_k G_I^+)_S → (X^I ×_k G_I^+)_R` resetting the singleton
  coordinates outside `R` to the basepoint and keeping the second factor. It is continuous
  (`continuous_yRetr`) and equivariant for the identity of the label monoid (`yRetr_equiv`), so it
  gives the coordinate rigid retraction `cRetrF` between the action categories of `gCoord`.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC Topology StableAdams.PolarDeformationRetraction CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Inclusions of full subcategories -/

variable (n : ℕ) (I : JJ n → ℕ)

theorem rigidY_mono (P : GradedTPC.{0}) {R S : RigidSubset (Fin (n + 1)) 0}
    (h : R.carrier ⊆ S.carrier) {y : YP P n I} (hy : RigidY P n I R y) : RigidY P n I S y :=
  fun t ht => hy t (fun hR => ht (h hR))

/-! ### Equivariant maps over monoids -/

/-- The internal functor `X ⋊ G ⟶ Y ⋊ H` of an equivariant pair over monoids. -/
def actFunctorM {G H : Type} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (α : ContRightAction X G) (β : ContRightAction Y H) (f : X → Y) (hf : Continuous f)
    (φ : G →* H) (hφ : Continuous φ) (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) :
    ContArrowFunctor α.actionCat β.actionCat where
  obMap := f
  morMap p := show Y × H from (f (show X × G from p).1, φ (show X × G from p).2)
  continuous_obMap := hf
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (X × G)) (Y × H) _).1
      ((hf.comp (continuous_fst.comp continuous_kspace_val)).prodMk
        (hφ.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap p := (hfφ _ _).symm
  morMap_ident x := by
    change (show Y × H from (f x, φ 1)) = show Y × H from (f x, 1)
    rw [map_one]
  morMap_comp p q _ := by
    change (show Y × H from (f (show X × G from p).1,
      φ ((show X × G from p).2 * (show X × G from q).2))) =
      show Y × H from (f (show X × G from p).1,
        φ (show X × G from p).2 * φ (show X × G from q).2)
    rw [map_mul]

/-! ### Coordinate inclusions and retractions -/

section Coord

variable (P : GradedTPC.{0}) (hpt : PointedLabels P) (hWY : IsWeakHausdorff (YP P n I))
  (hWM : IsWeakHausdorff (MP P n I))

/-- Reset the singleton coordinates outside `R` to the basepoint. -/
def resetX (R : RigidSubset (Fin (n + 1)) 0) (y : YP P n I) : YP P n I :=
  (show YP P n I from ((fun t => if t.1 ∈ R.carrier then yx P n I y t else P.pt (I t) :
    ∀ t : JJ n, P.X (I t)), yh P n I y))

theorem rigidY_resetX (R : RigidSubset (Fin (n + 1)) 0) (y : YP P n I) :
    RigidY P n I R (resetX n I P R y) := fun t ht => by
  change (if t.1 ∈ R.carrier then _ else _) = _
  rw [ite_eq_right ht]

/-- The coordinate retraction `(X^I ×_k G_I^+)_S → (X^I ×_k G_I^+)_R`. -/
def yRetr (S R : RigidSubset (Fin (n + 1)) 0) (y : YS P n I S) : YS P n I R :=
  (⟨resetX n I P R (show {y // RigidY P n I S y} from y).1, rigidY_resetX n I P R _⟩ :
    {y // RigidY P n I R y})

theorem continuous_resetX (R : RigidSubset (Fin (n + 1)) 0) : Continuous (resetX n I P R) := by
  refine continuous_toKProd _ (continuous_toKPi _ fun t => ?_) continuous_kprod_snd
  show Continuous fun y : YP P n I => if t.1 ∈ R.carrier then yx P n I y t else P.pt (I t)
  by_cases ht : t.1 ∈ R.carrier
  · simp only [ht, ite_true]
    exact (continuous_kpi_apply t).comp continuous_kprod_fst
  · simp only [ht, ite_false]
    exact continuous_const

theorem continuous_yRetr (S R : RigidSubset (Fin (n + 1)) 0) : Continuous (yRetr n I P S R) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun y : {y // RigidY P n I S y} => (⟨resetX n I P R y.1, rigidY_resetX n I P R _⟩ :
      {y // RigidY P n I R y}), ((continuous_resetX n I P R).comp continuous_subtype_val).subtype_mk _⟩

theorem yRetr_equiv (S R : RigidSubset (Fin (n + 1)) 0) (y : YS P n I S) (m : MP P n I) :
    yRetr n I P S R ((gCoord P n I S hpt hWY hWM).act y m) =
      (gCoord P n I R hpt hWY hWM).act (yRetr n I P S R y) (MonoidHom.id _ m) := by
  apply Subtype.ext
  refine Prod.ext (funext fun t => ?_) rfl
  change (if t.1 ∈ R.carrier then P.act (I t) _ _ else P.pt (I t)) =
    P.act (I t) (if t.1 ∈ R.carrier then _ else P.pt (I t)) _
  split_ifs
  · rfl
  · exact (hpt _ _).symm

/-- The coordinate rigid retraction. -/
abbrev cRetrF (S R : RigidSubset (Fin (n + 1)) 0) :
    ContArrowFunctor (gCoord P n I S hpt hWY hWM).actionCat (gCoord P n I R hpt hWY hWM).actionCat :=
  actFunctorM (gCoord P n I S hpt hWY hWM) (gCoord P n I R hpt hWY hWM) (yRetr n I P S R)
    (continuous_yRetr n I P S R) (MonoidHom.id _) continuous_id (yRetr_equiv n I P hpt hWY hWM S R)

end Coord

variable {n I}

end StableAdams.ConnectiveComplexKTheory.Graded
