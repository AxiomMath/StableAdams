module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized simplicial maps are cellular; realized monomorphisms are subcomplex inclusions

For the fixed CW structure `RealizationCW.instCWComplex` on `|K|`, Mathlib's realization, with
`n`-cells the nondegenerate `n`-simplices:

* `toTop_map_skeletonLT`: for every simplicial map `f : K ⟶ L`, `|f|` maps every skeleton
  `skeletonLT |K| m` into the corresponding skeleton of `|L|`; a characteristic simplex of
  dimension `a` is sent into a closed cell of dimension at most `a` (`toTop_map_simplex_mem`;
  degenerate images factor through lower simplices, `RealizationCW.exists_canon_le`);
* `mono_realization_subcomplex`: for a monomorphism `f`, `|f|` is a closed embedding whose image is
  the CW subcomplex `realSubcomplex (range f)`.

Reduced suspensions are not treated here.
-/

open CategoryTheory Opposite Simplicial Metric Set Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.Cellular

open RealizationPiZero RealizationCW StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison Topology.RelCWComplex

variable {K L : SSet.{u}}

lemma gDim_le {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) : ChainCoupling.gDim t ≤ n := by
  have h := ChainCoupling.card_gSupp t
  have := Finset.card_le_univ (ChainCoupling.gSupp t)
  rw [Fintype.card_fin] at this
  omega

/-- The image of a characteristic simplex of dimension `a` lies in a closed cell of dimension at
most `a`. -/
lemma toTop_map_simplex_mem {n : ℕ} (f : K ⟶ L) (y : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (z : L.nonDegenerate k), k ≤ n ∧
      SSet.toTop.map f (simplex y t) ∈ closedCell (C := (univ : Set |L|)) k z := by
  rw [simplex_naturality]
  obtain ⟨k, z, w, -, -, hw, -, hk⟩ := exists_canon_le (f.app _ y) t
  refine ⟨k, z, hk.trans (gDim_le t), ?_⟩
  rw [closedCell_eq, hw]
  exact mem_range_self _

/-- **Realized simplicial maps are cellular**: `|f|` maps `skeletonLT |K| m` into
`skeletonLT |L| m` for every `m ∈ ℕ ∪ {∞}`. -/
theorem toTop_map_skeletonLT (f : K ⟶ L) (m : ℕ∞) :
    SSet.toTop.map f '' (skeletonLT (univ : Set |K|) m : Set |K|) ⊆
      (skeletonLT (univ : Set |L|) m : Set |L|) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [coe_skeletonLT] at hx ⊢
  rcases hx with hx | hx
  · exact absurd hx (by simp)
  · simp only [mem_iUnion] at hx
    obtain ⟨n, hn, y, hy⟩ := hx
    rw [closedCell_eq] at hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨k, z, hk, hz⟩ := toTop_map_simplex_mem f y.1 t
    refine Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨lt_of_le_of_lt (by exact_mod_cast hk) hn,
      mem_iUnion.2 ⟨z, hz⟩⟩⟩)

/-! ### Monomorphisms -/

/-- The image of a nondegenerate simplex under a monomorphism is nondegenerate. -/
def mapNonDeg (f : K ⟶ L) [Mono f] {n : ℕ} (x : K.nonDegenerate n) : L.nonDegenerate n :=
  ⟨f.app _ x.1, (SSet.nonDegenerate_iff_of_mono f x.1).2 x.2⟩

/-- **A realized monomorphism is the inclusion of a CW subcomplex**: `|f|` is a closed embedding
whose image is the CW subcomplex `realSubcomplex (range f)` of `|L|`. -/
theorem mono_realization_subcomplex (f : K ⟶ L) [Mono f] :
    IsClosedEmbedding (SSet.toTop.map f) ∧
      range (SSet.toTop.map f) = (realSubcomplex (SSet.Subcomplex.range f) : Set |L|) := by
  refine ⟨ClosedMono.isClosedEmbedding_toTop_map f, ?_⟩
  rw [coe_realSubcomplex]
  have e : ∀ z, SSet.toTop.map f z = SSet.toTop.map (SSet.Subcomplex.range f).ι
      (SSet.toTop.map (SSet.Subcomplex.toRange f) z) := fun z => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.Subcomplex.toRange_ι]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (e z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨SSet.toTop.map (inv (SSet.Subcomplex.toRange f)) w, ?_⟩
    rw [e, ← ConcreteCategory.comp_apply (SSet.toTop.map (inv _)), ← Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.Cellular
