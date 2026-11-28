module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compact maps into a realization factor through finite subcomplexes

For a compact space `T` and a continuous `f : T → |K|` there is a finite subcomplex `A ⊆ K` and a
continuous `g : T → |A|` with `|A ↪ K| ∘ g = f` (`compact_factor`).

The proof chooses one point of the image in each open cell it meets; by the cell normal form
the resulting set meets each closed simplex in finitely many points, so it is closed and
discrete, hence finite.
-/

open CategoryTheory Limits Opposite Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace CompactFactor

open RealizationPiZero FiniteRealization ClosedMono CellForm SSet

variable {K : SSet.{u}}

lemma simplex_eq_ι {A : K.Subcomplex} {n : ℕ} (a : (A : SSet.{u}) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex a.1 t = SSet.toTop.map A.ι (simplex a t) :=
  (simplex_naturality A.ι a t).symm

/-- Points of a realization are closed. -/
lemma isClosed_singleton (x : |K|) : IsClosed ({x} : Set |K|) := by
  obtain ⟨n, s, t, rfl⟩ := exists_simplex x
  have hs : s ∈ (Subcomplex.ofSimplex s).obj _ := Subcomplex.mem_ofSimplex_obj s
  rw [simplex_eq_ι (A := Subcomplex.ofSimplex s) (Subtype.mk s hs), ← Set.image_singleton]
  have := t2Space_of_finite (Subcomplex.ofSimplex s : SSet.{u})
  exact (isClosedEmbedding_toTop_map _).isClosedMap _ _root_.isClosed_singleton

lemma isClosed_iff_simplex (Z : Set |K|) :
    IsClosed Z ↔ ∀ (n : ℕ) (x : K _⦋n⦌), IsClosed (simplex x ⁻¹' Z) := by
  rw [← isOpen_compl_iff, isOpen_iff_simplex]
  simp only [Set.preimage_compl, isOpen_compl_iff]

lemma exists_canon_point (x : |K|) :
    ∃ (k : ℕ) (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1))),
      (∀ i, 0 < w i) ∧ simplex y.1 w = x := by
  obtain ⟨n, s, t, rfl⟩ := exists_simplex x
  obtain ⟨k, y, w, -, hw, he, -⟩ := exists_canon s t
  exact ⟨k, y, w, hw, he.symm⟩

/-- The open cell containing a point. -/
noncomputable def cellN (x : |K|) : K.N :=
  SSet.N.mk _ (exists_canon_point x).choose_spec.choose.2

lemma N_mk_congr {k k' : ℕ} (y : K.nonDegenerate k) (y' : K.nonDegenerate k') (hk : k = k')
    (hy : HEq y y') : (SSet.N.mk _ y.2 : K.N) = SSet.N.mk _ y'.2 := by
  subst hk
  cases eq_of_heq hy
  rfl

lemma cellN_eq {k : ℕ} (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1)))
    (hw : ∀ i, 0 < w i) : cellN (simplex y.1 w) = SSet.N.mk _ y.2 := by
  obtain ⟨hw', he⟩ := (exists_canon_point (simplex y.1 w)).choose_spec.choose_spec.choose_spec
  obtain ⟨hk, hy, -⟩ := canon_unique _ y _ w hw' hw he
  exact N_mk_congr _ _ hk hy

lemma cellN_mem_ofSimplex {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    (cellN (simplex s t)).simplex ∈ (Subcomplex.ofSimplex s).obj _ := by
  obtain ⟨k, y, w, θ, hw, he, hθ⟩ := exists_canon s t
  rw [he, cellN_eq y w hw]
  exact (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨θ, hθ⟩

/-- The nondegenerate simplices of `K` lying in a finite subcomplex form a finite set. -/
lemma finite_cells_in (A : K.Subcomplex) [(A : SSet.{u}).Finite] :
    (Set.ofPred fun c : K.N => c.simplex ∈ A.obj _).Finite := by
  have : Finite (A : SSet.{u}).N := inferInstance
  refine (Set.finite_range (fun c : (A : SSet.{u}).N => (SSet.N.mk c.simplex.1
    ((Subcomplex.mem_nonDegenerate_iff A c.simplex).1 c.nonDegenerate) : K.N))).subset ?_
  intro c hc
  exact ⟨SSet.N.mk (Subtype.mk c.simplex hc)
    ((Subcomplex.mem_nonDegenerate_iff A _).2 c.nonDegenerate), rfl⟩

/-- **Compact-domain factorization.** -/
theorem compact_factor {T : Type*} [TopologicalSpace T] [CompactSpace T] (f : C(T, |K|)) :
    ∃ (A : K.Subcomplex) (_ : (A : SSet.{u}).Finite) (g : C(T, |(A : SSet.{u})|)),
      ∀ x, SSet.toTop.map A.ι (g x) = f x := by
  classical
  let C : Set |K| := Set.range f
  have hC : IsCompact C := isCompact_range f.continuous
  let Ncells : Set K.N := cellN '' C
  have hpt : ∀ c : Ncells, ∃ x ∈ C, cellN x = c.1 := fun c => c.2
  choose pt hptC hptN using hpt
  have hinj : Function.Injective pt := fun c c' h => Subtype.ext ((hptN c).symm.trans
    ((congrArg cellN h).trans (hptN c')))
  -- every subset of the chosen points is closed
  have hclosed : ∀ Z ⊆ Set.range pt, IsClosed Z := by
    intro Z hZ
    rw [isClosed_iff_simplex]
    intro n s
    have hfin : (Z ∩ Set.range (simplex s)).Finite := by
      refine Set.Finite.of_finite_image ?_ (f := cellN) ?_
      · refine (finite_cells_in (Subcomplex.ofSimplex s)).subset ?_
        rintro _ ⟨z, ⟨-, t, rfl⟩, rfl⟩
        exact cellN_mem_ofSimplex s t
      · rintro z ⟨hz, -⟩ z' ⟨hz', -⟩ he
        obtain ⟨c, rfl⟩ := hZ hz
        obtain ⟨c', rfl⟩ := hZ hz'
        rw [hptN, hptN] at he
        rw [Subtype.ext he]
    have : simplex s ⁻¹' Z = ⋃ z ∈ Z ∩ Set.range (simplex s), simplex s ⁻¹' {z} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      exact ⟨fun h => ⟨_, ⟨h, t, rfl⟩, rfl⟩, fun ⟨z, ⟨hz, _⟩, he⟩ => he ▸ hz⟩
    rw [this]
    exact hfin.isClosed_biUnion fun z _ => (isClosed_singleton z).preimage (simplex s).continuous
  -- hence there are finitely many cells
  have hDcpt : IsCompact (Set.range pt) :=
    hC.of_isClosed_subset (hclosed _ subset_rfl) (Set.range_subset_iff.2 hptC)
  have hDfin : (Set.range pt).Finite := by
    have hcov : Set.range pt ⊆ ⋃ c : Ncells, (Set.range pt \ {pt c})ᶜ := by
      rintro _ ⟨c, rfl⟩
      exact Set.mem_iUnion.2 ⟨c, fun h => h.2 rfl⟩
    obtain ⟨F, hF⟩ := hDcpt.elim_finite_subcover _
      (fun c => (hclosed _ Set.sdiff_subset).isOpen_compl) hcov
    refine (F.finite_toSet.image pt).subset ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨c', hc', hm⟩ := Set.mem_iUnion₂.1 (hF ⟨c, rfl⟩)
    by_contra hne
    exact hm ⟨⟨c, rfl⟩, fun h => hne ⟨c', hc', h.symm⟩⟩
  have : Finite (Set.range pt) := hDfin.to_subtype
  have : Finite Ncells := Finite.of_injective (fun c : Ncells => (⟨pt c, c, rfl⟩ : Set.range pt))
    (fun c c' h => hinj (congrArg Subtype.val h))
  let A : K.Subcomplex := ⨆ c : Ncells, Subcomplex.ofSimplex c.1.simplex
  have hA : (A : SSet.{u}).Finite := (finite_iSup_iff _).2 fun c => inferInstance
  have hmem : ∀ t, ∃ a, SSet.toTop.map A.ι a = f t := by
    intro t
    obtain ⟨k, y, w, hw, hx⟩ := exists_canon_point (f t)
    have hc : (SSet.N.mk _ y.2 : K.N) ∈ Ncells := ⟨_, ⟨t, hx.symm⟩, hx ▸ cellN_eq y w hw⟩
    have hyA : y.1 ∈ A.obj _ := by
      have : Subcomplex.ofSimplex y.1 ≤ A :=
        le_iSup (fun c : Ncells => Subcomplex.ofSimplex c.1.simplex) ⟨_, hc⟩
      exact this _ (Subcomplex.mem_ofSimplex_obj y.1)
    exact ⟨_, (simplex_eq_ι (A := A) (Subtype.mk y.1 hyA) w).symm.trans hx⟩
  choose g hg using hmem
  have he := (isClosedEmbedding_toTop_map A.ι).isEmbedding
  refine ⟨A, hA, ⟨g, he.isInducing.continuous_iff.2 ?_⟩, hg⟩
  have : (SSet.toTop.map A.ι) ∘ g = f := funext hg
  rw [this]
  exact f.continuous

end CompactFactor

end StableAdams.GammaSpaceHomotopyTheory
