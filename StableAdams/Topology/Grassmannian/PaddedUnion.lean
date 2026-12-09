module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Unions of padded stages

Let `pad N : X N → Z` be injective maps of spaces into a fixed type `Z`, compatible with closed embeddings
`a N : X N → X (N+1)` (`pad (N+1) ∘ a N = pad N`). The **union** `Un pad = ⋃ N, range (pad N) ⊆ Z` carries the
final topology of the stage maps `stg N : X N → Un pad`.

* `continuous_of_stg`, `isOpen_Un_iff`, `isClosed_Un_iff`: the final topology;
* `isQuotientMap_sigmaStg`, `continuous_of_stg_prod`: the union is a quotient of `Σ N, X N`, and so is its product
  with a locally compact space;
* `aIt`, `pad_aIt`: the iterated ambient maps;
* **`isClosedEmbedding_stg`**: every stage map is a closed embedding (closed map by the preimage formulas
  `stg_preimage_image_ge/_le`);
* **`exists_stage_of_compact`**: a continuous map from a compact space lands in one stage, and
  **`exists_lift_of_compact`** factors it continuously through that stage;
* `t2_Un`, `uCompactlyGenerated_Un`: separation and compact generation.
-/

noncomputable section

open Set Function Topology

universe u

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Union

variable {Z : Type u} {X : ℕ → Type u} [∀ N, TopologicalSpace (X N)] (pad : ∀ N, X N → Z)

/-- The union of the stages, as a subtype of `Z`. -/
def Un : Type u := {z : Z // ∃ N x, pad N x = z}

/-- The stage map. -/
def stg (N : ℕ) (x : X N) : Un pad := ⟨pad N x, N, x, rfl⟩

@[simp] theorem stg_val (N : ℕ) (x : X N) : (stg pad N x).1 = pad N x := rfl

/-- **The final topology of the stages.** -/
instance : TopologicalSpace (Un pad) := ⨆ N, TopologicalSpace.coinduced (stg pad N) inferInstance

theorem continuous_stg (N : ℕ) : Continuous (stg pad N) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun N => TopologicalSpace.coinduced (stg pad N) _) N)

theorem isOpen_Un_iff {U : Set (Un pad)} : IsOpen U ↔ ∀ N, IsOpen (stg pad N ⁻¹' U) := by
  show IsOpen[⨆ N, TopologicalSpace.coinduced (stg pad N) _] U ↔ _
  rw [isOpen_iSup_iff]
  rfl

theorem isClosed_Un_iff {F : Set (Un pad)} : IsClosed F ↔ ∀ N, IsClosed (stg pad N ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_Un_iff, preimage_compl]

theorem continuous_of_stg {Y : Type*} [TopologicalSpace Y] {f : Un pad → Y}
    (h : ∀ N, Continuous (f ∘ stg pad N)) : Continuous f :=
  continuous_iSup_dom.2 fun N => continuous_coinduced_dom.2 (h N)

theorem exists_stg (z : Un pad) : ∃ N x, stg pad N x = z :=
  let ⟨N, x, h⟩ := z.2
  ⟨N, x, Subtype.ext h⟩

/-- All stages at once. -/
def sigmaStg (p : Σ N, X N) : Un pad := stg pad p.1 p.2

theorem isQuotientMap_sigmaStg : IsQuotientMap (sigmaStg pad) := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U => ?_, fun z => ?_⟩
  · rw [isOpen_sigma_iff, isOpen_Un_iff]
    rfl
  · obtain ⟨N, x, h⟩ := exists_stg pad z
    exact ⟨⟨N, x⟩, h⟩

/-- A map out of `Y × Un`, `Y` locally compact, is continuous once it is continuous on every `Y × X N`. -/
theorem continuous_of_stg_prod {Y W : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace W] {f : Y × Un pad → W}
    (h : ∀ N, Continuous fun p : Y × X N => f (p.1, stg pad N p.2)) : Continuous f := by
  refine (isQuotientMap_sigmaStg pad).continuous_lift_prod_right ?_
  have h' : Continuous fun q : Σ N, X N × Y => f (q.2.2, sigmaStg pad ⟨q.1, q.2.1⟩) :=
    continuous_sigma fun N => (h N).comp continuous_swap
  refine ((h'.comp (Homeomorph.sigmaProdDistrib (Y := Y) (X := X)).continuous).comp continuous_swap).congr ?_
  rintro ⟨y, N, x⟩
  rfl

/-- A map out of `Un × Y`, `Y` locally compact, is continuous once it is continuous on every `X N × Y`. -/
theorem continuous_of_stg_prod' {Y W : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace W] {f : Un pad × Y → W}
    (h : ∀ N, Continuous fun p : X N × Y => f (stg pad N p.1, p.2)) : Continuous f := by
  have := continuous_of_stg_prod pad (f := fun p : Y × Un pad => f (p.2, p.1))
    fun N => (h N).comp continuous_swap
  exact this.comp continuous_swap

/-- Separation, from a Hausdorff ambient type with continuous paddings. -/
theorem t2_Un [TopologicalSpace Z] [T2Space Z] (hpad : ∀ N, Continuous (pad N)) : T2Space (Un pad) :=
  T2Space.of_injective_continuous (f := fun z : Un pad => z.1) (fun _ _ h => Subtype.ext h)
    (continuous_of_stg pad fun N => hpad N)

/-- Compact generation, from compactly generated stages. -/
theorem uCompactlyGenerated_Un [UCompactlyGeneratedSpace.{u} (Σ N, X N)] :
    UCompactlyGeneratedSpace.{u} (Un pad) :=
  uCompactlyGeneratedSpace_of_coinduced (isQuotientMap_sigmaStg pad).continuous
    (isQuotientMap_sigmaStg pad).eq_coinduced

/-! ### Iterated ambient maps and closed embeddings -/

variable {pad} (a : ∀ N, X N → X (N + 1)) (hpa : ∀ N x, pad (N + 1) (a N x) = pad N x)

/-- The iterated ambient map `X N → X (N + k)`. -/
def aIt (N : ℕ) : ∀ k, X N → X (N + k)
  | 0 => id
  | k + 1 => a (N + k) ∘ aIt N k

include hpa in
theorem pad_aIt (N : ℕ) : ∀ k x, pad (N + k) (aIt a N k x) = pad N x
  | 0, _ => rfl
  | k + 1, x => (hpa (N + k) (aIt a N k x)).trans (pad_aIt N k x)

theorem isClosedEmbedding_aIt (ha : ∀ N, IsClosedEmbedding (a N)) (N : ℕ) :
    ∀ k, IsClosedEmbedding (aIt a N k)
  | 0 => IsClosedEmbedding.id
  | k + 1 => (ha (N + k)).comp (isClosedEmbedding_aIt ha N k)

variable (hinj : ∀ N, Injective (pad N))

include hpa hinj in
theorem stg_preimage_image_ge (N k : ℕ) (C : Set (X N)) :
    stg pad (N + k) ⁻¹' (stg pad N '' C) = aIt a N k '' C := by
  ext y
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, hinj (N + k) ?_⟩
    rw [pad_aIt a hpa]
    exact congrArg Subtype.val hxy
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, Subtype.ext (pad_aIt a hpa N k x).symm⟩

include hpa hinj in
theorem stg_preimage_image_le (M k : ℕ) (C : Set (X (M + k))) :
    stg pad M ⁻¹' (stg pad (M + k) '' C) = aIt a M k ⁻¹' C := by
  ext y
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have : aIt a M k y = x := hinj (M + k) (by
      rw [pad_aIt a hpa]
      exact (congrArg Subtype.val hxy).symm)
    rw [this]; exact hx
  · intro hy
    exact ⟨_, hy, Subtype.ext (pad_aIt a hpa M k y)⟩

include hpa hinj in
theorem isClosedMap_stg (ha : ∀ N, IsClosedEmbedding (a N)) (N : ℕ) : IsClosedMap (stg pad N) := by
  intro C hC
  rw [isClosed_Un_iff]
  intro M
  rcases le_total N M with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [stg_preimage_image_ge a hpa hinj]
    exact (isClosedEmbedding_aIt a ha N k).isClosedMap C hC
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [stg_preimage_image_le a hpa hinj]
    exact hC.preimage (isClosedEmbedding_aIt a ha M k).continuous

include hpa hinj in
/-- **Every stage map is a closed embedding.** -/
theorem isClosedEmbedding_stg (ha : ∀ N, IsClosedEmbedding (a N)) (N : ℕ) : IsClosedEmbedding (stg pad N) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_stg pad N)
    (fun _ _ h => hinj N (congrArg Subtype.val h)) (isClosedMap_stg a hpa hinj ha N)

include hpa in
theorem range_stg_mono {N M : ℕ} (h : N ≤ M) : range (stg pad N) ⊆ range (stg pad M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, rfl⟩
  exact ⟨aIt a N k x, Subtype.ext (pad_aIt a hpa N k x)⟩

include hpa hinj in
/-- Every subset of a set meeting each stage in finitely many points is closed. -/
theorem isClosed_of_finite_stages (hT1 : ∀ N, T1Space (X N)) {S : Set (Un pad)}
    (hS : ∀ M, (S ∩ range (stg pad M)).Finite) (T : Set (Un pad)) (hT : T ⊆ S) : IsClosed T := by
  rw [isClosed_Un_iff]
  intro M
  have h1 : (T ∩ range (stg pad M)).Finite := (hS M).subset (fun z hz => ⟨hT hz.1, hz.2⟩)
  have h2 : (stg pad M ⁻¹' (T ∩ range (stg pad M))).Finite :=
    Set.Finite.preimage (fun x _ y _ h => hinj M (congrArg Subtype.val h)) h1
  have hfin : (stg pad M ⁻¹' T).Finite := h2.subset fun x hx => ⟨hx, x, rfl⟩
  exact hfin.isClosed

include hpa hinj in
/-- **A continuous map from a compact space lands in one stage.** -/
theorem exists_stage_of_compact (hT1 : ∀ N, T1Space (X N)) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : K → Un pad) (hf : Continuous f) : ∃ N, range f ⊆ range (stg pad N) := by
  by_contra hne
  push Not at hne
  choose y hy hyN using fun N => not_subset.1 (hne N)
  -- the points `y N` avoid stage `N`
  have hy' : ∀ N, y N ∉ range (stg pad N) := hyN
  have hfin : ∀ M, (range y ∩ range (stg pad M)).Finite := by
    intro M
    refine ((finite_lt_nat M).image y).subset ?_
    rintro _ ⟨⟨N, rfl⟩, hM⟩
    refine ⟨N, ?_, rfl⟩
    by_contra hNM
    exact hy' N (range_stg_mono a hpa (not_lt.1 hNM) hM)
  have hcl : IsClosed (range y) := isClosed_of_finite_stages a hpa hinj hT1 hfin _ le_rfl
  have hcpt : IsCompact (range y) :=
    (isCompact_range hf).of_isClosed_subset hcl (by rintro _ ⟨N, rfl⟩; exact hy N)
  have hdisc : DiscreteTopology (range y) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun ⟨z, hz⟩ => ?_
    have h1 : IsClosed (range y \ {z}) := isClosed_of_finite_stages a hpa hinj hT1 hfin _ sdiff_subset
    refine isOpen_induced_iff.2 ⟨(range y \ {z})ᶜ, h1.isOpen_compl, ?_⟩
    ext ⟨w, hw⟩
    simp only [mem_preimage, mem_compl_iff, mem_sdiff, not_and, not_not, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun h => h hw, fun h _ => h⟩
  have hfinite : (range y).Finite := hcpt.finite (isDiscrete_iff_discreteTopology.2 hdisc)
  -- but `range y` is infinite: each `y N` lies in some stage, avoided by all later points
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, range y ⊆ range (stg pad M₀) := by
    have : ∀ z ∈ range y, ∃ M, z ∈ range (stg pad M) := fun z _ =>
      let ⟨M, x, h⟩ := exists_stg pad z
      ⟨M, x, h⟩
    choose! Mf hMf using this
    refine ⟨hfinite.toFinset.sup Mf, fun z hz => range_stg_mono a hpa ?_ (hMf z hz)⟩
    exact Finset.le_sup (f := Mf) (hfinite.mem_toFinset.2 hz)
  exact hy' M₀ (hM₀ ⟨M₀, rfl⟩)

include hpa hinj in
/-- **A continuous map from a compact space factors continuously through a stage.** -/
theorem exists_lift_of_compact (hT1 : ∀ N, T1Space (X N)) (ha : ∀ N, IsClosedEmbedding (a N))
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, Un pad)) :
    ∃ (N : ℕ) (g : C(K, X N)), ∀ k, stg pad N (g k) = f k := by
  obtain ⟨N, hN⟩ := exists_stage_of_compact a hpa hinj hT1 f f.continuous
  choose g hg using fun k => hN ⟨k, rfl⟩
  refine ⟨N, ⟨g, ?_⟩, hg⟩
  rw [(isClosedEmbedding_stg a hpa hinj ha N).isEmbedding.continuous_iff]
  exact f.continuous.congr fun k => (hg k).symm

end StableAdams.ConnectiveComplexKTheory.KGeom.Union
