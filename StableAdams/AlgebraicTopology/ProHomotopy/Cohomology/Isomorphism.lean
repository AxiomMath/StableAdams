module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pro-cohomology isomorphisms of cofiltered diagrams of simplicial sets

Let `J` be a category and `α : F ⟶ G` a natural map of `J`-diagrams of simplicial sets. For a field
`k` and a degree `n`, `ProCohIso k α n` says that `α` induces a bijection

  `colim_{j ∈ Jᵒᵖ} Hⁿ(G j; k) ⟶ colim_{j ∈ Jᵒᵖ} Hⁿ(F j; k)`.

It is stated elementwise (surjectivity after refinement, and vanishing after refinement), which for
cofiltered `J` is the standard description of a bijection of filtered colimits. No colimit in
`ModuleCat` is formed: the index categories used here, such as the pointed rigid hypercovers, are
large.

* `proCohIso_of_bijective`: objectwise cohomology isomorphisms are pro-cohomology isomorphisms;
* `SpanCohIso k τ ρ n`, for `τ : F ⟶ const T` and `ρ : F ⟶ G`: the induced map
  `colim_j Hⁿ(G j) ⟶ Hⁿ(T)`, `d ↦ (τ_j^*)⁻¹ (ρ_j^* d)`, is bijective, stated elementwise;
* `proCohIso_iff_spanCohIso`: when `J` is cofiltered and every `τ_j` is a cohomology isomorphism,
  `ProCohIso k ρ n ↔ SpanCohIso k τ ρ n`.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

variable (k : Type u) [Field k] {J : Type v} [Category.{w} J]

/-- **`α : F ⟶ G` induces a bijection `colim_j Hⁿ(G j; k) ⟶ colim_j Hⁿ(F j; k)`**, elementwise. -/
structure ProCohIso {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : Prop where
  /-- Every class of some `F j` comes, after refinement, from `G`. -/
  surj : ∀ (j : J) (c : H k (F.obj j) n), ∃ (j' : J) (f : j' ⟶ j) (d : H k (G.obj j') n),
    Hmap k (α.app j') n d = Hmap k (F.map f) n c
  /-- A class of `G j` killed by `α_j^*` dies after refinement. -/
  inj : ∀ (j : J) (d : H k (G.obj j) n), Hmap k (α.app j) n d = 0 →
    ∃ (j' : J) (f : j' ⟶ j), Hmap k (G.map f) n d = 0

variable {k}

/-- **Objectwise cohomology isomorphisms are pro-cohomology isomorphisms.** -/
theorem proCohIso_of_bijective {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ)
    (h : ∀ j, Function.Bijective (Hmap k (α.app j) n)) : ProCohIso k α n where
  surj j c := by
    obtain ⟨d, hd⟩ := (h j).2 c
    exact ⟨j, 𝟙 j, d, by rw [hd, CategoryTheory.Functor.map_id, Hmap_id]; rfl⟩
  inj j d hd := ⟨j, 𝟙 j, by
    rw [CategoryTheory.Functor.map_id, Hmap_id]
    exact (h j).1 (hd.trans (map_zero _).symm)⟩

variable (k)

/-- **The span comparison is bijective**: for `τ : F ⟶ const T` and `ρ : F ⟶ G`, every class of `T`
agrees under `τ_j^*` with the `ρ_j^*`-image of a class of some `G j`, and a class of `G j` killed
by `ρ_j^*` dies after refinement. When the `τ_j` are cohomology isomorphisms this is the
bijectivity of `colim_j Hⁿ(G j; k) ⟶ Hⁿ(T; k)`, `d ↦ (τ_j^*)⁻¹ (ρ_j^* d)`. -/
structure SpanCohIso {F G : J ⥤ SSet.{u}} {T : SSet.{u}} (τ : F ⟶ (Functor.const J).obj T)
    (ρ : F ⟶ G) (n : ℕ) : Prop where
  surj : ∀ c : H k T n, ∃ (j : J) (d : H k (G.obj j) n),
    Hmap k (ρ.app j) n d = Hmap k (τ.app j) n c
  inj : ∀ (j : J) (d : H k (G.obj j) n), Hmap k (ρ.app j) n d = 0 →
    ∃ (j' : J) (f : j' ⟶ j), Hmap k (G.map f) n d = 0

variable {k}

/-- Naturality of `α^*` in the index. -/
theorem Hmap_app_map {F G : J ⥤ SSet.{u}} (α : F ⟶ G) {j j' : J} (f : j' ⟶ j) (n : ℕ)
    (d : H k (G.obj j) n) :
    Hmap k (α.app j') n (Hmap k (G.map f) n d) = Hmap k (F.map f) n (Hmap k (α.app j) n d) := by
  rw [← Hmap_comp_apply, ← Hmap_comp_apply, α.naturality]

/-- Pullback along a map into a constant diagram. -/
theorem Hmap_const_map {F : J ⥤ SSet.{u}} {T : SSet.{u}} (τ : F ⟶ (Functor.const J).obj T)
    {j j' : J} (f : j' ⟶ j) (n : ℕ) (c : H k T n) :
    Hmap k (F.map f) n (Hmap k (τ.app j) n c) = Hmap k (τ.app j') n c := by
  rw [← Hmap_comp_apply, τ.naturality]
  rfl

/-- **Pro-cohomology isomorphisms of `ρ` versus the span comparison**, for a cofiltered index and
objectwise cohomology isomorphisms `τ_j`. -/
theorem proCohIso_iff_spanCohIso [IsCofiltered J] {F G : J ⥤ SSet.{u}} {T : SSet.{u}}
    (τ : F ⟶ (Functor.const J).obj T) (ρ : F ⟶ G) (n : ℕ)
    (hτ : ∀ j, Function.Bijective (Hmap k (τ.app j) n)) :
    ProCohIso k ρ n ↔ SpanCohIso k τ ρ n := by
  constructor
  · intro h
    refine ⟨fun c => ?_, h.inj⟩
    let j₀ : J := IsCofiltered.nonempty.some
    obtain ⟨j', f, d, hd⟩ := h.surj j₀ (Hmap k (τ.app j₀) n c)
    exact ⟨j', d, hd.trans (Hmap_const_map τ f n c)⟩
  · intro h
    refine ⟨fun j c => ?_, h.inj⟩
    obtain ⟨c₀, rfl⟩ := (hτ j).2 c
    obtain ⟨j₁, d, hd⟩ := h.surj c₀
    refine ⟨IsCofiltered.min j j₁, IsCofiltered.minToLeft j j₁,
      Hmap k (G.map (IsCofiltered.minToRight j j₁)) n d, ?_⟩
    rw [Hmap_app_map, hd, Hmap_const_map, Hmap_const_map]

end ConstCoh

end StableAdams.EtaleHomotopyType
