module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive-degree classes vanish near the fibres of a proper map with finite fibres

Let `π : T → Y` be a proper map with finite fibres from a Hausdorff space to a metric space, such
that every point of `T` has arbitrarily small acyclic open neighbourhoods. For any base point `y`,
every class of positive degree on `T` vanishes on `π⁻¹ B(y, ε)` for some `ε > 0`. The finitely many
points of the fibre have pairwise disjoint acyclic open neighbourhoods (Hausdorff separation), their
union `W` contains `π⁻¹ B(y, ε)` for small `ε` (properness), and a positive-degree class on a space
covered by finitely many pairwise disjoint acyclic opens is zero (fibres of the index map to a
discrete set, `eq_zero_of_fibres`). For the points of a finite-type `ℂ`-algebra, the acyclic
neighbourhoods are those of `exists_acyclic_open_nbhd`.

* **`eq_zero_of_disjoint_acyclic`**;
* **`proper_base_germ_zero`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **A positive-degree class on a space covered by finitely many pairwise disjoint acyclic opens vanishes.** -/
theorem eq_zero_of_disjoint_acyclic (k : Type) [Field k] {T : TopCat.{0}} {ι : Type} (N : ι → Set T)
    (hN : ∀ i, IsOpen (N i)) (hdisj : Pairwise (Function.onFun Disjoint N)) (hcov : ∀ x, ∃ i, x ∈ N i)
    {m : ℕ} (hac : ∀ i (c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (N i))) (m + 1)), c' = 0)
    (c : ConstCoh.H k (TopCat.toSSet.obj T) (m + 1)) : c = 0 := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  choose κ0 hκ0 using hcov
  have hfib : ∀ i, κ0 ⁻¹' {i} = N i := fun i => by
    ext x
    constructor
    · rintro rfl; exact hκ0 x
    · intro hx
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (hκ0 x) hx
  let κ : C(T, ι) := ⟨κ0, continuous_discrete_rng.2 fun i => by rw [hfib i]; exact hN i⟩
  refine eq_zero_of_fibres k κ c fun i => ?_
  exact constCoh_eq_zero_of_homeo k (Homeomorph.setCongr (hfib i)) (m + 1) (hac i) _

/-- **Generic germ vanishing over the base of a proper finite-fibred map** whose source points have arbitrarily
small acyclic open neighbourhoods. -/
theorem proper_base_germ_zero (k : Type) [Field k] {T : TopCat.{0}} [T2Space T] {Y : Type} [MetricSpace Y]
    (π : T → Y) (hπ : IsProperMap π) (hfin : ∀ y, (π ⁻¹' {y}).Finite)
    (hac : ∀ (x : T) (O : Set T), IsOpen O → x ∈ O → ∃ N : Set T, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ (n : ℕ) (c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1)), c' = 0)
    (y : Y) {m : ℕ} (c : ConstCoh.H k (TopCat.toSSet.obj T) (m + 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ConstCoh.Hmap k (TopCat.toSSet.map (inclU (π ⁻¹' Metric.ball y ε))) (m + 1) c = 0 := by
  classical
  obtain ⟨U, hU, hUd⟩ := (hfin y).t2_separation
  have hN : ∀ χ : π ⁻¹' {y}, ∃ N : Set T, IsOpen N ∧ χ.1 ∈ N ∧ N ⊆ U χ.1 ∧
      ∀ (n : ℕ) (c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1)), c' = 0 := fun χ =>
    hac χ.1 (U χ.1) (hU χ.1).2 (hU χ.1).1
  choose N hNo hNχ hNU hNac using hN
  let W : Set T := ⋃ χ : π ⁻¹' {y}, N χ
  have hWo : IsOpen W := isOpen_iUnion hNo
  have hFW : π ⁻¹' {y} ⊆ W := fun χ hχ => mem_iUnion.2 ⟨⟨χ, hχ⟩, hNχ _⟩
  have hcl : IsClosed (π '' Wᶜ) := hπ.isClosedMap _ hWo.isClosed_compl
  have hy : y ∉ π '' Wᶜ := by
    rintro ⟨χ, hχ, hχy⟩; exact hχ (hFW hχy)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl y hy
  refine ⟨ε, hε, ?_⟩
  have hPW : π ⁻¹' Metric.ball y ε ⊆ W := fun χ hχ => by
    by_contra hχW
    exact hball hχ ⟨χ, hχW, rfl⟩
  have hcW : ConstCoh.Hmap k (TopCat.toSSet.map (inclU W)) (m + 1) c = 0 := by
    refine eq_zero_of_disjoint_acyclic k (T := TopCat.of W) (fun χ : π ⁻¹' {y} => {x : TopCat.of W | x.1 ∈ N χ})
      (fun χ => (hNo χ).preimage continuous_subtype_val) ?_ ?_ (fun χ c' => ?_)
      (ConstCoh.Hmap k (TopCat.toSSet.map (inclU W)) (m + 1) c)
    · intro a b hab
      refine Set.disjoint_left.2 fun x hxa hxb => ?_
      have h1 : x.1 ∈ U a.1 := hNU a hxa
      have h2 : x.1 ∈ U b.1 := hNU b hxb
      exact Set.disjoint_left.1 (hUd a.2 b.2 (fun h => hab (Subtype.ext h))) h1 h2
    · intro x
      obtain ⟨χ, hχ⟩ := mem_iUnion.1 x.2
      exact ⟨χ, hχ⟩
    · let e : {x : TopCat.of W | x.1 ∈ N χ} ≃ₜ N χ :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun z => ⟨⟨z.1, mem_iUnion.2 ⟨χ, z.2⟩⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact constCoh_eq_zero_of_homeo k e (m + 1) (hNac χ m) c'
  rw [inclU_eq_comp hPW, Functor.map_comp, ConstCoh.Hmap_comp_apply, hcW, map_zero]

variable {d : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
