/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all TauCeti.Topology.PiCurry
public import StableAdams.Topology.Homotopy.Excision.Grid.CellCoordinates
public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.Grid.CellCompression
import StableAdams.Topology.Homotopy.Excision.PathShortening
import StableAdams.Topology.Homotopy.Excision.Grid.Preparation

@[expose] public section

/-!
# Homotopy excision for excisive triads (Blakers–Massey)

Let `X` be a space with subsets `A, B` whose interiors cover `X`, and let `c ∈ A ∩ B`. Suppose `A`, `B` and
`A ∩ B` are path connected. Suppose also that the cubical relative homotopy sets
`π_{i+1}(A, A ∩ B, c)` are trivial for `i < m` and `π_{i+1}(B, B ∩ A, c)` are trivial for
`i < n`, i.e. `(A, A ∩ B)` is `m`-connected and `(B, A ∩ B)` is `n`-connected. Then the literal
inclusion-induced map
`RelHomotopyGroup.map (N := Fin j) (inclHom A B c) : π_{j+1}(A, A ∩ B, c) → π_{j+1}(X, B, c)` is

* surjective for `j + 1 ≤ m + n` (`excision_surjective`);
* injective for `j + 1 < m + n` (`excision_injective`);
* bijective for `j + 1 < m + n` (`excision_bijective`).

`excision_diagonal_bijective` gives the diagonal case `m = n ≥ 1`: bijective for `j ≤ 2n - 2`.

The proof is D. Puppe's (tom Dieck, *Algebraic Topology*, §6.9). A relative cube (and, for injectivity, a homotopy of
relative cubes) is read on a cube `I^M`. Subdivide `I^M` finely so that every cell lands in `A` or
in `B` (`exists_grid_labels`), then deform by the preparation theorem (`exists_prepared`): the parameters of
the paths leaving `B` lie in the closed set of points with at least `m + 1` coordinates in the lower bands,
and those leaving `A` in the closed set with at least `n + 1` coordinates in the upper bands. In
the stated range, the projections of these sets forgetting the path coordinate are disjoint
(`band_count`), and the final step (`exists_homotopic_map_of_separated`, `homotopic_of_separated`)
concludes.
-/

noncomputable section

open Set CategoryTheory TauCeti StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

section Counting

variable {K : ℕ} {M : Type*} [Fintype M] [DecidableEq M]

theorem isGrid_zero : IsGrid K 0 := ⟨0, by simp⟩

theorem isGrid_one (hK : 0 < K) : IsGrid K 1 :=
  ⟨⟨K, by omega⟩, by
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    simp [this]⟩

omit [Fintype M] [DecidableEq M] in
/-- The carrier of `x` keeps every grid coordinate of `x`. -/
theorem carrier_coord (hK : 0 < K) {x : I^M} {i : M} (hg : IsGrid K (x i)) {z : I^M}
    (hz : z ∈ cellSet (carrier hK x)) : z i = x i := by
  classical
  have h1 := (hz i).1; have h2 := (hz i).2
  unfold carrier at h1 h2
  simp only [hg, ↓reduceDIte, Seg.lo_vert, Seg.hi_vert] at h1 h2
  apply Subtype.ext
  rw [hg.choose_spec]
  exact le_antisymm h2 h1

/-- **The counting argument.** If `x` and `x'` agree off the coordinate `i₀`, `x` has at least `m + 1`
coordinates in the lower bands and `x'` at least `n + 1` in the upper bands, then `m + n + 1 ≤ |M|`. -/
theorem band_count (hK : 0 < K) (i₀ : M) {x x' : I^M} (hx : ∀ i, i ≠ i₀ → x i = x' i) {m n : ℕ}
    (h1 : m + 1 ≤ bandNum K (1 / 8) (3 / 8) x) (h2 : n + 1 ≤ bandNum K (5 / 8) (7 / 8) x') :
    m + n + 1 ≤ Fintype.card M := by
  classical
  let S₁ := Finset.univ.filter fun i => (x i : ℝ) ∈ bandSet K (1 / 8) (3 / 8)
  let S₂ := Finset.univ.filter fun i => (x' i : ℝ) ∈ bandSet K (5 / 8) (7 / 8)
  have hS₁ : m + 1 ≤ S₁.card := h1
  have hS₂ : n + 1 ≤ S₂.card := h2
  have hd : Disjoint (S₁.erase i₀) (S₂.erase i₀) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_erase] at hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hi1 hi2
    rw [hx i hi1.1] at hi1
    exact Set.disjoint_left.1 (disjoint_bandSet hK) hi1.2 hi2.2
  have hsub : S₁.erase i₀ ∪ S₂.erase i₀ ⊆ Finset.univ.erase i₀ := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase] at hi
    rw [Finset.mem_erase]
    rcases hi with h | h
    · exact ⟨h.1, Finset.mem_univ _⟩
    · exact ⟨h.1, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at this
  have e1 := Finset.pred_card_le_card_erase (s := S₁) (a := i₀)
  have e2 := Finset.pred_card_le_card_erase (s := S₂) (a := i₀)
  have hM : 1 ≤ Fintype.card M := Fintype.card_pos_iff.2 ⟨i₀⟩
  omega

omit [Fintype M] [DecidableEq M] in
/-- The image of a closed subset of the cube under a continuous map to a Hausdorff space is closed. -/
theorem isClosed_image_cube {Z : Type*} [TopologicalSpace Z] [T2Space Z] {S : Set (I^M)}
    (hS : IsClosed S) {π : (I^M) → Z} (hπ : Continuous π) : IsClosed (π '' S) :=
  (hS.isCompact.image hπ).isClosed

end Counting

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- The splitting `I^(Option N) ≃ₜ I × I^N`. -/
abbrev splitCube (N : Type*) : (I^(Option N)) ≃ₜ I × (I^N) :=
  piOptionEquivProdHomeomorph fun _ => I

/-- The splitting `I^(Option (Option N)) ≃ₜ I × (I × I^N)`. -/
abbrev splitCube₂ (N : Type*) : (I^(Option (Option N))) ≃ₜ I × (I × (I^N)) :=
  (splitCube (Option N)).trans ((Homeomorph.refl I).prodCongr (splitCube N))

/-- **Homotopy excision: surjectivity.** -/
theorem excision_surjective (c : ↥(A ∩ B)) (hAB : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hC : IsPathConnected (A ∩ B)) {m n : ℕ}
    (hconnA : ∀ i < m, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (hconnB : ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair B A ⟨c.1, c.2.2, c.2.1⟩)))
    {j : ℕ} (hj : j + 1 ≤ m + n) :
    Function.Surjective (RelHomotopyGroup.map (N := Fin j) (inclHom A B c)) := by
  classical
  intro z
  obtain ⟨Ψ₀, rfl⟩ := RelHomotopyGroup.mk_surjective z
  let e := splitCube (Fin j)
  let ψ₀ : C(I × (I^(Fin j)), X) := Ψ₀.1
  let f₀ : C(I^(Option (Fin j)), X) := ψ₀.comp (e : C(I^(Option (Fin j)), I × (I^(Fin j))))
  have hf₀ (x : I^(Option (Fin j))) : f₀ x = Ψ₀ (x none, fun i => x (some i)) := rfl
  obtain ⟨K, hK, hlab⟩ := exists_grid_labels hAB f₀
  obtain ⟨g, F, hF, hgB, hgA⟩ := exists_prepared (p := m) (q := n) hK c hA hB hC hconnA hconnB f₀ hlab
  -- The open box `{s = 1} ∪ {t ∈ ∂}` and the face `{s = 0}` are unions of carriers.
  have hJ (x : I^(Option (Fin j))) (hx : x none = 1 ∨ (fun i => x (some i)) ∈ Cube.boundary (Fin j)) :
      cellSet (carrier hK x) ⊆ f₀ ⁻¹' (A ∩ B) := by
    intro z hz
    rw [mem_preimage, hf₀]
    have : Ψ₀ (z none, fun i => z (some i)) = (c : X) := by
      refine Ψ₀.2.2 _ _ ?_
      rcases hx with h | ⟨i, hi⟩
      · left; rw [carrier_coord hK (by rw [h]; exact isGrid_one hK) hz, h]
      · right; refine ⟨i, ?_⟩
        change x (some i) = 0 ∨ x (some i) = 1 at hi
        rcases hi with hi | hi
        · left; change z (some i) = 0; rw [carrier_coord hK (by rw [hi]; exact isGrid_zero) hz, hi]
        · right; change z (some i) = 1; rw [carrier_coord hK (by rw [hi]; exact isGrid_one hK) hz, hi]
    rw [this]; exact c.2
  have hJ' (x : I^(Option (Fin j))) (hx : x none = 1 ∨ (fun i => x (some i)) ∈ Cube.boundary (Fin j)) :
      f₀ x = c := by
    rw [hf₀]; exact Ψ₀.2.2 _ _ hx
  have hface (x : I^(Option (Fin j))) (hx : x none = 0) : cellSet (carrier hK x) ⊆ f₀ ⁻¹' B := by
    intro z hz
    rw [mem_preimage, hf₀, carrier_coord hK (by rw [hx]; exact isGrid_zero) hz, hx]
    exact (mem_range_tgtPair_map c _).1 (RelGenLoop.apply_zero_mem_range Ψ₀ _)
  -- The prepared map, read back on `I × I^j`, and the prepared homotopy.
  let Fe : C(I × (I × (I^(Fin j))), X) :=
    ⟨fun q => F (q.1, e.symm q.2), F.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))⟩
  have hFe (τ : I) (s : I) (t : I^(Fin j)) : Fe (τ, (s, t)) = F (τ, e.symm (s, t)) := rfl
  have hesymm_none (s : I) (t : I^(Fin j)) : e.symm (s, t) none = s := rfl
  have hesymm_some (s : I) (t : I^(Fin j)) (i : Fin j) : e.symm (s, t) (some i) = t i := rfl
  have hFface (τ : I) (t : I^(Fin j)) : Fe (τ, (0, t)) ∈ B := by
    rw [hFe]; exact hF.2.1 τ _ (hface _ (hesymm_none 0 t))
  have hFc (τ : I) (s : I) (t : I^(Fin j)) (hst : s = 1 ∨ t ∈ Cube.boundary (Fin j)) :
      Fe (τ, (s, t)) = c := by
    rw [hFe, hF.2.2 τ _ (hJ _ hst)]
    exact hJ' _ hst
  let ψ₁ : C(I × (I^(Fin j)), X) := ⟨fun y => g (e.symm y), g.continuous.comp e.symm.continuous⟩
  have hψ₁ (y : I × (I^(Fin j))) : ψ₁ y = Fe (1, y) := by
    change g (e.symm y) = F (1, e.symm y); rw [F.apply_one]
  let Ψ₁ : RelGenLoop (Fin j) (tgtPair A B c) := tgtLoop c ψ₁
    (fun t => by rw [hψ₁]; exact hFface 1 t) (fun s t hst => by rw [hψ₁]; exact hFc 1 s t hst)
  have hΨ : RelGenLoop.Homotopic Ψ₀ Ψ₁ :=
    homotopic_tgt_of c Fe (fun y => by
      obtain ⟨s, t⟩ := y
      rw [hFe, F.apply_zero]; rfl) (fun y => (hψ₁ y).symm) hFface hFc
  -- The closed separating sets.
  let π : (I^(Option (Fin j))) → (I^(Fin j)) := fun x i => x (some i)
  have hπ : Continuous π := continuous_pi fun i => continuous_apply (some i)
  let P := π '' {x | n + 1 ≤ bandNum K (5 / 8) (7 / 8) x}
  let Q := π '' {x | m + 1 ≤ bandNum K (1 / 8) (3 / 8) x}
  have hP : IsClosed P := isClosed_image_cube (isClosed_bandNum_ge K _ _ _) hπ
  have hQ : IsClosed Q := isClosed_image_cube (isClosed_bandNum_ge K _ _ _) hπ
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro t ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have := band_count hK none (x := x') (x' := x) (fun i hi => by
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hi
      exact congrFun hxx' i) hx' hx
    simp only [Fintype.card_option, Fintype.card_fin] at this
    omega
  obtain ⟨q, hq⟩ := exists_homotopic_map_of_separated c Ψ₁ hP hQ hPQ
    (fun s t h => ⟨e.symm (s, t), hgA _ h, rfl⟩) (fun s t h => ⟨e.symm (s, t), hgB _ h, rfl⟩)
  exact ⟨RelHomotopyGroup.mk q, by
    rw [RelHomotopyGroup.map_mk]
    exact RelHomotopyGroup.mk_eq_mk.2 (hq.trans hΨ.symm)⟩

/-- **Homotopy excision: injectivity.** -/
theorem excision_injective (c : ↥(A ∩ B)) (hAB : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hC : IsPathConnected (A ∩ B)) {m n : ℕ}
    (hconnA : ∀ i < m, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (hconnB : ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair B A ⟨c.1, c.2.2, c.2.1⟩)))
    {j : ℕ} (hj : j + 1 < m + n) :
    Function.Injective (RelHomotopyGroup.map (N := Fin j) (inclHom A B c)) := by
  classical
  intro z₀ z₁ hz
  obtain ⟨q₀, rfl⟩ := RelHomotopyGroup.mk_surjective z₀
  obtain ⟨q₁, rfl⟩ := RelHomotopyGroup.mk_surjective z₁
  rw [RelHomotopyGroup.map_mk, RelHomotopyGroup.map_mk, RelHomotopyGroup.mk_eq_mk] at hz
  obtain ⟨H⟩ := hz
  let e := splitCube₂ (Fin j)
  let ψ₀ : C(I × (I × (I^(Fin j))), X) := H.toContinuousMap
  let f₀ : C(I^(Option (Option (Fin j))), X) := ψ₀.comp (e : C(_, I × (I × (I^(Fin j)))))
  have hf₀ (x : I^(Option (Option (Fin j)))) :
      f₀ x = ψ₀ (x none, (x (some none), fun i => x (some (some i)))) := rfl
  -- Stage facts of the given homotopy `H` through relative cubes of `(X, B, c)`.
  have hHface (h : I) (t : I^(Fin j)) : ψ₀ (h, (0, t)) ∈ B :=
    (mem_range_tgtPair_map c _).1 ((RelGenLoop.mem_iff.1 (H.prop h)).1 t)
  have hHc (h s : I) (t : I^(Fin j)) (hst : s = 1 ∨ t ∈ Cube.boundary (Fin j)) :
      ψ₀ (h, (s, t)) = (c : X) := (RelGenLoop.mem_iff.1 (H.prop h)).2 s t hst
  have hH0 (y : I × (I^(Fin j))) : ψ₀ (0, y) = ((show ↥A from q₀ y) : X) := H.apply_zero y
  have hH1 (y : I × (I^(Fin j))) : ψ₀ (1, y) = ((show ↥A from q₁ y) : X) := H.apply_one y
  obtain ⟨K, hK, hlab⟩ := exists_grid_labels hAB f₀
  obtain ⟨g, F, hF, hgB, hgA⟩ := exists_prepared (p := m) (q := n) hK c hA hB hC hconnA hconnB f₀ hlab
  -- Carriers on the faces.
  have hJ (x : I^(Option (Option (Fin j))))
      (hx : x (some none) = 1 ∨ (fun i => x (some (some i))) ∈ Cube.boundary (Fin j)) :
      cellSet (carrier hK x) ⊆ f₀ ⁻¹' (A ∩ B) := by
    intro z hz
    rw [mem_preimage, hf₀]
    have : ψ₀ (z none, (z (some none), fun i => z (some (some i)))) = (c : X) := by
      refine hHc _ _ _ ?_
      rcases hx with h | ⟨i, hi⟩
      · left; rw [carrier_coord hK (i := some none) (by rw [h]; exact isGrid_one hK) hz, h]
      · right; refine ⟨i, ?_⟩
        change x (some (some i)) = 0 ∨ x (some (some i)) = 1 at hi
        rcases hi with hi | hi
        · left; change z (some (some i)) = 0
          rw [carrier_coord hK (i := some (some i)) (by rw [hi]; exact isGrid_zero) hz, hi]
        · right; change z (some (some i)) = 1
          rw [carrier_coord hK (i := some (some i)) (by rw [hi]; exact isGrid_one hK) hz, hi]
    rw [this]; exact c.2
  have hJ' (x : I^(Option (Option (Fin j))))
      (hx : x (some none) = 1 ∨ (fun i => x (some (some i))) ∈ Cube.boundary (Fin j)) :
      f₀ x = c := by
    rw [hf₀]; exact hHc _ _ _ hx
  have hface (x : I^(Option (Option (Fin j)))) (hx : x (some none) = 0) :
      cellSet (carrier hK x) ⊆ f₀ ⁻¹' B := by
    intro z hz
    rw [mem_preimage, hf₀, carrier_coord hK (i := some none) (by rw [hx]; exact isGrid_zero) hz, hx]
    exact hHface _ _
  have hend (x : I^(Option (Option (Fin j)))) (hx : x none = 0 ∨ x none = 1) :
      cellSet (carrier hK x) ⊆ f₀ ⁻¹' A := by
    intro z hz
    rw [mem_preimage, hf₀]
    rcases hx with hx | hx
    · rw [carrier_coord hK (i := none) (by rw [hx]; exact isGrid_zero) hz, hx, hH0]; exact (q₀ _).2
    · rw [carrier_coord hK (i := none) (by rw [hx]; exact isGrid_one hK) hz, hx, hH1]; exact (q₁ _).2
  have he_none (h s : I) (t : I^(Fin j)) : e.symm (h, (s, t)) none = h := rfl
  have he_s (h s : I) (t : I^(Fin j)) : e.symm (h, (s, t)) (some none) = s := rfl
  have he_t (h s : I) (t : I^(Fin j)) (i : Fin j) : e.symm (h, (s, t)) (some (some i)) = t i := rfl
  -- The prepared homotopy `Ψ₁ = g ∘ e⁻¹`.
  let Ψ₁ : C(I × (I × (I^(Fin j))), X) := ⟨fun q => g (e.symm q), g.continuous.comp e.symm.continuous⟩
  have hΨ₁ (h s : I) (t : I^(Fin j)) : Ψ₁ (h, (s, t)) = F (1, e.symm (h, (s, t))) := by
    change g _ = _; rw [F.apply_one]
  have hΨface (h : I) (t : I^(Fin j)) : Ψ₁ (h, (0, t)) ∈ B := by
    rw [hΨ₁]; exact hF.2.1 1 _ (hface _ (he_s h 0 t))
  have hΨc (h s : I) (t : I^(Fin j)) (hst : s = 1 ∨ t ∈ Cube.boundary (Fin j)) :
      Ψ₁ (h, (s, t)) = c := by
    rw [hΨ₁, hF.2.2 1 _ (hJ _ hst)]; exact hJ' _ hst
  -- The prepared ends, as relative cubes of the source pair, and their homotopies to `q₀`, `q₁`.
  have hendA (i : I) (hi : i = 0 ∨ i = 1) (τ s : I) (t : I^(Fin j)) :
      F (τ, e.symm (i, (s, t))) ∈ A := hF.1 τ _ (hend _ hi)
  let r (i : I) : C(I × (I^(Fin j)), X) := ⟨fun y => Ψ₁ (i, y), by fun_prop⟩
  have hrA (i : I) (hi : i = 0 ∨ i = 1) (y : I × (I^(Fin j))) : r i y ∈ A := by
    obtain ⟨s, t⟩ := y; change Ψ₁ (i, (s, t)) ∈ A; rw [hΨ₁]; exact hendA i hi 1 s t
  let q₀' := srcLoop c (r 0) (hrA 0 (.inl rfl)) (fun t => hΨface 0 t) (fun s t hst => hΨc 0 s t hst)
  let q₁' := srcLoop c (r 1) (hrA 1 (.inr rfl)) (fun t => hΨface 1 t) (fun s t hst => hΨc 1 s t hst)
  have hk (i : I) (hi : i = 0 ∨ i = 1) (qi : RelGenLoop (Fin j) (srcPair A B c))
      (hqi : ∀ y, ψ₀ (i, y) = ((show ↥A from qi y) : X)) (hr : ∀ hA' h0 h1,
        srcLoop c (r i) hA' h0 h1 = srcLoop c (r i) (hrA i hi) (fun t => hΨface i t)
          (fun s t hst => hΨc i s t hst)) :
      RelGenLoop.Homotopic qi (srcLoop c (r i) (hrA i hi) (fun t => hΨface i t)
        (fun s t hst => hΨc i s t hst)) := by
    refine homotopic_src_of c ⟨fun z => F (z.1, e.symm (i, z.2)), by fun_prop⟩
      (fun z => ?_) (fun y => ?_) (fun y => ?_) (fun τ t => ?_) (fun τ s t hst => ?_)
    · obtain ⟨τ, s, t⟩ := z; exact hendA i hi τ s t
    · obtain ⟨s, t⟩ := y
      change F (0, e.symm (i, (s, t))) = _
      rw [F.apply_zero, hf₀, ← hqi]; rfl
    · obtain ⟨s, t⟩ := y
      change F (1, e.symm (i, (s, t))) = Ψ₁ (i, (s, t))
      rw [hΨ₁]
    · change F (τ, e.symm (i, (0, t))) ∈ B
      exact hF.2.1 τ _ (hface _ (he_s i 0 t))
    · change F (τ, e.symm (i, (s, t))) = c
      rw [hF.2.2 τ _ (hJ _ hst)]; exact hJ' _ hst
  have k₀ : RelGenLoop.Homotopic q₀ q₀' := hk 0 (.inl rfl) q₀ hH0 (fun _ _ _ => rfl)
  have k₁ : RelGenLoop.Homotopic q₁ q₁' := hk 1 (.inr rfl) q₁ hH1 (fun _ _ _ => rfl)
  -- The closed separating sets in the parameters `(h, t)`.
  let π : (I^(Option (Option (Fin j)))) → I × (I^(Fin j)) := fun x => (x none, fun i => x (some (some i)))
  have hπ : Continuous π :=
    (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some (some i)))
  let P := π '' {x | n + 1 ≤ bandNum K (5 / 8) (7 / 8) x}
  let Q := π '' {x | m + 1 ≤ bandNum K (1 / 8) (3 / 8) x}
  have hP : IsClosed P := isClosed_image_cube (isClosed_bandNum_ge K _ _ _) hπ
  have hQ : IsClosed Q := isClosed_image_cube (isClosed_bandNum_ge K _ _ _) hπ
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have := band_count hK (some none) (x := x') (x' := x) (fun i hi => by
      rcases i with _ | i
      · exact congrArg Prod.fst hxx'
      · rcases i with _ | i
        · exact absurd rfl hi
        · exact congrFun (congrArg Prod.snd hxx') i) hx' hx
    simp only [Fintype.card_option, Fintype.card_fin] at this
    omega
  have hsep := homotopic_of_separated c Ψ₁ hΨface hΨc q₀' q₁' (fun y => rfl) (fun y => rfl) hP hQ hPQ
    (fun h s t hn => ⟨e.symm (h, (s, t)), hgA _ (by rwa [hΨ₁, F.apply_one] at hn), rfl⟩)
    (fun h s t hn => ⟨e.symm (h, (s, t)), hgB _ (by rwa [hΨ₁, F.apply_one] at hn), rfl⟩)
  exact RelHomotopyGroup.mk_eq_mk.2 ((k₀.trans hsep).trans k₁.symm)

/-- **Homotopy excision: bijectivity.** -/
theorem excision_bijective (c : ↥(A ∩ B)) (hAB : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hC : IsPathConnected (A ∩ B)) {m n : ℕ}
    (hconnA : ∀ i < m, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (hconnB : ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair B A ⟨c.1, c.2.2, c.2.1⟩)))
    {j : ℕ} (hj : j + 1 < m + n) :
    Function.Bijective (RelHomotopyGroup.map (N := Fin j) (inclHom A B c)) :=
  ⟨excision_injective c hAB hA hB hC hconnA hconnB hj,
    excision_surjective c hAB hA hB hC hconnA hconnB hj.le⟩

/-- **The diagonal case** `m = n`: bijective for `j ≤ 2n - 2`. -/
theorem excision_diagonal_bijective (c : ↥(A ∩ B)) (hAB : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hC : IsPathConnected (A ∩ B)) {n : ℕ}
    (hn : 1 ≤ n)
    (hconnA : ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (hconnB : ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair B A ⟨c.1, c.2.2, c.2.1⟩)))
    {j : ℕ} (hj : j ≤ 2 * n - 2) :
    Function.Bijective (RelHomotopyGroup.map (N := Fin j) (inclHom A B c)) :=
  excision_bijective c hAB hA hB hC hconnA hconnB (by omega)

end StableAdams.PLocalPicardGroup.HomotopyExcision
