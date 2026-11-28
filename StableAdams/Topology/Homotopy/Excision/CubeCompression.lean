/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.BasepointChange
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk

@[expose] public section

/-!
# Compressing cubes from relative connectivity

Let `(A, A ∩ B, c)` be the source pair of a triad, with `A ∩ B` path connected, and suppose the
cubical relative homotopy set `π_{i+1}(A, A ∩ B, c)` is trivial. Then every map of cube pairs
`(I^L, ∂I^L) → (A, A ∩ B)` with `|L| = i + 1` is homotopic, relative to `∂I^L` and through maps into
`A`, to a map into `A ∩ B` (`exists_compress_cube`). If `A` is path connected, every point of
`A` is joined to the basepoint `c ∈ A ∩ B` by a path in `A` (`exists_compress_point`).

* `interIn A B ⊆ A` is `A ∩ B` read inside `A`, and `srcPair_hom`, `srcPair_inv` identify
  `(A, A ∩ B, c)` with `(A, interIn A B, c)` in the form `TopPair.ofSubset` used by
  `exists_homotopicRel_range_subset_of_subsingleton`.
* `subsingleton_interIn`: triviality at `c` gives triviality at every basepoint of `A ∩ B`, by the
  basepoint change `subsingleton_relHomotopyGroup_of_joined`.
* `exists_homotopicRel_cube`: the compression of a ball map from `Relative.Disk`, read on the cube
  `I^L` through `cubeHomeomorphClosedBall`.
-/

noncomputable section

open Set Metric Topology CategoryTheory TauCeti
open scoped unitInterval Topology.Homotopy

universe u

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

section Transport

variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]

/-- Homotopy relative to a set, transported along a homeomorphism of the domain. -/
theorem homotopicRel_comp_homeomorph (e : P ≃ₜ Q) {f g : C(Q, Y)} {S : Set Q}
    (h : f.HomotopicRel g S) :
    (f.comp (e : C(P, Q))).HomotopicRel (g.comp (e : C(P, Q))) (e ⁻¹' S) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun q => H (q.1, e q.2)
           continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
           map_zero_left := fun x => H.apply_zero (e x)
           map_one_left := fun x => H.apply_one (e x)
           prop' := fun t x hx => H.eq_fst t hx }⟩

end Transport

/-- The boundary of the cube is preserved by reindexing the coordinates. -/
theorem piCongrLeft_mem_boundary {L L' : Type*} (e : L ≃ L') (y : I^L) :
    (Homeomorph.piCongrLeft (Y := fun _ : L' => I) e y) ∈ Cube.boundary L' ↔ y ∈ Cube.boundary L := by
  simp only [Cube.boundary, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    have := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : L' => I) e y (e.symm j)
    rw [e.apply_symm_apply] at this
    rwa [← this]
  · rintro ⟨l, hl⟩
    refine ⟨e l, ?_⟩
    rwa [Homeomorph.piCongrLeft_apply_apply (Y := fun _ : L' => I) e y l]

/-- **Compression of cube maps.** If `π_{i+1}(Y, B, b)` is trivial for every `b ∈ B`, every map
`(I^L, ∂I^L) → (Y, B)` with `|L| = i + 1` is homotopic relative to `∂I^L` to a map into `B`. -/
theorem exists_homotopicRel_cube {L : Type*} [Fintype L] {Y : TopCat.{u}} {B : Set Y} {i : ℕ}
    (hL : Fintype.card L = i + 1)
    (h : ∀ b : B, Subsingleton (RelHomotopyGroup (Fin i) (subPair B b)))
    (g : C(I^L, Y)) (hg : MapsTo g (Cube.boundary L) B) :
    ∃ g' : C(I^L, Y), g.HomotopicRel g' (Cube.boundary L) ∧ range g' ⊆ B := by
  let e₁ : (I^L) ≃ₜ (I^(Fin (i + 1))) :=
    Homeomorph.piCongrLeft (Y := fun _ : Fin (i + 1) => I) (Fintype.equivFinOfCardEq hL)
  let E : (I^L) ≃ₜ closedBall (0 : Fin (i + 1) → ℝ) 1 :=
    e₁.trans (cubeHomeomorphClosedBall (Fin (i + 1)))
  have hE (y : I^L) : (E y : Fin (i + 1) → ℝ) ∈ sphere 0 1 ↔ y ∈ Cube.boundary L := by
    rw [mem_sphere_zero_iff_norm]
    change ‖(cubeHomeomorphClosedBall (Fin (i + 1)) (e₁ y) : Fin (i + 1) → ℝ)‖ = 1 ↔ _
    rw [norm_cubeHomeomorphClosedBall_eq_one_iff]
    exact piCongrLeft_mem_boundary _ y
  obtain ⟨g'', hrel, hg''⟩ := exists_homotopicRel_range_subset_of_subsingleton h
    (g.comp (E.symm : C(closedBall (0 : Fin (i + 1) → ℝ) 1, I^L)))
    (fun x hx => hg ((hE _).1 (by
      have h1 : E (E.symm x) = x := E.apply_symm_apply x
      change ((E (E.symm x) : closedBall (0 : Fin (i + 1) → ℝ) 1) : Fin (i + 1) → ℝ) ∈ sphere 0 1
      rw [h1]; exact hx)))
  refine ⟨g''.comp (E : C(I^L, _)), ?_, ?_⟩
  · have := homotopicRel_comp_homeomorph E hrel
    have hS : (E ⁻¹' {x | (x : Fin (i + 1) → ℝ) ∈ sphere 0 1}) = Cube.boundary L := by
      ext y; exact hE y
    rw [hS] at this
    convert this using 1
    ext y; simp
  · rintro _ ⟨y, rfl⟩
    exact hg'' ⟨_, rfl⟩

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- `A ∩ B` read inside `A`. -/
def interIn (A B : Set X) : Set (TopCat.of ↥A) := {a | (a : X) ∈ B}

/-- `A ∩ B` and `interIn A B` are homeomorphic. -/
def interInHomeo : ↥(A ∩ B) ≃ₜ ↥(interIn A B) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The source pair in `TopPair.ofSubset` form. -/
abbrev srcSubPair (c : ↥(A ∩ B)) : BasedTopPair.{u} := subPair (interIn A B) (interInHomeo c)

/-- `(A, A ∩ B, c) ⟶ (A, interIn A B, c)`. -/
def srcPair_hom (c : ↥(A ∩ B)) : srcPair A B c ⟶ srcSubPair c :=
  ⟨TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, by fun_prop⟩) (by ext; rfl),
    rfl⟩

/-- `(A, interIn A B, c) ⟶ (A, A ∩ B, c)`. -/
def srcPair_inv (c : ↥(A ∩ B)) : srcSubPair c ⟶ srcPair A B c :=
  ⟨TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun y => ⟨y.1.1, y.1.2, y.2⟩, by fun_prop⟩)
    (by ext; rfl), rfl⟩

theorem srcPair_inv_hom (c : ↥(A ∩ B)) : srcPair_inv c ≫ srcPair_hom c = 𝟙 _ :=
  BasedTopPair.hom_ext (TopPair.hom_ext_of_fst _ (by
    simp only [BasedTopPair.comp_toTopPairHom, BasedTopPair.id_toTopPairHom]
    rfl))

/-- Triviality transfers from the source pair to its `ofSubset` form. -/
theorem subsingleton_srcSubPair {c : ↥(A ∩ B)} {N : Type*}
    (h : Subsingleton (RelHomotopyGroup N (srcPair A B c))) :
    Subsingleton (RelHomotopyGroup N (srcSubPair c)) := by
  refine ⟨fun x y => ?_⟩
  have hx : RelHomotopyGroup.map (srcPair_hom c) (RelHomotopyGroup.map (srcPair_inv c) x) = x := by
    rw [RelHomotopyGroup.map_map, srcPair_inv_hom, RelHomotopyGroup.map_id, id]
  have hy : RelHomotopyGroup.map (srcPair_hom c) (RelHomotopyGroup.map (srcPair_inv c) y) = y := by
    rw [RelHomotopyGroup.map_map, srcPair_inv_hom, RelHomotopyGroup.map_id, id]
  rw [← hx, ← hy, Subsingleton.elim (RelHomotopyGroup.map (srcPair_inv c) x)
    (RelHomotopyGroup.map (srcPair_inv c) y)]

/-- **Triviality at every basepoint of `A ∩ B`**, from triviality at `c` and path connectedness. -/
theorem subsingleton_interIn {c : ↥(A ∩ B)} (hC : IsPathConnected (A ∩ B)) {i : ℕ}
    (h : Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c))) (b : ↥(interIn A B)) :
    Subsingleton (RelHomotopyGroup (Fin i) (subPair (interIn A B) b)) := by
  have hc := subsingleton_srcSubPair h
  refine subsingleton_relHomotopyGroup_of_joined (c := interInHomeo c) ?_ hc
  have hj : JoinedIn (A ∩ B) (interInHomeo.symm b : X) (c : X) :=
    hC.joinedIn _ (interInHomeo.symm b).2 _ c.2
  have hj' : Joined (interInHomeo.symm b) c := hj.joined_subtype
  have := hj'.map interInHomeo.continuous
  simpa using this

/-- **Compression of cube maps into `A ∩ B`.** Let `A ∩ B` be path connected and
`π_{i+1}(A, A ∩ B, c)` trivial. Every map `g : I^L → X` with values in `A`, sending `∂I^L` into
`A ∩ B`, with `|L| = i + 1`, is homotopic relative to `∂I^L`, through maps into `A`, to a map into
`A ∩ B`. -/
theorem exists_compress_cube {L : Type*} [Fintype L] {c : ↥(A ∩ B)} (hC : IsPathConnected (A ∩ B))
    {i : ℕ} (hL : Fintype.card L = i + 1) (h : Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (g : C(I^L, X)) (hgA : ∀ y, g y ∈ A) (hgB : ∀ y ∈ Cube.boundary L, g y ∈ B) :
    ∃ H : C(I × (I^L), X), (∀ y, H (0, y) = g y) ∧ (∀ t y, y ∈ Cube.boundary L → H (t, y) = g y) ∧
      (∀ z, H z ∈ A) ∧ ∀ y, H (1, y) ∈ A ∩ B := by
  let gA : C(I^L, TopCat.of ↥A) := ⟨fun y => ⟨g y, hgA y⟩, by fun_prop⟩
  obtain ⟨g', ⟨F⟩, hg'⟩ := exists_homotopicRel_cube (Y := TopCat.of ↥A) (B := interIn A B) hL
    (subsingleton_interIn hC h) gA (fun y hy => hgB y hy)
  refine ⟨⟨fun z => ((F z : ↥A) : X), by fun_prop⟩, fun y => ?_, fun t y hy => ?_, fun z => (F z).2,
    fun y => ⟨(F (1, y)).2, ?_⟩⟩
  · change ((F (0, y) : ↥A) : X) = g y
    rw [F.apply_zero]; rfl
  · change ((F (t, y) : ↥A) : X) = g y
    rw [F.eq_fst t hy]; rfl
  · change ((F (1, y) : ↥A) : X) ∈ B
    rw [F.apply_one]
    exact hg' ⟨y, rfl⟩

/-- **Compression of points.** If `A` is path connected and `c ∈ A ∩ B`, every point of `A` is
joined to `A ∩ B` by a path in `A`. -/
theorem exists_compress_point (hA : IsPathConnected A) (c : ↥(A ∩ B)) {x : X} (hx : x ∈ A) :
    ∃ γ : Path x (c : X), ∀ t, γ t ∈ A :=
  let h := hA.joinedIn x hx c c.2.1
  ⟨h.somePath, h.somePath_mem⟩

end StableAdams.PLocalPicardGroup.HomotopyExcision
