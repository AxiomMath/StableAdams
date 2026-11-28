module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.CellPair
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The boundary of a cell, decomposed along its faces

Let `f : X ⟶ Y` be a morphism of simplicial sets and `ν` a nondegenerate `(d + 1)`-simplex of `Y`.
Recall that `Yν = fibre f ν` is the pullback of `f` along the
characteristic map of `ν`, that `∂Yν = fibreBoundary f ν` is the preimage of `∂Δ[d + 1]`, and that
`fil f d` is the preimage of the `d`-skeleton of `Y`.

To compute the differential `d¹` of the skeletal filtration on the cell of `ν`, we factor the map
`H(∂Yν) ⟶ H(fil f (d + 1), fil f d)` through the relative homology of the pair `(W_ν ⊆ ∂Yν)`
(`fibreBotPair`), where `W_ν = fibreBot f ν` consists of the simplices `(x, α)` of `∂Yν` with `x` in
`fil f d` (`fibreBotToFil`).  A simplex of `Yν` is a pair `(x, α)` with `α` a simplex of `Δ[d + 1]`
and `f x = α^* ν`.

## Main results

* `fibreBot_le_fibreHorn`: if the `i`-th face `d_i ν` is nondegenerate, then `W_ν` is contained in
  the preimage `Y_{Λ_i}` of the horn `Λ[d + 1, i]`; this gives the morphism of pairs
  `fibreBotToHorn : (W_ν ⊆ ∂Yν) ⟶ (Y_{Λ_i} ⊆ ∂Yν)`.
* `faceInclusion`, `faceInclusion_bijective`: the relative simplices of `(W_ν ⊆ ∂Yν)` are the
  disjoint union, over the nondegenerate faces `d_j ν`, of the relative simplices of the cells
  `(∂Y_{d_j ν} ⊆ Y_{d_j ν})` (Eilenberg–Zilber: `(x, α)` with `x ∉ fil f d` and `α = β ≫ δ j` for a
  unique `j`, `β` surjective).  Hence `isColimitCofanFibreBotChainComplex` and
  `isColimitCofanFibreBotHomology`: the relative (chains and) homology of `(W_ν ⊆ ∂Yν)` is the
  direct sum of those of the cells of the nondegenerate faces.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open FiberTriv

section Combinatorics

/-- Two factorizations `β ≫ δ i = β' ≫ δ i'` through coface maps, with `β` an epimorphism, have
the same coface index and the same factor: the range of `β ≫ δ i` is exactly the complement of
`i`, while that of `β' ≫ δ i'` misses `i'`. -/
private lemma eq_of_epi_comp_δ_eq {m d : ℕ} {i i' : Fin (d + 2)} {β β' : ⦋m⦌ ⟶ ⦋d⦌} (hβ : Epi β)
    (h : β ≫ SimplexCategory.δ i = β' ≫ SimplexCategory.δ i') :
    i = i' ∧ β = β' := by
  have hi : i = i' := by
    by_contra hne
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    obtain ⟨l, rfl⟩ := SimplexCategory.epi_iff_surjective.1 hβ k
    have h1 := congrArg (fun θ => θ.toOrderHom l) h
    exact Fin.succAbove_ne i' (β'.toOrderHom l) (h1.symm.trans hk)
  subst hi
  exact ⟨rfl, (cancel_mono (SimplexCategory.δ i)).1 h⟩

/-- A simplex `α` of `Δ[d + 1]` which lies in the boundary but not in the horn `Λ[d + 1, i]` is
`β ≫ δ i` for an epimorphism `β`: it misses `i`, and covers everything else. -/
private lemma exists_epi_comp_δ_of_notMem_horn {m d : ℕ} (i : Fin (d + 2))
    (α : (Δ[d + 1] : SSet.{u}) _⦋m⦌) (hb : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom α))
    (hh : Set.range (SSet.stdSimplex.asOrderHom α) ∪ {i} = Set.univ) :
    ∃ β : ⦋m⦌ ⟶ ⦋d⦌, Epi β ∧ SSet.stdSimplex.objEquiv α = β ≫ SimplexCategory.δ i := by
  have h0 : ∀ k, SSet.stdSimplex.asOrderHom α k ≠ i := by
    intro k hk
    refine hb fun l => ?_
    rcases Set.eq_univ_iff_forall.1 hh l with hl | hl
    · exact hl
    · exact ⟨k, hk.trans hl.symm⟩
  obtain ⟨β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (SSet.stdSimplex.objEquiv α) i h0
  refine ⟨β, SimplexCategory.epi_iff_surjective.2 fun k => ?_, hβ⟩
  rcases Set.eq_univ_iff_forall.1 hh (i.succAbove k) with ⟨l, hl⟩ | hk
  · refine ⟨l, Fin.succAbove_right_injective (p := i) ?_⟩
    exact (congrArg (fun θ => θ.toOrderHom l) hβ).symm.trans hl
  · exact absurd (Set.mem_singleton_iff.1 hk) (Fin.succAbove_ne i k)

variable {Y : SSet.{u}}

/-- If `β^* τ` lies outside the `d`-skeleton, for a `d`-simplex `τ`, then `β` is an epimorphism:
otherwise `β` factors through a coface map and `β^* τ` is a degeneracy of a face of `τ`, of
dimension `< d`. -/
private lemma epi_of_map_notMem_skeleton {d m : ℕ} (τ : Y _⦋d⦌) (β : ⦋m⦌ ⟶ ⦋d⦌)
    (h : Y.map β.op τ ∉ (Y.skeleton d).obj (op ⦋m⦌)) : Epi β := by
  rw [SimplexCategory.epi_iff_surjective]
  by_contra hns
  cases d with
  | zero => exact hns fun k => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  | succ d =>
    obtain ⟨k, β', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective β hns
    refine h ?_
    rw [op_comp, Functor.map_comp_apply]
    exact (Y.skeleton _).map β'.op (Y.mem_skeleton (Y.δ k τ))

/-- If `β^* τ` lies outside the `d`-skeleton, for a `d`-simplex `τ`, then `τ` is nondegenerate:
write `τ = s^* ρ` with `s` epi and `ρ` nondegenerate of dimension `e ≤ d`; if `e < d` then
`β^* τ = (β ≫ s)^* ρ` lies in the `d`-skeleton, so `e = d` and `s` is an identity. -/
private lemma mem_nonDegenerate_of_map_notMem_skeleton {d m : ℕ} (τ : Y _⦋d⦌) (β : ⦋m⦌ ⟶ ⦋d⦌)
    (h : Y.map β.op τ ∉ (Y.skeleton d).obj (op ⦋m⦌)) : τ ∈ Y.nonDegenerate d := by
  obtain ⟨e, s, hs, ρ, rfl⟩ := Y.exists_nonDegenerate τ
  rcases (SimplexCategory.len_le_of_epi s).lt_or_eq with hlt | rfl
  · refine absurd ?_ h
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (Y.skeleton d).map (β ≫ s).op (Y.mem_skeleton ρ.1 hlt)
  · rw [SimplexCategory.eq_id_of_epi s, op_id, CategoryTheory.Functor.map_id]
    exact ρ.2

end Combinatorics

section Defs

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))

/-- The subcomplex `W_ν ⊆ Yν` of the simplices of the boundary `∂Yν` whose image in `X` lies in
`fil f d`. -/
def fibreBot : (fibre f ν).Subcomplex :=
  fibreBoundary f ν ⊓ (fil f d).preimage (fstMap f ν)

/-- `W_ν` is contained in the boundary `∂Yν`. -/
theorem fibreBot_le_fibreBoundary : fibreBot f ν ≤ fibreBoundary f ν := inf_le_left

/-- `W_ν` lies over `fil f d`. -/
theorem fibreBot_le_preimage_fil : fibreBot f ν ≤ (fil f d).preimage (fstMap f ν) := inf_le_right

/-- The pair `(W_ν ⊆ ∂Yν)`. -/
def fibreBotPair : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (fibreBot_le_fibreBoundary f ν))

/-- If a simplex `(x, α)` of `Yν` has `α = δ^i ∘ β`, then `f x = β^* (d_i ν)`. -/
private lemma map_fibreFst_eq {m : ℕ} (z : (fibre f ν) _⦋m⦌) (i : Fin (d + 2)) (β : ⦋m⦌ ⟶ ⦋d⦌)
    (h : SSet.stdSimplex.objEquiv (fibreSnd f ν z) = β ≫ SimplexCategory.δ i) :
    f.app (op ⦋m⦌) (fibreFst f ν z) = Y.map β.op (Y.δ i ν.1) := by
  rw [fibre_simplex_condition f z, cellMap_app, h, op_comp, Functor.map_comp_apply]
  rfl

/-- **Key combinatorial lemma.**  If the `i`-th face of `ν` is nondegenerate, then `W_ν ⊆ Y_{Λ_i}`:
a simplex `(x, α)` of `∂Yν` with `x ∈ fil f d` has `α ∈ Λ[d + 1, i]`.  (Otherwise `α = δ^i ∘ β`
with `β` surjective, and `f x = β^* (d_i ν)` with `d_i ν` nondegenerate, whence `x ∉ fil f d`.) -/
theorem fibreBot_le_fibreHorn (i : Fin (d + 2)) (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) :
    fibreBot f ν ≤ fibreHorn f ν i := by
  rintro ⟨⟨m⟩⟩ z ⟨hz₁, hz₂⟩
  by_contra hnot
  have hh : Set.range (SSet.stdSimplex.asOrderHom (fibreSnd f ν z)) ∪ {i} = Set.univ := by
    by_contra h
    exact hnot ((mem_fibreHorn_iff f ν i z).2 ((SSet.mem_horn_iff i _).2 h))
  obtain ⟨β, hβ, hαβ⟩ := exists_epi_comp_δ_of_notMem_horn i (fibreSnd f ν z) hz₁ hh
  have hmem : Y.map β.op (Y.δ i ν.1) ∈ (Y.skeleton d).obj (op ⦋m⦌) := by
    rw [← map_fibreFst_eq f ν z i β hαβ]
    exact hz₂
  exact lt_irrefl d ((ez_map_mem_skeleton_iff β ⟨Y.δ i ν.1, hi⟩ d).1 hmem)

/-- The morphism of pairs `(W_ν ⊆ ∂Yν) ⟶ (Y_{Λ_i} ⊆ ∂Yν)`, the identity on `∂Yν`. -/
def fibreBotToHorn (i : Fin (d + 2)) (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) :
    fibreBotPair f ν ⟶ fibreHornPair f ν i :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (fibreBot_le_fibreHorn f ν i hi)) (𝟙 _) (by
    change SSet.Subcomplex.homOfLE (fibreBot_le_fibreHorn f ν i hi) ≫
        SSet.Subcomplex.homOfLE (fibreHorn_le_fibreBoundary f ν i) =
      SSet.Subcomplex.homOfLE (fibreBot_le_fibreBoundary f ν) ≫ 𝟙 _
    rw [SSet.Subcomplex.homOfLE_comp, Category.comp_id])

/-- The right component of `fibreBotToHorn` is the identity of `∂Yν`. -/
@[simp] theorem fibreBotToHorn_right (i : Fin (d + 2)) (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) :
    (fibreBotToHorn f ν i hi).right = 𝟙 _ := rfl

end Defs

section Faces

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))
  (σ : Y.nonDegenerate d) (i : Fin (d + 2)) (hσ : σ.1 = Y.δ i ν.1)

/-- The restriction of the face map `Yσ ⟶ Yν` to `∂Yσ` has range in `W_ν`: it lies over the face
`δ i` (so in `∂Yν`) and over `fil f d` in `X` (since `∂Yσ` does). -/
theorem range_fibreBoundary_ι_comp_fibreFaceMap_le_fibreBot :
    SSet.Subcomplex.range ((fibreBoundary f σ).ι ≫ fibreFaceMap f ν σ i hσ) ≤ fibreBot f ν :=
  le_inf
    (range_le_preimage (sndMap f ν) ∂Δ[d + 1] _
      ((fibreBoundary f σ).ι ≫ sndMap f σ ≫ SSet.boundary.ι i) (by
        rw [Category.assoc, fibreFaceMap_comp_snd, ← Category.assoc, ← Category.assoc,
          Category.assoc _ (SSet.boundary.ι i), SSet.boundary.ι_ι]))
    (range_le_preimage (fstMap f ν) (fil f d) _ (cellToFil f σ).left (by
      rw [Category.assoc, fibreFaceMap_comp_fst]
      rfl))

/-- The restriction of the face map `Yσ ⟶ Yν` to the boundaries, `∂Yσ ⟶ W_ν`. -/
def fibreFaceLeft : (fibreBoundary f σ : SSet.{u}) ⟶ (fibreBot f ν : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary f σ).ι ≫ fibreFaceMap f ν σ i hσ)
    (range_fibreBoundary_ι_comp_fibreFaceMap_le_fibreBot f ν σ i hσ)

/-- The restriction `∂Yσ ⟶ W_ν` followed by `W_ν ⊆ Yν` is `∂Yσ ⊆ Yσ` followed by the face map. -/
theorem fibreFaceLeft_ι :
    fibreFaceLeft f ν σ i hσ ≫ (fibreBot f ν).ι =
      (fibreBoundary f σ).ι ≫ fibreFaceMap f ν σ i hσ :=
  SSet.Subcomplex.lift_ι _ _

/-- The face morphism of pairs `(∂Yσ ⊆ Yσ) ⟶ (W_ν ⊆ ∂Yν)` for `σ = d_i ν`, induced by
`fibreFaceMap`. -/
def fibreFacePair : cellPair f σ ⟶ fibreBotPair f ν :=
  SSetPair.homMk (fibreFaceLeft f ν σ i hσ) (fibreExcisionRight f ν σ i hσ) (by
    refine (cancel_mono (fibreBoundary f ν).ι).1 ?_
    change (fibreFaceLeft f ν σ i hσ ≫ SSet.Subcomplex.homOfLE (fibreBot_le_fibreBoundary f ν)) ≫
        (fibreBoundary f ν).ι =
      ((fibreBoundary f σ).ι ≫ fibreExcisionRight f ν σ i hσ) ≫ (fibreBoundary f ν).ι
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, fibreFaceLeft_ι, Category.assoc,
      fibreExcisionRight_ι])

/-- The left component of `fibreFacePair` is the restriction of the face map to the boundaries. -/
@[simp] theorem fibreFacePair_left : (fibreFacePair f ν σ i hσ).left = fibreFaceLeft f ν σ i hσ :=
  rfl

/-- The right component of `fibreFacePair` is the corestriction of the face map to `∂Yν`. -/
@[simp] theorem fibreFacePair_right :
    (fibreFacePair f ν σ i hσ).right = fibreExcisionRight f ν σ i hσ := rfl

/-- The face morphism of pairs followed by `(W_ν ⊆ ∂Yν) ⟶ (Y_{Λ_i} ⊆ ∂Yν)` is the excision
morphism of pairs `fibreExcisionPair`. -/
theorem fibreFacePair_comp_fibreBotToHorn (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) :
    fibreFacePair f ν σ i hσ ≫ fibreBotToHorn f ν i hi = fibreExcisionPair f ν σ i hσ := by
  apply MorphismProperty.Arrow.Hom.ext
  · change fibreFaceLeft f ν σ i hσ ≫ SSet.Subcomplex.homOfLE (fibreBot_le_fibreHorn f ν i hi) =
      fibreExcisionLeft f ν σ i hσ
    refine (cancel_mono (fibreHorn f ν i).ι).1 ?_
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, fibreFaceLeft_ι, fibreExcisionLeft_ι]
  · change fibreExcisionRight f ν σ i hσ ≫ 𝟙 _ = fibreExcisionRight f ν σ i hσ
    rw [Category.comp_id]

end Faces

section ToFil

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))

/-- The left component of `cellToFil f ν`, as a map `∂Yν ⟶ fil f (d + 1)`. -/
def cellToFilLeft : (fibreBoundary f ν : SSet.{u}) ⟶ (fil f (d + 1) : SSet.{u}) :=
  (cellToFil f ν).left

/-- The map `∂Yν ⟶ fil f (d + 1)` followed by the inclusion is the first projection. -/
theorem cellToFilLeft_ι :
    cellToFilLeft f ν ≫ (fil f (d + 1)).ι = (fibreBoundary f ν).ι ≫ fstMap f ν := rfl

/-- The first projection maps `W_ν` into `fil f d`. -/
theorem range_fibreBot_ι_comp_fstMap_le :
    SSet.Subcomplex.range ((fibreBot f ν).ι ≫ fstMap f ν) ≤ fil f d := by
  rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff]
  exact fibreBot_le_preimage_fil f ν

/-- The restriction `W_ν ⟶ fil f d` of the first projection `Yν ⟶ X`. -/
def fibreBotToFilLeft : (fibreBot f ν : SSet.{u}) ⟶ (fil f d : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBot f ν).ι ≫ fstMap f ν) (range_fibreBot_ι_comp_fstMap_le f ν)

/-- The restriction `W_ν ⟶ fil f d` followed by the inclusion is the first projection. -/
theorem fibreBotToFilLeft_ι :
    fibreBotToFilLeft f ν ≫ (fil f d).ι = (fibreBot f ν).ι ≫ fstMap f ν :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs `(W_ν ⊆ ∂Yν) ⟶ (fil f d ⊆ fil f (d + 1))` induced by the first
projection `Yν ⟶ X`: its right component is the left component of `cellToFil f ν`. -/
def fibreBotToFil : fibreBotPair f ν ⟶ filPair f d :=
  SSetPair.homMk (fibreBotToFilLeft f ν) (cellToFilLeft f ν) (by
    refine (cancel_mono (fil f (d + 1)).ι).1 ?_
    change (fibreBotToFilLeft f ν ≫ SSet.Subcomplex.homOfLE (fil_mono f (Nat.le_succ d))) ≫
        (fil f (d + 1)).ι =
      (SSet.Subcomplex.homOfLE (fibreBot_le_fibreBoundary f ν) ≫ cellToFilLeft f ν) ≫
        (fil f (d + 1)).ι
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, fibreBotToFilLeft_ι, Category.assoc,
      cellToFilLeft_ι, ← Category.assoc, SSet.Subcomplex.homOfLE_ι])

/-- The left component of `fibreBotToFil` is the restriction of the first projection to `W_ν`. -/
@[simp] theorem fibreBotToFil_left : (fibreBotToFil f ν).left = fibreBotToFilLeft f ν := rfl

/-- The right component of `fibreBotToFil` is the left component of `cellToFil f ν`. -/
@[simp] theorem fibreBotToFil_right : (fibreBotToFil f ν).right = cellToFilLeft f ν := rfl

variable (σ : Y.nonDegenerate d) (i : Fin (d + 2)) (hσ : σ.1 = Y.δ i ν.1)

/-- Restricted to the `i`-th face, `(W_ν ⊆ ∂Yν) ⟶ (fil f d ⊆ fil f (d + 1))` is `cellToFil`. -/
theorem fibreFacePair_comp_fibreBotToFil :
    fibreFacePair f ν σ i hσ ≫ fibreBotToFil f ν = cellToFil f σ := by
  apply MorphismProperty.Arrow.Hom.ext
  · change fibreFaceLeft f ν σ i hσ ≫ fibreBotToFilLeft f ν = (cellToFil f σ).left
    refine (cancel_mono (fil f d).ι).1 ?_
    rw [Category.assoc, fibreBotToFilLeft_ι, ← Category.assoc, fibreFaceLeft_ι, Category.assoc,
      fibreFaceMap_comp_fst]
    rfl
  · change fibreExcisionRight f ν σ i hσ ≫ cellToFilLeft f ν = (cellToFil f σ).right
    refine (cancel_mono (fil f (d + 1)).ι).1 ?_
    rw [Category.assoc, cellToFilLeft_ι, ← Category.assoc, fibreExcisionRight_ι,
      fibreFaceMap_comp_fst]
    rfl

end ToFil

section Decomposition

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))

/-- The nondegenerate faces `d_i ν` of `ν`, as an index type (in the universe of the simplicial
sets). -/
def FaceIdx : Type u := {j : ULift.{u} (Fin (d + 2)) // Y.δ j.down ν.1 ∈ Y.nonDegenerate d}

variable {ν}

/-- The face of `ν` attached to a nondegenerate face index. -/
def FaceIdx.simplex (j : FaceIdx ν) : Y.nonDegenerate d := ⟨Y.δ j.1.down ν.1, j.2⟩

/-- The underlying simplex of the face attached to a face index. -/
@[simp] theorem FaceIdx.simplex_val (j : FaceIdx ν) : (j.simplex).1 = Y.δ j.1.down ν.1 := rfl

variable (ν)

/-- The inclusion of the `j`-th face, `(∂Y_{d_j ν} ⊆ Y_{d_j ν}) ⟶ (W_ν ⊆ ∂Yν)`. -/
def faceInclusion (j : FaceIdx ν) : cellPair f j.simplex ⟶ fibreBotPair f ν :=
  fibreFacePair f ν j.simplex j.1.down rfl

/-- The face inclusion does not change the first component `x` of a simplex `(x, α)`. -/
private lemma fibreFst_faceInclusion (j : FaceIdx ν) {m : ℕ} (z : (fibre f j.simplex) _⦋m⦌) :
    fibreFst f ν ((faceInclusion f ν j).right.app (op ⦋m⦌) z).1 = fibreFst f j.simplex z :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibreFaceMap_comp_fst f ν j.simplex j.1.down rfl) (op ⦋m⦌)) z

/-- The face inclusion composes the second component `α` of a simplex `(x, α)` with `δ j`. -/
private lemma fibreSnd_faceInclusion (j : FaceIdx ν) {m : ℕ} (z : (fibre f j.simplex) _⦋m⦌) :
    fibreSnd f ν ((faceInclusion f ν j).right.app (op ⦋m⦌) z).1 =
      (SSet.stdSimplex.δ j.1.down).app (op ⦋m⦌) (fibreSnd f j.simplex z) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibreFaceMap_comp_snd f ν j.simplex j.1.down rfl) (op ⦋m⦌)) z

/-- The second component `α : ⦋m⦌ ⟶ ⦋d⦌` of a relative simplex of a cell pair is an
epimorphism. -/
private lemma epi_objEquiv_fibreSnd {σ : Y.nonDegenerate d} {m : ℕ}
    (b : RelIndex (cellPair f σ) m) : Epi (SSet.stdSimplex.objEquiv (fibreSnd f σ b.1)) :=
  not_not.1 fun h => b.2 ((cellPair_mem_range_iff f b.1).2 h)

/-- A relative simplex of the `j`-th face is sent to a relative simplex of `(W_ν ⊆ ∂Yν)`. -/
theorem faceInclusion_hmap (j : FaceIdx ν) (m : ℕ) (b : RelIndex (cellPair f j.simplex) m) :
    (faceInclusion f ν j).right.app (op ⦋m⦌) b.1 ∉
      Set.range ((fibreBotPair f ν).hom.app (op ⦋m⦌)) := by
  rintro ⟨⟨z, _, hz₂⟩, hz⟩
  have hzx : fibreFst f ν z ∈ (fil f d).obj (op ⦋m⦌) := hz₂
  have hzb : z = ((faceInclusion f ν j).right.app (op ⦋m⦌) b.1).1 := congrArg Subtype.val hz
  have hx : fibreFst f j.simplex b.1 ∈ (fil f d).obj (op ⦋m⦌) := by
    rw [← fibreFst_faceInclusion f ν j b.1, ← hzb]
    exact hzx
  exact cellToFil_hmap f j.simplex m b ⟨⟨fibreFst f j.simplex b.1, hx⟩, rfl⟩

/-- **Eilenberg–Zilber for the boundary of a cell.**  In every degree `m`, the face inclusions
induce a bijection between the disjoint union, over the nondegenerate faces `d_j ν`, of the relative
index sets of `(∂Y_{d_j ν} ⊆ Y_{d_j ν})`, and the relative index set of `(W_ν ⊆ ∂Yν)`. -/
theorem faceInclusion_bijective (m : ℕ) :
    Function.Bijective (fun p : (Σ j : FaceIdx ν, RelIndex (cellPair f j.simplex) m) =>
      (⟨(faceInclusion f ν p.1).right.app (op ⦋m⦌) p.2.1, faceInclusion_hmap f ν p.1 m p.2⟩ :
        RelIndex (fibreBotPair f ν) m)) := by
  constructor
  · rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h1 := congrArg (fun c : RelIndex (fibreBotPair f ν) m => c.1.1) h
    have hx : fibreFst f j.simplex b.1 = fibreFst f j'.simplex b'.1 :=
      (fibreFst_faceInclusion f ν j b.1).symm.trans
        ((congrArg (fibreFst f ν) h1).trans (fibreFst_faceInclusion f ν j' b'.1))
    have hα' := (fibreSnd_faceInclusion f ν j b.1).symm.trans
      ((congrArg (fibreSnd f ν) h1).trans (fibreSnd_faceInclusion f ν j' b'.1))
    have hα : SSet.stdSimplex.objEquiv (fibreSnd f j.simplex b.1) ≫
          SimplexCategory.δ j.1.down =
        SSet.stdSimplex.objEquiv (fibreSnd f j'.simplex b'.1) ≫ SimplexCategory.δ j'.1.down :=
      congrArg SSet.stdSimplex.objEquiv hα'
    obtain ⟨hj, hβ⟩ := eq_of_epi_comp_δ_eq (epi_objEquiv_fibreSnd f b) hα
    obtain rfl : j = j' := Subtype.ext (ULift.ext hj)
    obtain rfl : b = b' :=
      Subtype.ext (fibre_simplex_ext f hx (SSet.stdSimplex.objEquiv.injective hβ))
    rfl
  · rintro ⟨⟨z, hzb⟩, hc⟩
    have hx : fibreFst f ν z ∉ (fil f d).obj (op ⦋m⦌) := fun hx => hc ⟨⟨z, hzb, hx⟩, rfl⟩
    have hzb' : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom (fibreSnd f ν z)) := hzb
    obtain ⟨j, hj⟩ := not_forall.1 hzb'
    obtain ⟨β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
      (SSet.stdSimplex.objEquiv (fibreSnd f ν z)) j fun k hk => hj ⟨k, hk⟩
    have hfx := map_fibreFst_eq f ν z j β hβ
    have hnot : Y.map β.op (Y.δ j ν.1) ∉ (Y.skeleton d).obj (op ⦋m⦌) := by
      rw [← hfx]
      exact hx
    have hepi := epi_of_map_notMem_skeleton (Y.δ j ν.1) β hnot
    let j' : FaceIdx ν := ⟨ULift.up j, mem_nonDegenerate_of_map_notMem_skeleton _ β hnot⟩
    obtain ⟨z', hz'₁, hz'₂⟩ := fibre_simplex_exists f (σ := j'.simplex) (fibreFst f ν z)
      (SSet.stdSimplex.objEquiv.symm β) (by rw [cellMap_app]; exact hfx)
    have hz' : z' ∉ Set.range ((cellPair f j'.simplex).hom.app (op ⦋m⦌)) := fun h =>
      (cellPair_mem_range_iff f z').1 h (by rw [hz'₂]; exact hepi)
    refine ⟨⟨j', ⟨z', hz'⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
    refine fibre_simplex_ext f ?_ ?_
    · rw [fibreFst_faceInclusion, hz'₁]
    · rw [fibreSnd_faceInclusion, hz'₂]
      exact SSet.stdSimplex.objEquiv.injective hβ.symm

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (A : C)

/-- The relative chain complex of `(W_ν ⊆ ∂Yν)` is the coproduct of those of the faces. -/
def isColimitCofanFibreBotChainComplex :
    IsColimit (Cofan.mk ((fibreBotPair f ν).chainComplex A)
      (fun j : FaceIdx ν => SSetPair.chainComplexMap (faceInclusion f ν j) A)) :=
  isColimitCofanChainComplex A (fun j : FaceIdx ν => cellPair f j.simplex) (fibreBotPair f ν)
    (faceInclusion f ν) (faceInclusion_hmap f ν) (faceInclusion_bijective f ν)

/-- The relative homology of `(W_ν ⊆ ∂Yν)` is the coproduct of those of the faces. -/
def isColimitCofanFibreBotHomology [HasExactColimitsOfShape (Discrete (FaceIdx ν)) C] (n : ℕ) :
    IsColimit (Cofan.mk ((fibreBotPair f ν).homology A n)
      (fun j : FaceIdx ν => SSetPair.homologyMap (faceInclusion f ν j) A n)) :=
  isColimitCofanHomology (K := fun j : FaceIdx ν => (cellPair f j.simplex).chainComplex A)
    (Cofan.mk ((fibreBotPair f ν).chainComplex A)
      (fun j : FaceIdx ν => SSetPair.chainComplexMap (faceInclusion f ν j) A))
    (isColimitCofanFibreBotChainComplex f ν A) n

end Decomposition

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
