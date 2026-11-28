module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Pushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The filtration of a latching subspace by nondegenerate dimension

For a simplicial space `Y`, `n : ℕ` and `z ∈ Yₙ`, `ndim z` is the dimension of the nondegenerate
simplex in the Eilenberg–Zilber normal form of `z`. `filt Y n d = {z | ndim z < d}`:

* `filt_zero`: it is empty for `d = 0`; `filt_n`: for `d = n` it is the latching subspace `Lₙ Y`;
* `filt_succ`: `filt (d+1) = filt d ∪ ⋃_{e : [n] ↠ [d]} Y(e)(Y_d)` for `d < n`;
* `mem_filt_of`: `ndim (Y(γ) w) ≤ m` for any epi `γ : [n] ↠ [m]` and any `w`, so maps of
  simplicial spaces preserve the filtration (`f_filt`).
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.NDR Set

universe u

namespace StableAdams.SimplicialSpaceRealization

variable (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- The nondegenerate dimension of a simplex. -/
def ndim {n : ℕ} (z : Y.obj (op (SimplexCategory.mk n))) : ℕ :=
  ((uZ Y).exists_nonDegenerate z).choose

theorem ndim_spec {n : ℕ} (z : Y.obj (op (SimplexCategory.mk n))) :
    ∃ (γ : SimplexCategory.mk n ⟶ SimplexCategory.mk (ndim Y z)) (_ : Epi γ)
      (w : (uZ Y).nonDegenerate (ndim Y z)), z = Y.map γ.op w.1 :=
  ((uZ Y).exists_nonDegenerate z).choose_spec

theorem ndim_eq {n m : ℕ} (z : Y.obj (op (SimplexCategory.mk n)))
    (γ : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Epi γ] (w : (uZ Y).nonDegenerate m)
    (hz : z = Y.map γ.op w.1) : ndim Y z = m := by
  obtain ⟨γ', hγ', w', hz'⟩ := ndim_spec Y z
  exact (uZ Y).unique_nonDegenerate_dim z γ' w' hz' γ w hz

theorem ndim_le_of {n m : ℕ} (γ : SimplexCategory.mk n ⟶ SimplexCategory.mk m) [Epi γ]
    (w : Y.obj (op (SimplexCategory.mk m))) : ndim Y (Y.map γ.op w) ≤ m := by
  obtain ⟨k, δ, hδ, v, hv⟩ := (uZ Y).exists_nonDegenerate w
  change w = Y.map δ.op v.1 at hv
  have e : Y.map γ.op w = Y.map (γ ≫ δ).op v.1 := by
    rw [hv, op_comp, Y.map_comp]; rfl
  haveI := hδ
  rw [ndim_eq Y _ (γ ≫ δ) v e]
  have := SimplexCategory.len_le_of_epi δ
  simpa using this

/-- The filtration by nondegenerate dimension. -/
def filt (n d : ℕ) : Set (Y.obj (op (SimplexCategory.mk n))) := {z | ndim Y z < d}

theorem filt_zero (n : ℕ) : filt Y n 0 = ∅ := by ext; simp [filt]

theorem mem_degenUnion_iff {n : ℕ} (z : Y.obj (op (SimplexCategory.mk n))) :
    z ∈ degenUnion Y n ↔ ndim Y z < n := by
  constructor
  · intro hz
    obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
    haveI := α.epi
    exact lt_of_le_of_lt (ndim_le_of Y α.hom y) α.lt
  · intro h
    obtain ⟨γ, hγ, w, hz⟩ := ndim_spec Y z
    exact Set.mem_iUnion.2 ⟨⟨ndim Y z, h, γ, hγ⟩, w.1, hz.symm⟩

theorem filt_n (n : ℕ) : filt Y n n = degenUnion Y n := by
  ext z; exact (mem_degenUnion_iff Y z).symm

/-- Epimorphisms `[n] ↠ [d]`. -/
abbrev EpiTo (n d : ℕ) := {e : SimplexCategory.mk n ⟶ SimplexCategory.mk d // Epi e}

instance (n d : ℕ) : Finite (EpiTo n d) := by
  refine Finite.of_injective (fun e : EpiTo n d => (e.1.toOrderHom : Fin (n + 1) → Fin (d + 1)))
    fun e e' h => Subtype.ext ?_
  ext i : 3
  exact congrFun h i

/-- The latching index of an epimorphism of smaller target. -/
def EpiTo.idx {n d : ℕ} (hd : d < n) (e : EpiTo n d) : LatchIdx n := ⟨d, hd, e.1, e.2⟩

theorem mem_filt_of {n d : ℕ} (e : EpiTo n d) (w : Y.obj (op (SimplexCategory.mk d))) :
    Y.map e.1.op w ∈ filt Y n (d + 1) := by
  haveI := e.2
  exact Nat.lt_succ_of_le (ndim_le_of Y e.1 w)

/-- `filt (d+1) = filt d ∪ ⋃ₑ Y(e)(Y_d)`. -/
theorem filt_succ (n d : ℕ) :
    filt Y n (d + 1) = filt Y n d ∪ ⋃ e : EpiTo n d, Set.range (Y.map e.1.op) := by
  ext z
  simp only [mem_union, mem_iUnion, mem_range]
  constructor
  · intro hz
    change ndim Y z < d + 1 at hz
    rcases Nat.lt_succ_iff_lt_or_eq.1 hz with h | h
    · exact Or.inl h
    · obtain ⟨γ, hγ, w, hzw⟩ := ndim_spec Y z
      revert γ w
      rw [h]
      intro γ hγ w hzw
      exact Or.inr ⟨⟨γ, hγ⟩, w.1, hzw.symm⟩
  · rintro (h | ⟨e, w, rfl⟩)
    · exact lt_trans h (Nat.lt_succ_self d)
    · exact mem_filt_of Y e w

variable {Y}

theorem isClosed_filt (hY : IsCGWHSimplicial Y) (n d : ℕ) : IsClosed (filt Y n d) := by
  induction d with
  | zero => rw [filt_zero]; exact isClosed_empty
  | succ d ih =>
    rw [filt_succ]
    refine ih.union (isClosed_iUnion_of_finite fun e => ?_)
    by_cases hd : d < n
    · exact (isClosedEmbedding_degen n hY (EpiTo.idx hd e)).isClosed_range
    · -- `d ≥ n`: an epi `[n] ↠ [d]` forces `d ≤ n`, hence `d = n` and `e = id`
      haveI := e.2
      have hle := SimplexCategory.len_le_of_epi e.1
      simp only [SimplexCategory.len_mk] at hle
      have hdn : d = n := le_antisymm hle (not_lt.1 hd)
      subst hdn
      have : Set.range (Y.map e.1.op) = univ := by
        have he : e.1 = 𝟙 _ := by
          have hinj : Function.Injective e.1 :=
            (Finite.injective_iff_surjective).2 (SimplexCategory.epi_iff_surjective.1 e.2)
          by_contra hne
          exact not_injective_of_ne_id e.1 hne hinj
        rw [he, op_id, Y.map_id]
        exact range_id
      rw [this]; exact isClosed_univ



end StableAdams.SimplicialSpaceRealization
