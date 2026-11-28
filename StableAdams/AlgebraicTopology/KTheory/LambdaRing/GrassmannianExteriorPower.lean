module

public import StableAdams.LinearAlgebra.ExteriorPower.CompoundMatrix
public import Mathlib.Combinatorics.Colex
public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Grassmannian.FrameBundle
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exterior powers on the infinite Grassmannians `G∞(n)`

The coordinates of `⋀ᵏ ℂ^∞` are indexed by the `k`-subsets of `ℕ`, coded by their binary expansion
`s ↦ ∑_{i ∈ s} 2ⁱ` (`Finset.equivBitIndices`). For an infinite matrix `z : ℕ → ℕ → ℂ`,

* `extZ k z i j` is the `k × k` minor of `z` on the subsets coded by `i` and `j` (and `0` off the `k`-subsets);
* `enc s`, `encM`: the coordinate embedding `Sub k N ↪ Fin 2ᴺ` and its `0/1` isometry matrix;
* **`padM_extStage`**: on the padded stage `padG n N P`, `extZ k` is the padded `2ᴺ × 2ᴺ` matrix
  `E (⋀ᵏ P) Eᴴ`;
* **`extStage_mem`**: this is a rank-`n.choose k` orthogonal projection (a frame `V` of `P` gives the frame
  `E (⋀ᵏ V)` reindexed by `Sub k n ≃ Fin (n.choose k)`);
* **`lamG k n : C(G∞(n), G∞(n.choose k))`**, `lamG_val`, `lamGfun_stg`: the exterior power of the
  tautological plane,
  continuous for the union topology (`Union.continuous_of_stg`).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable (k : ℕ)

/-- The finite subset of `ℕ` coded by `i`. -/
abbrev fs (i : ℕ) : Finset ℕ := Finset.equivBitIndices i

/-- **The `k`-th exterior power of an infinite matrix**: the `k × k` minors on coded `k`-subsets. -/
def extZ (z : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if h : (fs i).card = k ∧ (fs j).card = k then
    (Matrix.of fun a b : Fin k => z ((fs i).orderEmbOfFin h.1 a) ((fs j).orderEmbOfFin h.2 b)).det
  else 0

/-! ### Coding the subsets of `Fin N` -/

/-- The subset of `ℕ` underlying a subset of `Fin N`. -/
abbrev valS {N : ℕ} (s : Sub k N) : Finset ℕ := s.1.map Fin.valEmbedding

theorem card_valS {N : ℕ} (s : Sub k N) : (valS k s).card = k := by
  rw [Finset.card_map]; exact s.2

/-- The code of a subset of `Fin N`. -/
def encN {N : ℕ} (s : Sub k N) : ℕ := Finset.equivBitIndices.symm (valS k s)

theorem fs_encN {N : ℕ} (s : Sub k N) : fs (encN k s) = valS k s :=
  Finset.equivBitIndices.apply_symm_apply _

theorem encN_lt {N : ℕ} (s : Sub k N) : encN k s < 2 ^ N := by
  change ∑ i ∈ valS k s, 2 ^ i < 2 ^ N
  calc ∑ i ∈ valS k s, 2 ^ i ≤ ∑ i ∈ Finset.range N, 2 ^ i :=
        Finset.sum_le_sum_of_subset (fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact Finset.mem_range.2 a.2)
    _ < 2 ^ N := Nat.geomSum_lt (le_refl 2) (fun i hi => Finset.mem_range.1 hi)

theorem encN_injective {N : ℕ} : Injective (encN k : Sub k N → ℕ) := fun s t h => by
  have h1 : valS k s = valS k t := Finset.equivBitIndices.symm.injective h
  exact Subtype.ext (Finset.map_injective _ h1)

/-- The coordinate embedding `Sub k N ↪ Fin 2ᴺ`. -/
def enc {N : ℕ} (s : Sub k N) : Fin (2 ^ N) := ⟨encN k s, encN_lt k s⟩

theorem enc_injective {N : ℕ} : Injective (enc k : Sub k N → Fin (2 ^ N)) := fun s t h =>
  encN_injective k (congrArg Fin.val h)

/-- The sorted enumeration of the coded subset is the sorted enumeration of the subset of `Fin N`. -/
theorem orderEmb_encN {N : ℕ} (s : Sub k N) (h : (fs (encN k s)).card = k) (a : Fin k) :
    (fs (encN k s)).orderEmbOfFin h a = (ord k s a : ℕ) := by
  have hm : StrictMono fun a : Fin k => ((ord k s a : Fin N) : ℕ) :=
    fun a b hab => (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hab
  have hmem : ∀ a, ((ord k s a : Fin N) : ℕ) ∈ fs (encN k s) := fun a => by
    rw [fs_encN]
    refine Finset.mem_map.2 ⟨ord k s a, ?_, rfl⟩
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).1 ⟨a, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique h hmem hm) a).symm

/-- The `0/1` isometry matrix of the coordinate embedding. -/
def encM (N : ℕ) : Matrix (Fin (2 ^ N)) (Sub k N) ℂ := fun i s => if enc k s = i then 1 else 0

theorem encM_isometry (N : ℕ) : (encM k N)ᴴ * encM k N = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, encM]
  rw [Finset.sum_eq_single (enc k s)]
  · by_cases h : s = t
    · subst h; simp
    · have h' : enc k t ≠ enc k s := fun e => h (enc_injective k e).symm
      simp [h, h']
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- The stage matrix `E (⋀ᵏ P) Eᴴ`. -/
def extStageM {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  encM k N * extM k P * (encM k N)ᴴ

theorem extStageM_apply_enc {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (s t : Sub k N) :
    extStageM k P (enc k s) (enc k t) = extM k P s t := by
  unfold extStageM
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp [encM]
    · intro u _ hu; simp [encM, (enc_injective k).ne hu]
    · simp
  · intro u _ hu; simp [encM, conjTranspose_apply, (enc_injective k).ne hu]
  · simp

theorem extStageM_apply_left {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (i j : Fin (2 ^ N))
    (hi : ∀ s : Sub k N, enc k s ≠ i) : extStageM k P i j = 0 := by
  unfold extStageM
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun u _ => by simp [encM, hi u], zero_mul]

theorem extStageM_apply_right {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (i j : Fin (2 ^ N))
    (hj : ∀ s : Sub k N, enc k s ≠ j) : extStageM k P i j = 0 := by
  unfold extStageM
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun t _ => by simp [encM, conjTranspose_apply, hj t]

/-- A coded `k`-subset all of whose elements are `< N` is the code of a subset of `Fin N`. -/
theorem exists_enc {N : ℕ} (i : ℕ) (hc : (fs i).card = k) (hlt : ∀ m ∈ fs i, m < N) :
    ∃ s : Sub k N, encN k s = i := by
  let t : Finset (Fin N) := (fs i).attach.map ⟨fun m => ⟨m.1, hlt m.1 m.2⟩, fun a b h => by
    apply Subtype.ext; exact congrArg Fin.val h⟩
  have ht : t.map Fin.valEmbedding = fs i := by
    ext m
    constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hm
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact y.2
    · intro hm
      exact Finset.mem_map.2 ⟨⟨m, hlt m hm⟩, Finset.mem_map.2 ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  refine ⟨⟨t, ?_⟩, ?_⟩
  · change t.card = k
    rw [← Finset.card_map Fin.valEmbedding, ht, hc]
  · change Finset.equivBitIndices.symm (t.map Fin.valEmbedding) = i
    rw [ht]
    exact Finset.equivBitIndices.symm_apply_apply i

/-- **On a padded stage, `extZ k` is the padded stage matrix `E (⋀ᵏ P) Eᴴ`.** -/
theorem padM_extStage {n N : ℕ} (P : Grass n N) (i j : ℕ) :
    extZ k (padG n N P) i j =
      if h : i < 2 ^ N then (if h' : j < 2 ^ N then extStageM k P.1 ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0 := by
  -- the codes of subsets of `Fin N`
  by_cases hs : ∃ s : Sub k N, encN k s = i
  · obtain ⟨s, rfl⟩ := hs
    by_cases ht : ∃ t : Sub k N, encN k t = j
    · obtain ⟨t, rfl⟩ := ht
      have hi := encN_lt k s
      have hj := encN_lt k t
      rw [dite_eq_left hi, dite_eq_left hj]
      change _ = extStageM k P.1 (enc k s) (enc k t)
      rw [extStageM_apply_enc, extM_apply]
      have hc : (fs (encN k s)).card = k ∧ (fs (encN k t)).card = k :=
        ⟨by rw [fs_encN]; exact card_valS k s, by rw [fs_encN]; exact card_valS k t⟩
      rw [extZ, dite_eq_left hc]
      congr 1
      ext a b
      rw [Matrix.of_apply, orderEmb_encN, orderEmb_encN, submatrix_apply]
      simp [padG]
    · -- the right index is not a code of a subset of `Fin N`
      have hR : extZ k (padG n N P) (encN k s) j = 0 := by
        unfold extZ
        split_ifs with hc
        · have : ∃ m ∈ fs j, N ≤ m := by
            by_contra hcon
            push Not at hcon
            exact ht (exists_enc k j hc.2 hcon)
          obtain ⟨m, hm, hNm⟩ := this
          obtain ⟨b, hb⟩ : ∃ b, (fs j).orderEmbOfFin hc.2 b = m := by
            have : m ∈ Set.range ((fs j).orderEmbOfFin hc.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hm
            exact this
          refine Matrix.det_eq_zero_of_column_eq_zero b fun a => ?_
          rw [Matrix.of_apply, hb]
          unfold padG
          split_ifs <;> first | rfl | omega
        · rfl
      rw [hR]
      split_ifs with h1 h2
      · exact (extStageM_apply_right k P.1 ⟨encN k s, h1⟩ ⟨j, h2⟩ fun u hu => ht ⟨u, congrArg Fin.val hu⟩).symm
      · rfl
      · rfl
  · have hL : extZ k (padG n N P) i j = 0 := by
      unfold extZ
      split_ifs with hc
      · have : ∃ m ∈ fs i, N ≤ m := by
          by_contra hcon
          push Not at hcon
          exact hs (exists_enc k i hc.1 hcon)
        obtain ⟨m, hm, hNm⟩ := this
        obtain ⟨a, ha⟩ : ∃ a, (fs i).orderEmbOfFin hc.1 a = m := by
          have : m ∈ Set.range ((fs i).orderEmbOfFin hc.1) := by
            rw [Finset.range_orderEmbOfFin]; exact hm
          exact this
        refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
        rw [Matrix.of_apply, ha]
        unfold padG
        split_ifs <;> first | rfl | omega
      · rfl
    rw [hL]
    split_ifs with h1 h2
    · exact (extStageM_apply_left k P.1 ⟨i, h1⟩ ⟨j, h2⟩ fun u hu => hs ⟨u, congrArg Fin.val hu⟩).symm
    · rfl
    · rfl

/-! ### The stage projection -/

/-- The reindexing of the columns `Sub k n ≃ Fin (n.choose k)`. -/
def subEquiv (n : ℕ) : Sub k n ≃ Fin (n.choose k) := Fintype.equivFinOfCardEq (card_sub k n)

/-- **The exterior power of a rank-`n` projection is a rank-`n.choose k` projection.** -/
theorem extStage_mem {n N : ℕ} (P : Grass n N) : extStageM k P.1 ∈ Grass (n.choose k) (2 ^ N) := by
  obtain ⟨V, hV⟩ := q_surjective P
  let W' : Matrix (Fin (2 ^ N)) (Sub k n) ℂ := encM k N * extM k V.1
  let W : Matrix (Fin (2 ^ N)) (Fin (n.choose k)) ℂ := W'.submatrix id (subEquiv k n).symm
  have hW' : W'ᴴ * W' = 1 := by
    change (encM k N * extM k V.1)ᴴ * (encM k N * extM k V.1) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (encM k N)ᴴ, encM_isometry, Matrix.one_mul,
      extM_frame k V.2]
  have hWf : W ∈ Frame (n.choose k) (2 ^ N) := by
    change Wᴴ * W = 1
    change (W'.submatrix id (subEquiv k n).symm)ᴴ * W'.submatrix id (subEquiv k n).symm = 1
    rw [conjTranspose_submatrix]
    exact (submatrix_mul_equiv W'ᴴ W' (subEquiv k n).symm (Equiv.refl _) (subEquiv k n).symm).trans
      (by rw [hW', submatrix_one_equiv])
  have hq : qMat W = extStageM k P.1 := by
    change W'.submatrix id (subEquiv k n).symm * (W'.submatrix id (subEquiv k n).symm)ᴴ = _
    rw [conjTranspose_submatrix, show W'.submatrix id (subEquiv k n).symm * W'ᴴ.submatrix (subEquiv k n).symm id =
      W' * W'ᴴ from (submatrix_mul_equiv W' W'ᴴ id (subEquiv k n).symm id).trans (submatrix_id_id _)]
    change (encM k N * extM k V.1) * (encM k N * extM k V.1)ᴴ = encM k N * extM k P.1 * (encM k N)ᴴ
    rw [← hV]
    change _ = encM k N * extM k (V.1 * V.1ᴴ) * (encM k N)ᴴ
    rw [extM_qMat, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hq]
  exact qMat_mem hWf

/-- **The exterior power on the finite Grassmannian stage.** -/
def extG {n N : ℕ} (P : Grass n N) : Grass (n.choose k) (2 ^ N) := ⟨extStageM k P.1, extStage_mem k P⟩

theorem continuous_extG {n N : ℕ} : Continuous (extG k : Grass n N → Grass (n.choose k) (2 ^ N)) :=
  ((continuous_const.matrix_mul ((continuous_extM k).comp continuous_subtype_val)).matrix_mul
    continuous_const).subtype_mk _

theorem padG_extG {n N : ℕ} (P : Grass n N) : padG (n.choose k) (2 ^ N) (extG k P) = extZ k (padG n N P) := by
  funext i j
  rw [padM_extStage]
  rfl

/-! ### The infinite Grassmannian -/

theorem extZ_mem {n : ℕ} (z : Ginf n) : ∃ N x, padG (n.choose k) N x = extZ k z.1 := by
  obtain ⟨N, P, hP⟩ := z.2
  exact ⟨2 ^ N, extG k P, by rw [padG_extG, hP]⟩

/-- The exterior power on `G∞(n)`, as a function. -/
def lamGfun {n : ℕ} (z : Ginf n) : Ginf (n.choose k) := ⟨extZ k z.1, extZ_mem k z⟩

theorem lamGfun_stg {n N : ℕ} (P : Grass n N) : lamGfun k (stgG n N P) = stgG (n.choose k) (2 ^ N) (extG k P) :=
  Subtype.ext (padG_extG k P).symm

/-- **The `k`-th exterior power `λᵏ : G∞(n) → G∞(n.choose k)`.** -/
def lamG (n : ℕ) : C(Ginf n, Ginf (n.choose k)) :=
  ⟨lamGfun k, Union.continuous_of_stg _ fun N => by
    have e : lamGfun k ∘ stgG n N = stgG (n.choose k) (2 ^ N) ∘ extG k := funext fun P => lamGfun_stg k P
    rw [e]
    exact (Union.continuous_stg _ _).comp (continuous_extG k)⟩

@[simp] theorem lamG_val {n : ℕ} (z : Ginf n) : (lamG k n z).1 = extZ k z.1 := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
