/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.Grid.SkeletalExtension
public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.Grid.CellCompression

@[expose] public section

/-!
# The preparation theorem (tom Dieck, *Algebraic Topology*, Theorem 6.9.2, band form)

Let `X ⊇ A, B` with `c ∈ A ∩ B`. Suppose `A`, `B`, `A ∩ B` are path connected,
`π_{i+1}(A, A ∩ B, c)` is trivial for `i < p` and `π_{i+1}(B, B ∩ A, c)` is trivial for
`i < q`. Let `f₀ : I^M → X`, and fix a grid fine enough that every cell is mapped into `A` or into `B`.
Then `f₀` is homotopic to a map `g` (`exists_prepared`) such that:

1. a point whose carrier is mapped by `f₀` into `A` (resp. `B`) stays in `A` (resp. `B`) throughout;
2. a point whose carrier is mapped into `A ∩ B` is fixed throughout;
3. every `x` with `g x ∉ B` has at least `p + 1` coordinates in the lower band `[1/8, 3/8]` of their
   grid intervals;
4. every `x` with `g x ∉ A` has at least `q + 1` coordinates in the upper band `[5/8, 7/8]`.

The homotopy is a concatenation of one stage for each cell dimension `k`. A stage changes the
`k`-cells relative to their boundaries and extends over the higher skeleta by the controlled
retraction extensions of `Extend`. It leaves the `(k-1)`-skeleton fixed. A `k`-cell mapped into
`A ∩ B` is fixed. A cell mapped into `A` but not into `B` is compressed into `A ∩ B` when `k ≤ p`, using
the connectivity of `(A, A ∩ B)` (`exists_cell_compress`, `exists_vertex_compress`); when `k > p` it is pushed by
`exists_cell_push` (Lemma 6.9.1). Cells mapped into `B` are treated symmetrically.
-/

noncomputable section

open Set TauCeti
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision.Grid

variable {K : ℕ} {M : Type*} [Fintype M] [DecidableEq M] {Y : Type*} [TopologicalSpace Y]

/-! ### The first gluing step of a stage -/

omit [DecidableEq M] in
theorem isClosed_offGrid_lt (hK : 0 < K) (k : ℕ) : IsClosed {x : I^M | offGrid K x < k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : {x : I^M | offGrid K x < k} = skeleton K (k - 1) := by
      ext x; simp only [mem_ofPred_eq, skeleton]; omega
    rw [this]; exact isClosed_skeleton hK _

open Classical in
/-- The first gluing of a stage: the modifications `E Q` on the `k`-cells, `f` elsewhere. -/
def glueFirst (hK : 0 < K) (k : ℕ) (f : C(I^M, Y)) (E : Cell M K → I × (I^M) → Y) :
    I × (I^M) → Y := fun p => if offGrid K p.2 = k then E (carrier hK p.2) p else f p.2

omit [DecidableEq M] in
theorem glueFirst_spec (hK : 0 < K) (k : ℕ) (f : C(I^M, Y)) (E : Cell M K → I × (I^M) → Y)
    (hE : ∀ Q, dim Q = k → ContinuousOn (E Q) (univ ×ˢ cellSet Q))
    (hE0 : ∀ Q, dim Q = k → ∀ x ∈ cellSet Q, E Q (0, x) = f x)
    (hEb : ∀ Q, dim Q = k → ∀ t, ∀ x ∈ bdry Q, E Q (t, x) = f x) :
    ContinuousOn (glueFirst hK k f E) (univ ×ˢ skeleton K k) ∧
      (∀ x, glueFirst hK k f E (0, x) = f x) ∧
      (∀ t x, offGrid K x < k → glueFirst hK k f E (t, x) = f x) ∧
      ∀ Q, dim Q = k → ∀ t, ∀ x ∈ cellSet Q, glueFirst hK k f E (t, x) = E Q (t, x) := by
  classical
  have hcell : ∀ Q : Cell M K, dim Q = k → ∀ t, ∀ x ∈ cellSet Q,
      glueFirst hK k f E (t, x) = E Q (t, x) := by
    intro Q hQ t x hx
    unfold glueFirst
    by_cases ho : offGrid K x = k
    · simp only [ho, ↓reduceIte]
      rw [← eq_carrier hK hx (by omega)]
    · simp only [ho, ↓reduceIte]
      have hlt : offGrid K x < dim Q := by have := offGrid_le_dim hx; omega
      exact (hEb Q hQ t x (mem_bdry_of_offGrid_lt hK hx hlt)).symm
  have hlow : ∀ t x, offGrid K x < k → glueFirst hK k f E (t, x) = f x := by
    intro t x hx
    simp [glueFirst, hx.ne]
  refine ⟨?_, fun x => ?_, hlow, hcell⟩
  · let U : Option {Q : Cell M K // dim Q = k} → Set (I × (I^M)) := fun o =>
      o.elim (univ ×ˢ {x | offGrid K x < k}) fun Q => univ ×ˢ cellSet Q.1
    have hcov : univ ×ˢ skeleton K k = ⋃ o, U o := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_univ, true_and, mem_iUnion]
      constructor
      · intro hx
        by_cases hlt : offGrid K x < k
        · exact ⟨none, mem_prod.2 ⟨mem_univ _, hlt⟩⟩
        · have hle : offGrid K x ≤ k := hx
          have hoff : offGrid K x = k := by omega
          exact ⟨some ⟨carrier hK x, (dim_carrier hK x).trans hoff⟩,
            mem_prod.2 ⟨mem_univ _, mem_carrier hK x⟩⟩
      · rintro ⟨o, ho⟩
        cases o with
        | none => exact (show offGrid K x < k from (mem_prod.1 ho).2).le
        | some Q => exact (offGrid_le_dim (mem_prod.1 ho).2).trans Q.2.le
    rw [hcov]
    refine (locallyFinite_of_finite U).continuousOn_iUnion (fun o => ?_) (fun o => ?_)
    · cases o with
      | none => exact isClosed_univ.prod (isClosed_offGrid_lt hK k)
      | some Q => exact isClosed_univ.prod (isClosed_cellSet Q.1)
    · cases o with
      | none =>
        exact (f.continuous.comp continuous_snd).continuousOn.congr fun p hp =>
          hlow p.1 p.2 (mem_prod.1 hp).2
      | some Q => exact (hE Q.1 Q.2).congr fun p hp => hcell Q.1 Q.2 p.1 p.2 (mem_prod.1 hp).2
  · unfold glueFirst
    split_ifs with h
    · exact hE0 _ ((dim_carrier hK x).trans h) x (mem_carrier hK x)
    · rfl

/-! ### Band counts are bounded by off-grid counts -/

omit [DecidableEq M] in
theorem bandNum_le_offGrid {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₂ < 1) (hK : 0 < K) (x : I^M) :
    bandNum K θ₁ θ₂ x ≤ offGrid K x := by
  classical
  unfold bandNum offGrid
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun hg => not_mem_bandSet_of_isGrid h1 h2 hK hg hi

/-! ### The stage invariant -/

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- The invariant of the map after the stages below `k`. -/
structure StageInv (hK : 0 < K) (p q : ℕ) (f₀ f : C(I^M, X)) (k : ℕ) : Prop where
  memA : ∀ x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' A → f x ∈ A
  memB : ∀ x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' B → f x ∈ B
  stat : ∀ x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' (A ∩ B) → f x = f₀ x
  bandA : ∀ x, offGrid K x < k → cellSet (carrier hK x) ⊆ f₀ ⁻¹' A → f x ∉ B →
    p + 1 ≤ bandNum K (1 / 8) (3 / 8) x
  bandB : ∀ x, offGrid K x < k → cellSet (carrier hK x) ⊆ f₀ ⁻¹' B → f x ∉ A →
    q + 1 ≤ bandNum K (5 / 8) (7 / 8) x

omit [DecidableEq M] in
/-- The invariant at stage `0`. -/
theorem stageInv_zero (hK : 0 < K) (p q : ℕ) (f₀ : C(I^M, X)) :
    StageInv (A := A) (B := B) hK p q f₀ f₀ 0 where
  memA x h := h (mem_carrier hK x)
  memB x h := h (mem_carrier hK x)
  stat _ _ := rfl
  bandA _ h := absurd h (Nat.not_lt_zero _)
  bandB _ h := absurd h (Nat.not_lt_zero _)

/-- Properties of a homotopy preserving the labels. -/
def LabelHom (hK : 0 < K) (f₀ : C(I^M, X)) (H : I × (I^M) → X) : Prop :=
  (∀ t x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' A → H (t, x) ∈ A) ∧
    (∀ t x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' B → H (t, x) ∈ B) ∧
    ∀ t x, cellSet (carrier hK x) ⊆ f₀ ⁻¹' (A ∩ B) → H (t, x) = f₀ x

/-! ### The modification of a single `k`-cell -/

/-- The properties required of the modification of a `k`-cell. -/
def CellModSpec (_hK : 0 < K) (p q : ℕ) (f₀ f : C(I^M, X)) (Q : Cell M K) (E : I × (I^M) → X) :
    Prop :=
  Continuous E ∧ (∀ x ∈ cellSet Q, E (0, x) = f x) ∧ (∀ t, ∀ x ∈ bdry Q, E (t, x) = f x) ∧
    (cellSet Q ⊆ f₀ ⁻¹' A → ∀ t, ∀ x ∈ cellSet Q, E (t, x) ∈ A) ∧
    (cellSet Q ⊆ f₀ ⁻¹' B → ∀ t, ∀ x ∈ cellSet Q, E (t, x) ∈ B) ∧
    (cellSet Q ⊆ f₀ ⁻¹' (A ∩ B) → ∀ t, ∀ x ∈ cellSet Q, E (t, x) = f₀ x) ∧
    (cellSet Q ⊆ f₀ ⁻¹' A → ∀ x ∈ cellSet Q, E (1, x) ∉ B → p + 1 ≤ bandNum K (1 / 8) (3 / 8) x) ∧
    (cellSet Q ⊆ f₀ ⁻¹' B → ∀ x ∈ cellSet Q, E (1, x) ∉ A → q + 1 ≤ bandNum K (5 / 8) (7 / 8) x)

section Mod

variable {p q : ℕ} {f₀ f : C(I^M, X)} {k : ℕ}

/-- The two compressions/pushes, for the side `A`; the side `B` is obtained by symmetry. -/
theorem exists_sideMod (hK : 0 < K) {A B : Set X} (c : ↥(A ∩ B)) (hA : IsPathConnected A)
    (hC : IsPathConnected (A ∩ B))
    (hconn : ∀ i < p, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
    (θ₁ θ₂ a : ℝ) (h1 : 0 < θ₁) (h1a : θ₁ < a) (ha2 : a < θ₂) (h2 : θ₂ < 1)
    {Q : Cell M K} (hQ : dim Q = k) (hfA : ∀ x ∈ cellSet Q, f x ∈ A)
    (hbd : ∀ x ∈ bdry Q, f x ∉ B → p + 1 ≤ bandNum K θ₁ θ₂ x) :
    ∃ E : I × (I^M) → X, Continuous E ∧ (∀ x ∈ cellSet Q, E (0, x) = f x) ∧
      (∀ t, ∀ x ∈ bdry Q, E (t, x) = f x) ∧ (∀ t, ∀ x ∈ cellSet Q, E (t, x) ∈ A) ∧
      ∀ x ∈ cellSet Q, E (1, x) ∉ B → p + 1 ≤ bandNum K θ₁ θ₂ x := by
  by_cases hkp : k ≤ p
  · -- Compression into `A ∩ B`.
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨E, hE, hE0, hEb, hEA, hE1⟩ := exists_vertex_compress hK hA c hQ f hfA
      exact ⟨E, hE, hE0, hEb, hEA, fun x hx hn => absurd (hE1 x hx).2 hn⟩
    · -- The boundary is already in `A ∩ B`: there the band count is below `k ≤ p`.
      have hfB : ∀ x ∈ bdry Q, f x ∈ B := fun x hx => by
        by_contra hn
        have := hbd x hx hn
        have h3 := bandNum_le_offGrid h1 h2 hK x
        have h4 := offGrid_lt_of_mem_bdry hx
        omega
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      obtain ⟨E, hE, hE0, hEb, hEA, hE1⟩ := exists_cell_compress hK hC hQ (hconn i (by omega)) f hfA hfB
      exact ⟨E, hE, hE0, hEb, hEA, fun x hx hn => absurd (hE1 x hx).2 hn⟩
  · -- The band push.
    obtain ⟨E, hE, hE0, hEb, hEv, hE1⟩ := exists_cell_push hK (Q := Q) f (A \ B) h1 h1a ha2 h2
      (r := p + 1) (by omega) (fun x hx hS => hbd x hx hS.2)
    refine ⟨E, hE, hE0, hEb, fun t x _ => ?_, fun x hx hn => ?_⟩
    · obtain ⟨y, hy, hEy⟩ := hEv t x
      rw [hEy]; exact hfA y hy
    · refine hE1 x hx ⟨?_, hn⟩
      obtain ⟨y, hy, hEy⟩ := hEv 1 x
      rw [hEy]; exact hfA y hy

end Mod

variable (hK : 0 < K) {p q : ℕ} (c : ↥(A ∩ B)) (hA : IsPathConnected A) (hB : IsPathConnected B)
  (hC : IsPathConnected (A ∩ B))
  (hconnA : ∀ i < p, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)))
  (hconnB : ∀ i < q, Subsingleton (RelHomotopyGroup (Fin i) (srcPair B A ⟨c.1, c.2.2, c.2.1⟩)))
  (f₀ : C(I^M, X)) (hlab : ∀ Q : Cell M K, cellSet Q ⊆ f₀ ⁻¹' A ∨ cellSet Q ⊆ f₀ ⁻¹' B)

include hA hB hC hconnA hconnB hlab in
/-- **Existence of the modification of every `k`-cell.** -/
theorem exists_cellMod {f : C(I^M, X)} {k : ℕ} (hinv : StageInv (A := A) (B := B) hK p q f₀ f k)
    {Q : Cell M K} (hQ : dim Q = k) : ∃ E, CellModSpec (A := A) (B := B) hK p q f₀ f Q E := by
  classical
  have hcarr : ∀ x ∈ cellSet Q, cellSet (carrier hK x) ⊆ cellSet Q := fun x hx => carrier_subset hK hx
  by_cases hQC : cellSet Q ⊆ f₀ ⁻¹' (A ∩ B)
  · -- Stationary.
    refine ⟨fun p => f p.2, f.continuous.comp continuous_snd, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ t x hx => hinv.memA x ((hcarr x hx).trans (hQC.trans fun _ h => h.1)),
      fun _ t x hx => hinv.memB x ((hcarr x hx).trans (hQC.trans fun _ h => h.2)),
      fun _ t x hx => hinv.stat x ((hcarr x hx).trans hQC), fun _ x hx hn => ?_, fun _ x hx hn => ?_⟩
    · change f x ∉ B at hn
      exact absurd (by rw [hinv.stat x ((hcarr x hx).trans hQC)]; exact (hQC hx).2) hn
    · change f x ∉ A at hn
      exact absurd (by rw [hinv.stat x ((hcarr x hx).trans hQC)]; exact (hQC hx).1) hn
  · rcases hlab Q with hQA | hQB
    · -- Side `A`.
      have hnB : ¬ cellSet Q ⊆ f₀ ⁻¹' B := fun hQB => hQC fun x hx => ⟨hQA hx, hQB hx⟩
      obtain ⟨E, hE, hE0, hEb, hEA, hE1⟩ := exists_sideMod hK c hA hC hconnA (1 / 8) (3 / 8) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ
        (fun x hx => hinv.memA x ((hcarr x hx).trans hQA))
        (fun x hx hn => hinv.bandA x (by have := offGrid_lt_of_mem_bdry hx; omega)
          ((hcarr x hx.1).trans hQA) hn)
      exact ⟨E, hE, hE0, hEb, fun _ => hEA, fun h => absurd h hnB, fun h => absurd h hQC,
        fun _ => hE1, fun h => absurd h hnB⟩
    · -- Side `B`, by symmetry.
      have hnA : ¬ cellSet Q ⊆ f₀ ⁻¹' A := fun hQA => hQC fun x hx => ⟨hQA hx, hQB hx⟩
      have hC' : IsPathConnected (B ∩ A) := by rw [inter_comm]; exact hC
      obtain ⟨E, hE, hE0, hEb, hEB, hE1⟩ := exists_sideMod (A := B) (B := A) hK ⟨c.1, c.2.2, c.2.1⟩
        hB hC' hconnB (5 / 8) (7 / 8) (3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ
        (fun x hx => hinv.memB x ((hcarr x hx).trans hQB))
        (fun x hx hn => hinv.bandB x (by have := offGrid_lt_of_mem_bdry hx; omega)
          ((hcarr x hx.1).trans hQB) hn)
      exact ⟨E, hE, hE0, hEb, fun h => absurd h hnA, fun _ => hEB, fun h => absurd h hQC,
        fun h => absurd h hnA, fun _ => hE1⟩

open Classical in
/-- The stationary extension over cells mapped into `A ∩ B`, the retraction extension elsewhere. -/
def higherExt (f : C(I^M, X)) (G : I × (I^M) → X) (Q : Cell M K) : I × (I^M) → X :=
  if cellSet Q ⊆ f₀ ⁻¹' (A ∩ B) then fun p => f p.2 else retractExt hK f G Q

include hA hB hC hconnA hconnB hlab in
/-- **One stage of the preparation.** -/
theorem exists_stage {f : C(I^M, X)} {k : ℕ} (hinv : StageInv (A := A) (B := B) hK p q f₀ f k) :
    ∃ H : C(I × (I^M), X), (∀ x, H (0, x) = f x) ∧ LabelHom (A := A) (B := B) hK f₀ H ∧
      StageInv (A := A) (B := B) hK p q f₀ ⟨fun x => H (1, x), by fun_prop⟩ (k + 1) := by
  classical
  -- The modifications of the `k`-cells.
  have hmod : ∀ Q : Cell M K, ∃ E, dim Q = k → CellModSpec (A := A) (B := B) hK p q f₀ f Q E := by
    intro Q
    by_cases hQ : dim Q = k
    · obtain ⟨E, hE⟩ := exists_cellMod hK c hA hB hC hconnA hconnB f₀ hlab hinv hQ
      exact ⟨E, fun _ => hE⟩
    · exact ⟨fun p => f p.2, fun h => absurd h hQ⟩
  choose E hE using hmod
  have hcarr : ∀ {Q : Cell M K} {x : I^M}, x ∈ cellSet Q → cellSet (carrier hK x) ⊆ cellSet Q :=
    fun hx => carrier_subset hK hx
  -- Invariants of a partial stage homotopy on the `(k + n)`-skeleton.
  let Good (n : ℕ) (G : I × (I^M) → X) : Prop :=
    ContinuousOn G (univ ×ˢ skeleton K (k + n)) ∧ (∀ x, G (0, x) = f x) ∧
      (∀ t x, offGrid K x < k → G (t, x) = f x) ∧
      (∀ t x, offGrid K x = k → G (t, x) = E (carrier hK x) (t, x)) ∧
      (∀ t, ∀ x ∈ skeleton K (k + n), cellSet (carrier hK x) ⊆ f₀ ⁻¹' A → G (t, x) ∈ A) ∧
      (∀ t, ∀ x ∈ skeleton K (k + n), cellSet (carrier hK x) ⊆ f₀ ⁻¹' B → G (t, x) ∈ B) ∧
      (∀ t, ∀ x ∈ skeleton K (k + n), cellSet (carrier hK x) ⊆ f₀ ⁻¹' (A ∩ B) → G (t, x) = f₀ x)
  have hgood : ∀ n, ∃ G, Good n G := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hc, h0, hlow, hcell⟩ := glueFirst_spec hK k f E
        (fun Q hQ => (hE Q hQ).1.continuousOn) (fun Q hQ => (hE Q hQ).2.1)
        (fun Q hQ => (hE Q hQ).2.2.1)
      refine ⟨glueFirst hK k f E, hc, h0, hlow, fun t x hx => ?_, ?_, ?_, ?_⟩
      · exact hcell _ ((dim_carrier hK x).trans hx) t x (mem_carrier hK x)
      · intro t x hx hA'
        rcases (show offGrid K x ≤ k from hx).lt_or_eq with hlt | heq
        · rw [hlow t x hlt]; exact hinv.memA x hA'
        · rw [hcell _ ((dim_carrier hK x).trans heq) t x (mem_carrier hK x)]
          exact (hE _ ((dim_carrier hK x).trans heq)).2.2.2.1 hA' t x (mem_carrier hK x)
      · intro t x hx hB'
        rcases (show offGrid K x ≤ k from hx).lt_or_eq with hlt | heq
        · rw [hlow t x hlt]; exact hinv.memB x hB'
        · rw [hcell _ ((dim_carrier hK x).trans heq) t x (mem_carrier hK x)]
          exact (hE _ ((dim_carrier hK x).trans heq)).2.2.2.2.1 hB' t x (mem_carrier hK x)
      · intro t x hx hC'
        rcases (show offGrid K x ≤ k from hx).lt_or_eq with hlt | heq
        · rw [hlow t x hlt]; exact hinv.stat x hC'
        · rw [hcell _ ((dim_carrier hK x).trans heq) t x (mem_carrier hK x)]
          exact (hE _ ((dim_carrier hK x).trans heq)).2.2.2.2.2.1 hC' t x (mem_carrier hK x)
    | succ n ih =>
      obtain ⟨G, hGc, hG0, hGlow, hGk, hGA, hGB, hGC⟩ := ih
      have hd : k + (n + 1) = (k + n) + 1 := by omega
      -- Extend over the `(k + n + 1)`-cells.
      have hEc : ∀ Q : Cell M K, dim Q = k + n + 1 →
          ContinuousOn (higherExt (A := A) (B := B) hK f₀ f G Q) (univ ×ˢ cellSet Q) := by
        intro Q hQ
        unfold higherExt
        split_ifs
        · exact (f.continuous.comp continuous_snd).continuousOn
        · exact continuousOn_retractExt hK (k + n) f G hGc hG0 hQ
      have hE0' : ∀ Q : Cell M K, dim Q = k + n + 1 → ∀ x ∈ cellSet Q,
          higherExt (A := A) (B := B) hK f₀ f G Q (0, x) = f x := by
        intro Q hQ x hx
        unfold higherExt
        split_ifs
        · rfl
        · exact retractExt_zero hK f G Q hx
      have hEb' : ∀ Q : Cell M K, dim Q = k + n + 1 → ∀ t, ∀ x ∈ bdry Q,
          higherExt (A := A) (B := B) hK f₀ f G Q (t, x) = G (t, x) := by
        intro Q hQ t x hx
        unfold higherExt
        split_ifs with hQC
        · have hxs : x ∈ skeleton K (k + n) := bdry_subset_skeleton hQ hx
          change f x = G (t, x)
          rw [hGC t x hxs ((hcarr hx.1).trans hQC), hinv.stat x ((hcarr hx.1).trans hQC)]
        · exact retractExt_bdry hK f G hG0 Q t hx
      obtain ⟨hc', h0', hlow', hcell'⟩ :=
        exists_extendStep hK (k + n) f G hGc hG0 (higherExt (A := A) (B := B) hK f₀ f G) hEc hE0' hEb'
      set G' := glue hK (k + n) f G (higherExt (A := A) (B := B) hK f₀ f G) with hG'def
      -- Values of `G'` on the new cells.
      have hnew : ∀ t x, x ∉ skeleton K (k + n) → x ∈ skeleton K (k + (n + 1)) →
          G' (t, x) = higherExt (A := A) (B := B) hK f₀ f G (carrier hK x) (t, x) := by
        intro t x hns hs
        have hoff : offGrid K x = k + n + 1 := by
          have h1 : ¬ offGrid K x ≤ k + n := hns
          have h2 : offGrid K x ≤ k + (n + 1) := hs
          omega
        exact hcell' _ ((dim_carrier hK x).trans hoff) t x (mem_carrier hK x)
      refine ⟨G', hd ▸ hc', h0', fun t x hx => ?_, fun t x hx => ?_, ?_, ?_, ?_⟩
      · rw [hlow' t x (show offGrid K x ≤ k + n by omega)]; exact hGlow t x hx
      · rw [hlow' t x (show offGrid K x ≤ k + n by omega)]; exact hGk t x hx
      · intro t x hx hA'
        by_cases hs : x ∈ skeleton K (k + n)
        · rw [hlow' t x hs]; exact hGA t x hs hA'
        · rw [hnew t x hs hx]
          unfold higherExt
          split_ifs with hQC
          · exact hinv.memA x hA'
          · rcases retractExt_mem hK f G (carrier hK x) (t, x) with ⟨y, hy, hv⟩ | ⟨t', y, hy, hv⟩
            · rw [hv]; exact hinv.memA y ((hcarr hy).trans hA')
            · rw [hv]
              have hoff : offGrid K x = k + n + 1 := by
                have h1 : ¬ offGrid K x ≤ k + n := hs
                have h2 : offGrid K x ≤ k + (n + 1) := hx
                omega
              exact hGA t' y (bdry_subset_skeleton ((dim_carrier hK x).trans hoff) hy)
                ((hcarr hy.1).trans hA')
      · intro t x hx hB'
        by_cases hs : x ∈ skeleton K (k + n)
        · rw [hlow' t x hs]; exact hGB t x hs hB'
        · rw [hnew t x hs hx]
          unfold higherExt
          split_ifs with hQC
          · exact hinv.memB x hB'
          · rcases retractExt_mem hK f G (carrier hK x) (t, x) with ⟨y, hy, hv⟩ | ⟨t', y, hy, hv⟩
            · rw [hv]; exact hinv.memB y ((hcarr hy).trans hB')
            · rw [hv]
              have hoff : offGrid K x = k + n + 1 := by
                have h1 : ¬ offGrid K x ≤ k + n := hs
                have h2 : offGrid K x ≤ k + (n + 1) := hx
                omega
              exact hGB t' y (bdry_subset_skeleton ((dim_carrier hK x).trans hoff) hy)
                ((hcarr hy.1).trans hB')
      · intro t x hx hC'
        by_cases hs : x ∈ skeleton K (k + n)
        · rw [hlow' t x hs]; exact hGC t x hs hC'
        · rw [hnew t x hs hx]
          unfold higherExt
          simp only [hC', ↓reduceIte]
          exact hinv.stat x hC'
  -- At `n = |M|` the skeleton is everything.
  obtain ⟨G, hGc, hG0, hGlow, hGk, hGA, hGB, hGC⟩ := hgood (Fintype.card M)
  have hall : ∀ x : I^M, x ∈ skeleton K (k + Fintype.card M) := fun x =>
    (mem_skeleton_card x).trans (Nat.le_add_left _ _)
  have hGcont : Continuous G := by
    exact continuousOn_univ.1 (hGc.mono fun p _ => ⟨mem_univ _, hall p.2⟩)
  refine ⟨⟨G, hGcont⟩, hG0, ⟨fun t x h => hGA t x (hall x) h, fun t x h => hGB t x (hall x) h,
    fun t x h => hGC t x (hall x) h⟩, ?_⟩
  refine ⟨fun x h => hGA 1 x (hall x) h, fun x h => hGB 1 x (hall x) h,
    fun x h => hGC 1 x (hall x) h, fun x hx hA' hn => ?_, fun x hx hB' hn => ?_⟩
  · change G (1, x) ∉ B at hn
    rcases (Nat.lt_succ_iff.1 hx).lt_or_eq with hlt | heq
    · rw [hGlow 1 x hlt] at hn; exact hinv.bandA x hlt hA' hn
    · rw [hGk 1 x heq] at hn
      exact (hE _ ((dim_carrier hK x).trans heq)).2.2.2.2.2.2.1 hA' x (mem_carrier hK x) hn
  · change G (1, x) ∉ A at hn
    rcases (Nat.lt_succ_iff.1 hx).lt_or_eq with hlt | heq
    · rw [hGlow 1 x hlt] at hn; exact hinv.bandB x hlt hB' hn
    · rw [hGk 1 x heq] at hn
      exact (hE _ ((dim_carrier hK x).trans heq)).2.2.2.2.2.2.2 hB' x (mem_carrier hK x) hn

include hA hB hC hconnA hconnB hlab in
/-- **The preparation theorem.** -/
theorem exists_prepared :
    ∃ g : C(I^M, X), ∃ F : ContinuousMap.Homotopy f₀ g, LabelHom (A := A) (B := B) hK f₀ F ∧
      (∀ x, g x ∉ B → p + 1 ≤ bandNum K (1 / 8) (3 / 8) x) ∧
      ∀ x, g x ∉ A → q + 1 ≤ bandNum K (5 / 8) (7 / 8) x := by
  -- Concatenate the stages `0, …, |M|`.
  have hstages : ∀ k, ∃ g : C(I^M, X), ∃ F : ContinuousMap.Homotopy f₀ g,
      LabelHom (A := A) (B := B) hK f₀ F ∧ StageInv (A := A) (B := B) hK p q f₀ g k := by
    intro k
    induction k with
    | zero =>
      refine ⟨f₀, ContinuousMap.Homotopy.refl f₀, ⟨fun t x h => ?_, fun t x h => ?_, fun t x _ => rfl⟩,
        stageInv_zero hK p q f₀⟩
      · exact h (mem_carrier hK x)
      · exact h (mem_carrier hK x)
    | succ k ih =>
      obtain ⟨g, F, hF, hinv⟩ := ih
      obtain ⟨H, hH0, hH, hinv'⟩ := exists_stage hK c hA hB hC hconnA hconnB f₀ hlab hinv
      let H' : ContinuousMap.Homotopy g ⟨fun x => H (1, x), by fun_prop⟩ :=
        { toFun := H
          continuous_toFun := H.continuous
          map_zero_left := hH0
          map_one_left := fun _ => rfl }
      refine ⟨_, F.trans H', ⟨fun t x h => ?_, fun t x h => ?_, fun t x h => ?_⟩, hinv'⟩
      · rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs
        · exact hF.1 _ x h
        · exact hH.1 _ x h
      · rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs
        · exact hF.2.1 _ x h
        · exact hH.2.1 _ x h
      · rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs
        · exact hF.2.2 _ x h
        · exact hH.2.2 _ x h
  obtain ⟨g, F, hF, hinv⟩ := hstages (Fintype.card M + 1)
  have hlt : ∀ x : I^M, offGrid K x < Fintype.card M + 1 := fun x =>
    Nat.lt_succ_of_le (mem_skeleton_card x)
  refine ⟨g, F, hF, fun x hn => ?_, fun x hn => ?_⟩
  · rcases hlab (carrier hK x) with h | h
    · exact hinv.bandA x (hlt x) h hn
    · exact absurd (hinv.memB x h) hn
  · rcases hlab (carrier hK x) with h | h
    · exact absurd (hinv.memA x h) hn
    · exact hinv.bandB x (hlt x) h hn

end StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
