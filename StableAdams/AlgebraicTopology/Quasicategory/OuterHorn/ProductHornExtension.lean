module

public import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.LastHorn
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseInsertion
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingLift
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightAnodyne

@[expose] public section

/-!
# Relative product horn extensions with an extreme invertible edge

Let `p : E → B` be an inner fibration over a quasicategory and `a, b ≥ 1`. A lifting problem over a
fixed `Δ[b] × Δ[a] → B` with prescribed domain `(Λ^k[b] × Δ[a]) ∪ (Δ[b] × ∂Δ[a])` has a lift when
`0 < k < b`, and when `k = 0` provided the prescribed edge `(0,0) → (1,0)` has one inverse and both
inverse triangles. Proof: attach the cells of Mathlib's regular pairing in a linear extension of its
ancestry order. For `k = j < b` a cell deletes the vertex `(j, t)` immediately before the first visit
`(j + 1, t)` of column `j + 1`; its horn is outer only if this vertex is the first vertex of the walk,
which forces `j = 0` and `t = 0`, so the first edge of the attaching horn is exactly `(0,0) → (1,0)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace ExtremeEdge

universe u

open SSet SSet.prodStdSimplex

variable {m n : ℕ}

/-- The vertex `t` of a simplex of `Δ[m + 1] × Δ[n]`. -/
def vert (s : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}).S) (t : ℕ) : Fin (m + 2) × Fin (n + 1) :=
  if h : t < s.dim + 1 then prodStdSimplex.objEquiv s.simplex ⟨t, h⟩ else (0, 0)

lemma vert_mk {d : ℕ} (x : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋d⦌) (t : ℕ) (ht : t < d + 1) :
    vert (S.mk x) t = prodStdSimplex.objEquiv x ⟨t, ht⟩ := by
  simp [vert, ht]

lemma index_val_congr {X : SSet.{u}} {x y x' y' : X.S} (hx : x = x') (hy : y = y')
    (h : S.IsUniquelyCodimOneFace x y) (h' : S.IsUniquelyCodimOneFace x' y') {d : ℕ} (hd : x.dim = d)
    (hd' : x'.dim = d) : (h.index hd).val = (h'.index hd').val := by
  subst hx hy; rfl

/-- The core pairing of `(Λ^{j}[m+1] × Δ[n]) ∪ (Δ[m+1] × ∂Δ[n])`, `j < m + 1`. -/
noncomputable abbrev P (j : Fin (m + 1)) (n : ℕ) :
    (Subcomplex.unionProd.{u} Λ[m + 1, j.castSucc] ∂Δ[n]).Pairing :=
  (pairingCore.{u} j n).pairing

variable {j : Fin (m + 1)}

/-- The walk of a type (I) simplex of the core pairing. -/
noncomputable abbrev zs (s : pairingCore.Type₁.{u} j n) : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋s.d + 1⦌ :=
  (s.x.cast s.hd).simplex

/-- **The data of a type (II) simplex of the core pairing**: its type (I) walk and its index. -/
lemma II_data (x : (P.{u} j n).II) :
    ∃ s : pairingCore.Type₁.{u} j n, ((P j n).isUniquelyCodimOneFace x).index rfl = s.index.val ∧
      ((P j n).p x).1.toS = S.mk (zs s) ∧ x.1.dim = s.d := by
  obtain ⟨s, hs⟩ : ∃ s : pairingCore.Type₁.{u} j n, (pairingCore.{u} j n).equivII s = x :=
    (pairingCore.{u} j n).equivII.surjective x
  have h1 : x.1.toS = ((pairingCore.{u} j n).type₂ s).toS := by rw [← hs]; rfl
  have h2 : ((P j n).p x).1.toS = ((pairingCore.{u} j n).type₁ s).toS :=
    (congrArg (fun x : (P j n).II => ((P j n).p x).1.toS) hs).symm.trans
      (congrArg (fun x => x.toS) ((pairingCore.{u} j n).type₁_pairing s)).symm
  have hd' : ((pairingCore.{u} j n).type₂ s).toS.dim = x.1.dim := by rw [← h1]
  refine ⟨s, ?_, ?_, ?_⟩
  · have := index_val_congr h1 h2 ((P j n).isUniquelyCodimOneFace x)
      ((pairingCore.{u} j n).isUniquelyCodimOneFace s) rfl hd'
    have e2 := Subcomplex.PairingCore.isUniquelyCodimOneFace_index_coe (pairingCore.{u} j n) s hd'
    exact (this.trans e2 :)
  · refine h2.trans ?_
    rw [type₁_pairingCore]
    exact (S.cast_eq_self _ s.hd).symm
  · rw [← hd']; rfl

/-- **The data of a cell of the core pairing**: its type (I) walk and its index. -/
lemma cell_data {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) :
    ∃ s : pairingCore.Type₁.{u} j n, c.index.val = s.index.val ∧
      S.mk (yonedaEquiv c.map) = S.mk (zs s) := by
  obtain ⟨s, h1, h2, -⟩ := II_data c.s
  refine ⟨s, h1, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (S.cast_eq_self _ ((P j n).isUniquelyCodimOneFace c.s).dim_eq).trans h2

/-- **Type (I) simplices with index `0`**: then `j = 0` and the walk starts `(0,0)`, `(1,0)`. -/
lemma type1_zero (s : pairingCore.Type₁.{u} j n) (hi : s.index = 0) :
    j = 0 ∧ prodStdSimplex.objEquiv (zs s) 0 = (0, 0) ∧ prodStdSimplex.objEquiv (zs s) 1 = (1, 0) := by
  have hI := (pairingCore.isIndex_succ s.x s.hd s.index).1 s.isIndex
  rw [hi] at hI
  obtain ⟨hI1, hI2, hI3⟩ := hI
  simp only [Fin.castSucc_zero] at hI1 hI3
  have hj : j = 0 := by
    by_contra hj
    obtain ⟨t, ht⟩ := pairingCore.mem_range_left s.x s.hd 0
      (fun e => hj (Fin.castSucc_injective _ (by rw [← e, Fin.castSucc_zero])))
    have hmono : (s.x.cast s.hd).simplex.1 0 ≤ (s.x.cast s.hd).simplex.1 t :=
      stdSimplex.monotone_apply _ (Fin.zero_le t)
    rw [hI1, ht] at hmono
    exact hj (by simpa using hmono)
  subst hj
  have hrow : (s.x.cast s.hd).simplex.2 0 = 0 := by
    obtain ⟨t, ht⟩ := pairingCore.mem_range_right s.x s.hd 0
    have hmono : (s.x.cast s.hd).simplex.2 0 ≤ (s.x.cast s.hd).simplex.2 t :=
      stdSimplex.monotone_apply _ (Fin.zero_le t)
    rw [ht] at hmono
    exact Fin.ext (Nat.le_zero.1 (Fin.le_def.1 hmono))
  refine ⟨rfl, Prod.ext hI1 hrow, Prod.ext hI2 ?_⟩
  change (s.x.cast s.hd).simplex.2 (Fin.succ 0) = 0
  rw [hI3, hrow]

/-- **Type (I) simplices with index `0` have dimension at least two**, since the walk visits all of
`[n]`, `n ≥ 1`. -/
lemma type1_zero_dim (hn : 1 ≤ n) (s : pairingCore.Type₁.{u} j n) (hi : s.index = 0) : 1 ≤ s.d := by
  by_contra hd
  have hd0 : s.d = 0 := by omega
  have hI := (pairingCore.isIndex_succ s.x s.hd s.index).1 s.isIndex
  rw [hi] at hI
  obtain ⟨-, -, hI3⟩ := hI
  obtain ⟨t, ht⟩ := pairingCore.mem_range_right s.x s.hd (Fin.last n)
  obtain ⟨t, htlt⟩ := t
  have hrow : ∀ t' : Fin (s.d + 1 + 1), (s.x.cast s.hd).simplex.2 t' = (s.x.cast s.hd).simplex.2 0 := by
    intro t'
    obtain ⟨t', ht'⟩ := t'
    have : t' = 0 ∨ t' = 1 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact (congrArg (fun z => (s.x.cast s.hd).simplex.2 z) (Fin.ext (by simp <;> omega))).trans hI3
  have h2 := (hrow ⟨t, htlt⟩).symm.trans ht
  obtain ⟨u, hu⟩ := pairingCore.mem_range_right s.x s.hd 0
  have h3 := (hrow u).symm.trans hu
  rw [h3] at h2
  have := congrArg Fin.val h2
  simp at this
  omega

/-- **Outer cells of the core pairing**: if the attaching index is `0`, then `j = 0` and the walk
starts with the vertices `(0,0)`, `(1,0)`. -/
lemma cell_zero {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) (h0 : c.index.val = 0) :
    j = 0 ∧ vert (S.mk (yonedaEquiv c.map)) 0 = (0, 0) ∧ vert (S.mk (yonedaEquiv c.map)) 1 = (1, 0) := by
  obtain ⟨s, hidx, hS⟩ := cell_data c
  rw [hidx] at h0
  obtain ⟨hj, h0', h1'⟩ := type1_zero s (Fin.ext h0)
  refine ⟨hj, ?_, ?_⟩
  · rw [hS, vert_mk _ 0 (by change 0 < s.d + 1 + 1; omega)]
    exact h0'
  · rw [hS, vert_mk _ 1 (by change 1 < s.d + 1 + 1; omega)]
    exact h1'

/-- The type (I) simplex of a cell has dimension `c.dim + 1 = s.d + 1`. -/
lemma cell_dim {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) (s : pairingCore.Type₁.{u} j n)
    (hS : S.mk (yonedaEquiv c.map) = S.mk (s.x.cast s.hd).simplex) : c.dim = s.d := by
  have := congrArg S.dim hS
  change c.dim + 1 = s.d + 1 at this
  omega

/-- **Core cells are never attached along a last horn.** -/
lemma cell_ne_last {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) : c.index ≠ Fin.last _ := by
  obtain ⟨s, hidx, hS⟩ := cell_data c
  have hd := cell_dim c s hS
  intro h
  have h1 := congrArg Fin.val h
  rw [hidx] at h1
  have := s.index.2
  simp only [Fin.val_last] at h1
  omega

/-- **Outer core cells have dimension at least two**. -/
lemma cell_zero_dim (hn : 1 ≤ n) {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) (h0 : c.index.val = 0) :
    1 ≤ c.dim := by
  obtain ⟨s, hidx, hS⟩ := cell_data c
  rw [cell_dim c s hS]
  rw [hidx] at h0
  exact type1_zero_dim hn s (Fin.ext h0)

/-! ### The prescribed edge `(0,0) → (1,0)` -/

/-- The edge `(0,0) → (1,0)` of `Δ[m + 1] × Δ[n]`. -/
def ex (m n : ℕ) : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by
      have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i i' h => h⟩),
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))

lemma ex_mem (hn : 1 ≤ n) (k : Fin (m + 2)) :
    ex.{u} m n ∈ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).obj _ := by
  refine (Subcomplex.mem_unionProd_iff _ _ (ex.{u} m n)).2 (Or.inl ?_)
  rw [mem_boundary_iff_notMem_range]
  refine ⟨Fin.last n, ?_⟩
  rintro ⟨t, ht⟩
  have := congrArg Fin.val ht
  change 0 = n at this
  omega

/-- The prescribed edge `(0,0) → (1,0)` as a simplex of the given union. -/
noncomputable def edgeA (hn : 1 ≤ n) (k : Fin (m + 2)) :
    (Δ[1] : SSet.{u}) ⟶ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n] : SSet.{u}) :=
  Subcomplex.lift (SSet.yonedaEquiv.symm (ex m n)) (by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact ex_mem hn k)

lemma edgeA_ι (hn : 1 ≤ n) (k : Fin (m + 2)) :
    edgeA.{u} hn k ≫ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι = SSet.yonedaEquiv.symm (ex m n) := rfl

/-- The map `[1] → [N]`, `i ↦ i`, underlying `hornEdge`. -/
def θ01 (N : ℕ) (hN : 2 ≤ N) : ⦋1⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show i.val ≤ i'.val from h⟩

lemma hornEdge_ι' (N : ℕ) (hN : 2 ≤ N) :
    hornEdge.{u} N hN ≫ (horn N 0).ι = stdSimplex.map (θ01 N hN) := rfl

/-- **The first edge of an outer core cell is the prescribed edge** `(0,0) → (1,0)`. -/
lemma edge_eq {i : ℕ} (c : (P.{u} j n).rankFunction.Cell i) (h0 : c.index.val = 0) (hN : 2 ≤ c.dim + 1) :
    stdSimplex.map (θ01 _ hN) ≫ c.map = SSet.yonedaEquiv.symm (ex m n) := by
  obtain ⟨-, h0', h1'⟩ := cell_zero c h0
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
  apply prodStdSimplex.objEquiv.injective
  refine DFunLike.ext _ _ fun ⟨t, ht⟩ => ?_
  rw [← prodStdSimplex.objEquiv_naturality]
  change prodStdSimplex.objEquiv (yonedaEquiv c.map) ⟨t, _⟩ = _
  rw [vert_mk _ 0 (by omega)] at h0'
  rw [vert_mk _ 1 (by omega)] at h1'
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl
  · rw [h0']; rfl
  · rw [h1']; rfl

/-! ### Filling the cells -/

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- An initial horn `Λ^i[N]`, `i = 0`, with inverse data on the first edge has a relative filler. -/
lemma fill_zero [InnerFibration p] [Quasicategory B] {N : ℕ} (hN : 2 ≤ N) {i : Fin (N + 1)} (hi : i.val = 0)
    (a : (horn.{u} N i : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ B) (hab : a ≫ p = (horn N i).ι ≫ b)
    (e g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = e) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = e)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e)
    (he : ∀ h : Subcomplex.range (stdSimplex.map (θ01 N hN)) ≤ horn N i, Subcomplex.lift _ h ≫ a = e) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N i).ι ≫ l = a ∧ l ≫ p = b := by
  obtain rfl : i = 0 := Fin.ext hi
  have h : Subcomplex.range (stdSimplex.map (θ01 N hN)) ≤ horn N 0 := by
    rw [← hornEdge_ι']
    rintro U _ ⟨x, rfl⟩
    exact ((hornEdge.{u} N hN).app U x).2
  have e' : Subcomplex.lift _ h = hornEdge.{u} N hN := by
    rw [← cancel_mono (horn N 0).ι]; rfl
  have he' := he h
  rw [e'] at he'
  subst he'
  exact PrefixSlice.hornZero_lift_of_inverse p hN a b hab g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

/-- **Extreme-edge relative product horn extension, `k = 0`**: for an inner fibration `p : E → B` over
a quasicategory and `n ≥ 1`, a map from `(Λ^0[m+1] × Δ[n]) ∪ (Δ[m+1] × ∂Δ[n])` to `E` over
`b : Δ[m+1] × Δ[n] → B` extends over `b`, provided the prescribed edge `e = (0,0) → (1,0)` has an inverse
`g` and both inverse triangles `α = (e, g, 1)`, `β = (g, e, 1)` in `E`. -/
theorem lift_zero [InnerFibration p] [Quasicategory B] (hn : 1 ≤ n)
    (φ : (Subcomplex.unionProd.{u} Λ[m + 1, 0] ∂Δ[n] : SSet.{u}) ⟶ E) (b : Δ[m + 1] ⊗ Δ[n] ⟶ B)
    (hφ : φ ≫ p = (Subcomplex.unionProd.{u} Λ[m + 1, 0] ∂Δ[n]).ι ≫ b)
    (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = edgeA hn 0 ≫ φ) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ edgeA hn 0 ≫ φ)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = edgeA hn 0 ≫ φ)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ edgeA hn 0 ≫ φ) :
    ∃ L : Δ[m + 1] ⊗ Δ[n] ⟶ E, (Subcomplex.unionProd.{u} Λ[m + 1, 0] ∂Δ[n]).ι ≫ L = φ ∧ L ≫ p = b := by
  refine PairingLift.exists_lift (f := (P.{u} (0 : Fin (m + 1)) n).rankFunction) hφ ?_
  intro r ψ hψ c
  have hab : (c.mapHorn ≫ ψ) ≫ p = c.horn.ι ≫ c.map ≫ b := by
    rw [Category.assoc, hψ.1, ← Category.assoc, Subcomplex.Pairing.RankFunction.Cell.mapHorn_ι,
      Category.assoc]
  by_cases h0 : c.index.val = 0
  · have hN : 2 ≤ c.dim + 1 := by have := cell_zero_dim hn c h0; omega
    refine fill_zero p hN h0 _ _ hab _ g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁ fun h => ?_
    have key : Subcomplex.lift _ h ≫ c.mapHorn =
        edgeA hn (Fin.castSucc 0) ≫ Subcomplex.homOfLE ((P.{u} (0 : Fin (m + 1)) n).rankFunction.le_filtration r) := by
      rw [← cancel_mono (Subcomplex.Pairing.RankFunction.filtration _ r).ι, Category.assoc,
        Subcomplex.Pairing.RankFunction.Cell.mapHorn_ι, ← Category.assoc, Subcomplex.lift_ι, edge_eq c h0 hN,
        Category.assoc, Subcomplex.homOfLE_ι, edgeA_ι]
    rw [← Category.assoc, key, Category.assoc, hψ.2]
    rfl
  · exact CompFilt.innerLift p (Fin.pos_iff_ne_zero.2 fun h => h0 (by rw [h]; rfl))
      (Fin.lt_last_iff_ne_last.2 (cell_ne_last c)) _ _ hab

/-- **Extreme-edge relative product horn extension, inner case `0 < k < b`**: no invertibility is
needed. Here `k = j.succ` with `j : Fin m`, `b = m + 1`. -/
theorem lift_inner [InnerFibration p] (j : Fin m)
    (φ : (Subcomplex.unionProd.{u} Λ[m + 1, j.succ.castSucc] ∂Δ[n] : SSet.{u}) ⟶ E) (b : Δ[m + 1] ⊗ Δ[n] ⟶ B)
    (hφ : φ ≫ p = (Subcomplex.unionProd.{u} Λ[m + 1, j.succ.castSucc] ∂Δ[n]).ι ≫ b) :
    ∃ L : Δ[m + 1] ⊗ Δ[n] ⟶ E,
      (Subcomplex.unionProd.{u} Λ[m + 1, j.succ.castSucc] ∂Δ[n]).ι ≫ L = φ ∧ L ≫ p = b := by
  refine PairingLift.exists_lift (f := (P.{u} j.succ n).rankFunction) hφ ?_
  intro r ψ hψ c
  have hab : (c.mapHorn ≫ ψ) ≫ p = c.horn.ι ≫ c.map ≫ b := by
    rw [Category.assoc, hψ.1, ← Category.assoc, Subcomplex.Pairing.RankFunction.Cell.mapHorn_ι,
      Category.assoc]
  have h0 : c.index ≠ 0 := Subcomplex.Pairing.IsInner.ne_zero c.s rfl
  exact CompFilt.innerLift p (Fin.pos_iff_ne_zero.2 h0) (Fin.lt_last_iff_ne_last.2 (cell_ne_last c)) _ _ hab

/-! ### The last horn, by the reversed pairing -/

variable (m n) in
/-- The reversal isomorphism `Δ[m+1] × Δ[n] ≅ (Δ[m+1] × Δ[n])^op` of Mathlib's last-horn pairing. -/
noncomputable def eIso : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) ≅ opFunctor.obj (Δ[m + 1] ⊗ Δ[n]) :=
  ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso _).symm) ≪≫ Functor.Monoidal.μIso opFunctor _ _

variable (m n) in
lemma eIso_preimage :
    (Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).op.preimage (eIso m n).hom =
      Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n] := by
  unfold eIso
  dsimp
  rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd, Subcomplex.preimage_unionProd,
    op_boundary, op_horn, Fin.rev_zero]

variable (m n) in
/-- **The reversed pairing** of `(Λ^{m+1}[m+1] × Δ[n]) ∪ (Δ[m+1] × ∂Δ[n])` (Mathlib's last-horn
pairing): the opposite of the `k = 0` core pairing, transported along the reversal of both orders. -/
noncomputable abbrev Q : (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).Pairing :=
  (P.{u} (0 : Fin (m + 1)) n).op.ofIso (eIso m n) (eIso_preimage m n)

lemma objEquiv_eIso_inv {D : ℕ} (z : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋D⦌) (t : Fin (D + 1)) :
    prodStdSimplex.objEquiv ((eIso.{u} m n).inv.app (op ⦋D⦌) (opObjEquiv.symm z)) t =
      ((prodStdSimplex.objEquiv z t.rev).1.rev, (prodStdSimplex.objEquiv z t.rev).2.rev) := rfl

/-- The reversal of a simplex of `Δ[m+1] × Δ[n]`. -/
noncomputable def revS (x : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}).S) : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}).S :=
  S.mk ((eIso.{u} m n).inv.app _ (opObjEquiv.symm x.simplex))

/-- **The data of a cell of the reversed pairing**: the reversed type (I) walk of the core pairing,
and the reversed index. -/
lemma lastCell_data {i : ℕ} (c : (Q.{u} m n).rankFunction.Cell i) :
    ∃ s : pairingCore.Type₁.{u} (0 : Fin (m + 1)) n, c.index.val + s.index.val = c.dim + 1 ∧ c.dim = s.d ∧
      S.mk (yonedaEquiv c.map) = revS (S.mk (zs s)) := by
  obtain ⟨⟨b, hb⟩, hr⟩ := c
  obtain ⟨y, rfl⟩ := (Subcomplex.N.orderIsoOfIso (eIso m n) (eIso_preimage m n)).symm.surjective b
  have hy : y ∈ (P.{u} (0 : Fin (m + 1)) n).op.II := by
    simp only [Subcomplex.Pairing.ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
    exact hb
  obtain ⟨x, rfl⟩ := Subcomplex.N.opEquiv.symm.surjective y
  have hx : x ∈ (P.{u} (0 : Fin (m + 1)) n).II := by
    simp only [Subcomplex.Pairing.op_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hy
    exact hy
  obtain ⟨s, h1, h2, h3⟩ := II_data ⟨x, hx⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have i1 := Subcomplex.Pairing.ofIso_index (P.{u} (0 : Fin (m + 1)) n).op (eIso m n) (eIso_preimage m n)
      ⟨_, hy⟩ (d := x.dim) rfl
    have i2 := SimplexIndex.index_op ((P.{u} (0 : Fin (m + 1)) n).isUniquelyCodimOneFace ⟨x, hx⟩) (d := x.dim) rfl
    have i3 : (Subcomplex.Pairing.RankFunction.Cell.index ⟨⟨_, hb⟩, hr⟩ : Fin (x.dim + 2)) =
        (((P.{u} (0 : Fin (m + 1)) n).isUniquelyCodimOneFace ⟨x, hx⟩).index rfl).rev :=
      i1.trans i2
    rw [i3, Fin.val_rev]
    have := (((P.{u} (0 : Fin (m + 1)) n).isUniquelyCodimOneFace ⟨x, hx⟩).index rfl).2
    change x.dim + 2 - (_ + 1) + s.index.val = x.dim + 1
    rw [h1]
    rw [h1] at this
    have h3' : x.dim = s.d := h3
    omega
  · exact h3
  · rw [Equiv.apply_symm_apply]
    refine (S.cast_eq_self _ ((Q.{u} m n).isUniquelyCodimOneFace _).dim_eq).trans ?_
    have hp := Subcomplex.Pairing.ofIso_p (P.{u} (0 : Fin (m + 1)) n).op (eIso m n) (eIso_preimage m n) ⟨_, hy⟩
    refine (congrArg (fun z => z.1.toS) hp).trans ?_
    change revS ((P.{u} (0 : Fin (m + 1)) n).p ⟨x, hx⟩).1.toS = _
    rw [h2]

lemma vert_revS {D : ℕ} (z : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋D⦌) (t : ℕ) (ht : t ≤ D) :
    vert (revS (S.mk z)) t = ((vert (S.mk z) (D - t)).1.rev, (vert (S.mk z) (D - t)).2.rev) := by
  change vert (S.mk ((eIso.{u} m n).inv.app (op ⦋D⦌) (opObjEquiv.symm z))) t = _
  rw [vert_mk _ t (by omega), vert_mk _ (D - t) (by omega), objEquiv_eIso_inv]
  have : (⟨t, by omega⟩ : Fin (D + 1)).rev = ⟨D - t, by omega⟩ := Fin.ext (by simp)
  rw [this]

/-- **Reversed cells are never attached along an initial horn.** -/
lemma lastCell_ne_zero {i : ℕ} (c : (Q.{u} m n).rankFunction.Cell i) : c.index ≠ 0 := by
  obtain ⟨s, h1, h2, -⟩ := lastCell_data c
  intro h
  rw [h] at h1
  have := s.index.2
  simp only [Fin.val_zero] at h1
  omega

/-- **Outer reversed cells**: if the attaching index is last, the cell has dimension at least two and
its last two vertices are `(m, n)` and `(m + 1, n)`. -/
lemma lastCell_last (hn : 1 ≤ n) {i : ℕ} (c : (Q.{u} m n).rankFunction.Cell i)
    (hl : c.index = Fin.last _) :
    1 ≤ c.dim ∧ vert (S.mk (yonedaEquiv c.map)) c.dim = (Fin.castSucc (Fin.last m), Fin.last n) ∧
      vert (S.mk (yonedaEquiv c.map)) (c.dim + 1) = (Fin.last (m + 1), Fin.last n) := by
  obtain ⟨s, h1, h2, h3⟩ := lastCell_data c
  rw [hl, Fin.val_last] at h1
  have hi : s.index = 0 := Fin.ext (show s.index.val = 0 by omega)
  obtain ⟨-, h0', h1'⟩ := type1_zero s hi
  have hd := type1_zero_dim hn s hi
  refine ⟨by omega, ?_, ?_⟩
  · rw [h3, h2, vert_revS _ _ (by omega), show s.d + 1 - s.d = 1 by omega, vert_mk _ 1 (by omega)]
    change ((prodStdSimplex.objEquiv (zs s) 1).1.rev, (prodStdSimplex.objEquiv (zs s) 1).2.rev) = _
    rw [h1']
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · rw [h3, h2, vert_revS _ _ (by omega), show s.d + 1 - (s.d + 1) = 0 by omega, vert_mk _ 0 (by omega)]
    change ((prodStdSimplex.objEquiv (zs s) 0).1.rev, (prodStdSimplex.objEquiv (zs s) 0).2.rev) = _
    rw [h0']
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))

/-- The edge `(m, n) → (m + 1, n)` of `Δ[m + 1] × Δ[n]`. -/
def exL (m n : ℕ) : (Δ[m + 1] ⊗ Δ[n] : SSet.{u}) _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i => ⟨m + i.val, by
      have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i i' h => show m + i.val ≤ m + i'.val by have : i.val ≤ i'.val := h; omega⟩),
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (Fin.last n)))

lemma exL_mem (hn : 1 ≤ n) (k : Fin (m + 2)) :
    exL.{u} m n ∈ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).obj _ := by
  refine (Subcomplex.mem_unionProd_iff _ _ (exL.{u} m n)).2 (Or.inl ?_)
  rw [mem_boundary_iff_notMem_range]
  refine ⟨0, ?_⟩
  rintro ⟨t, ht⟩
  have := congrArg Fin.val ht
  change n = 0 at this
  omega

/-- The prescribed edge `(m, n) → (m + 1, n)` as a simplex of the given union. -/
noncomputable def edgeL (hn : 1 ≤ n) (k : Fin (m + 2)) :
    (Δ[1] : SSet.{u}) ⟶ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n] : SSet.{u}) :=
  Subcomplex.lift (SSet.yonedaEquiv.symm (exL m n)) (by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact exL_mem hn k)

lemma edgeL_ι (hn : 1 ≤ n) (k : Fin (m + 2)) :
    edgeL.{u} hn k ≫ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι = SSet.yonedaEquiv.symm (exL m n) := rfl

/-- The map `[1] → [N]`, `i ↦ N - 1 + i`, underlying `hornEdgeLast`. -/
def θL (N : ℕ) (hN : 2 ≤ N) : ⦋1⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨N - 1 + i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show N - 1 + i.val ≤ N - 1 + i'.val by have : i.val ≤ i'.val := h; omega⟩

lemma hornEdgeLast_ι' (N : ℕ) (hN : 2 ≤ N) :
    hornEdgeLast.{u} N hN ≫ (horn N (Fin.last N)).ι = stdSimplex.map (θL N hN) := rfl

/-- **The last edge of an outer reversed cell is the prescribed edge** `(m, n) → (m + 1, n)`. -/
lemma edgeL_eq (hn : 1 ≤ n) {i : ℕ} (c : (Q.{u} m n).rankFunction.Cell i) (hl : c.index = Fin.last _)
    (hN : 2 ≤ c.dim + 1) :
    stdSimplex.map (θL _ hN) ≫ c.map = SSet.yonedaEquiv.symm (exL m n) := by
  obtain ⟨-, h0', h1'⟩ := lastCell_last hn c hl
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
  apply prodStdSimplex.objEquiv.injective
  refine DFunLike.ext _ _ fun ⟨t, ht⟩ => ?_
  rw [← prodStdSimplex.objEquiv_naturality]
  change prodStdSimplex.objEquiv (yonedaEquiv c.map) ⟨c.dim + 1 - 1 + t, _⟩ = _
  rw [vert_mk _ _ (by omega)] at h0'
  rw [vert_mk _ _ (by omega)] at h1'
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl
  · rw [show (⟨c.dim + 1 - 1 + 0, _⟩ : Fin (c.dim + 1 + 1)) = ⟨c.dim, by omega⟩ from Fin.ext (by simp), h0']
    exact Prod.ext (Fin.ext (by simp; rfl)) rfl
  · rw [show (⟨c.dim + 1 - 1 + 1, _⟩ : Fin (c.dim + 1 + 1)) = ⟨c.dim + 1, by omega⟩ from Fin.ext (by simp), h1']
    exact Prod.ext (Fin.ext (by simp; rfl)) rfl

/-- A last horn with inverse data on the last edge has a relative filler. -/
lemma fill_last [InnerFibration p] [Quasicategory B] {N : ℕ} (hN : 2 ≤ N) {i : Fin (N + 1)} (hi : i = Fin.last N)
    (a : (horn.{u} N i : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ B) (hab : a ≫ p = (horn N i).ι ≫ b)
    (e g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = e) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = e)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e)
    (he : ∀ h : Subcomplex.range (stdSimplex.map (θL N hN)) ≤ horn N i, Subcomplex.lift _ h ≫ a = e) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N i).ι ≫ l = a ∧ l ≫ p = b := by
  subst hi
  have h : Subcomplex.range (stdSimplex.map (θL N hN)) ≤ horn N (Fin.last N) := by
    rw [← hornEdgeLast_ι']
    rintro U _ ⟨x, rfl⟩
    exact ((hornEdgeLast.{u} N hN).app U x).2
  have e' : Subcomplex.lift _ h = hornEdgeLast.{u} N hN := by
    rw [← cancel_mono (horn N (Fin.last N)).ι]; rfl
  have he' := he h
  rw [e'] at he'
  subst he'
  exact hornLast_lift p hN a b hab g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

/-- **Extreme-edge relative product horn extension, `k = b`**: for an inner fibration `p : E → B` over
a quasicategory and `n ≥ 1`, a map from `(Λ^{m+1}[m+1] × Δ[n]) ∪ (Δ[m+1] × ∂Δ[n])` to `E` over
`b : Δ[m+1] × Δ[n] → B` extends over `b`, provided the prescribed edge `e = (m, n) → (m+1, n)` has an
inverse `g` and both inverse triangles `α = (e, g, 1)`, `β = (g, e, 1)` in `E`. The cells are those of
the reversed pairing; only the last horns are outer, and their last edge is `e`. -/
theorem lift_last [InnerFibration p] [Quasicategory B] (hn : 1 ≤ n)
    (φ : (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n] : SSet.{u}) ⟶ E) (b : Δ[m + 1] ⊗ Δ[n] ⟶ B)
    (hφ : φ ≫ p = (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).ι ≫ b)
    (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = edgeL hn _ ≫ φ) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ edgeL hn _ ≫ φ)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = edgeL hn _ ≫ φ)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ edgeL hn _ ≫ φ) :
    ∃ L : Δ[m + 1] ⊗ Δ[n] ⟶ E,
      (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).ι ≫ L = φ ∧ L ≫ p = b := by
  refine PairingLift.exists_lift (f := (Q.{u} m n).rankFunction) hφ ?_
  intro r ψ hψ c
  have hab : (c.mapHorn ≫ ψ) ≫ p = c.horn.ι ≫ c.map ≫ b := by
    rw [Category.assoc, hψ.1, ← Category.assoc, Subcomplex.Pairing.RankFunction.Cell.mapHorn_ι,
      Category.assoc]
  by_cases hl : c.index = Fin.last _
  · have hN : 2 ≤ c.dim + 1 := by have := (lastCell_last hn c hl).1; omega
    refine fill_last p hN hl _ _ hab _ g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁ fun h => ?_
    have key : Subcomplex.lift _ h ≫ c.mapHorn =
        edgeL hn _ ≫ Subcomplex.homOfLE ((Q.{u} m n).rankFunction.le_filtration r) := by
      rw [← cancel_mono (Subcomplex.Pairing.RankFunction.filtration _ r).ι, Category.assoc,
        Subcomplex.Pairing.RankFunction.Cell.mapHorn_ι, ← Category.assoc, Subcomplex.lift_ι,
        edgeL_eq hn c hl hN, Category.assoc, Subcomplex.homOfLE_ι, edgeL_ι]
    rw [← Category.assoc, key, Category.assoc, hψ.2]
  · exact CompFilt.innerLift p (Fin.pos_iff_ne_zero.2 (lastCell_ne_zero c))
      (Fin.lt_last_iff_ne_last.2 hl) _ _ hab

end ExtremeEdge

end StableAdams.SectionedFibrationClassification
