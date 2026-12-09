module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.RectangularMatrix
public import StableAdams.CategoryTheory.Monoidal.Permutative.Basic
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization `S⁻¹𝒰` of the unitary category: arrows and composition

localization `S⁻¹S` of the unitary groupoid `S = 𝒰` has objects pairs `(m, n)` (formally `[ℂ^m] − [ℂ^n]`). An
arrow `(m, n) → (M, N)` is an equivalence class of a complement `c` (with `M = m + c`, `N = n + c`) and unitaries of
`ℂ^m ⊕ ℂ^c ≅ ℂ^M` and `ℂ^n ⊕ ℂ^c ≅ ℂ^N`, modulo `U(c)`. We use an exact, quotient-free model of these classes: an
arrow is a triple

* `α : ℂ^m → ℂ^M`, an isometry (`α*α = 1`);
* `β : ℂ^n → ℂ^N`, an isometry (`β*β = 1`);
* `φ : ℂ^N → ℂ^M`, a partial isometry from `(ran β)^⊥` onto `(ran α)^⊥`
  (`φ*φ + ββ* = 1`, `φφ* + αα* = 1`, `α*φ = 0`, `φβ = 0`).

Indeed `U(c)` acts freely on the pair of complements, and `(α, β, φ)` is a complete invariant of the class. Matrices
are stored as finitely supported `ℕ × ℕ` values (`RS`).

* **`SMor`**, `SMor.ext`;
* **`sId a`**, the identity `(1, 1, 0)`;
* **`sComp f g`**, the composite `(α'α, β'β, α'φβ'* + φ')`. All six equations are proved for the composite;
* the category laws **`sComp_sId`**, **`sId_sComp`**, **`sComp_assoc`**.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- **The arrows of `S⁻¹𝒰`.** -/
@[ext]
structure SMor where
  m : ℕ
  n : ℕ
  M : ℕ
  N : ℕ
  α : ℕ → ℕ → ℂ
  β : ℕ → ℕ → ℂ
  φ : ℕ → ℕ → ℂ
  hrank : m + N = n + M
  sα : RS M m α
  sβ : RS N n β
  sφ : RS M N φ
  e1 : mmV M (ctV α) α = idV m
  e2 : mmV N (ctV β) β = idV n
  e3 : mmV M (ctV φ) φ + mmV n β (ctV β) = idV N
  e4 : mmV N φ (ctV φ) + mmV m α (ctV α) = idV M
  e5 : mmV M (ctV α) φ = 0
  e6 : mmV N φ β = 0

theorem rowS {r c : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) : ∀ k l, r ≤ k → A k l = 0 :=
  fun k l hk => h k l (Or.inl hk)

theorem colS {r c : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) : ∀ k l, c ≤ l → A k l = 0 :=
  fun k l hl => h k l (Or.inr hl)

/-- Rewriting a product inside a right-nested product. -/
theorem aeq {N M : ℕ} {A B C : ℕ → ℕ → ℂ} (h : mmV M A B = C) (X : ℕ → ℕ → ℂ) :
    mmV M A (mmV N B X) = mmV N C X := by
  rw [← mmV_assoc, h]

theorem rowsMM {N r : ℕ} {A : ℕ → ℕ → ℂ} (B : ℕ → ℕ → ℂ) (hA : ∀ k l, r ≤ k → A k l = 0) :
    ∀ k l, r ≤ k → mmV N A B k l = 0 := fun k l hk => by
  simp only [mmV]; exact Finset.sum_eq_zero fun p _ => by rw [hA k p hk, zero_mul]

/-! ### Identities -/

/-- **The identity arrow** of `(a₁, a₂)`. -/
def sId (a : ℕ × ℕ) : SMor where
  m := a.1
  n := a.2
  M := a.1
  N := a.2
  α := idV a.1
  β := idV a.2
  φ := 0
  hrank := Nat.add_comm _ _
  sα := RS_idV _
  sβ := RS_idV _
  sφ := RS_zero _ _
  e1 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e2 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e3 := by rw [ctV_zero, mmV_zero_right, zero_add, ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e4 := by rw [ctV_zero, mmV_zero_right, zero_add, ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e5 := mmV_zero_right _ _
  e6 := mmV_zero_left _ _

/-! ### Composition -/

section Comp

variable (f g : SMor)

theorem comp_e1 (hM : f.M = g.m) : mmV g.M (ctV (mmV g.m g.α f.α)) (mmV g.m g.α f.α) = idV f.m := by
  rw [ctV_mmV, mmV_assoc, aeq g.e1, mmV_idV_left (hM ▸ rowS f.sα) le_rfl, ← hM, f.e1]

theorem comp_e2 (hN : f.N = g.n) : mmV g.N (ctV (mmV g.n g.β f.β)) (mmV g.n g.β f.β) = idV f.n := by
  rw [ctV_mmV, mmV_assoc, aeq g.e2, mmV_idV_left (hN ▸ rowS f.sβ) le_rfl, ← hN, f.e2]

/-- The composite complement map `α' φ β'* + φ'`. -/
def compφ : ℕ → ℕ → ℂ := mmV g.n (mmV g.m g.α f.φ) (ctV g.β) + g.φ

theorem comp_e5 (hM : f.M = g.m) : mmV g.M (ctV (mmV g.m g.α f.α)) (compφ f g) = 0 := by
  rw [compφ, ctV_mmV, mmV_add_right]
  simp only [mmV_assoc]
  rw [g.e5, mmV_zero_right, add_zero, aeq g.e1, mmV_idV_left (rowsMM _ (hM ▸ rowS f.sφ)) le_rfl, ← mmV_assoc,
    ← hM, f.e5, mmV_zero_left]

theorem comp_e6 (hN : f.N = g.n) : mmV g.N (compφ f g) (mmV g.n g.β f.β) = 0 := by
  rw [compφ, mmV_add_left]
  simp only [mmV_assoc]
  rw [aeq g.e6, mmV_zero_left, add_zero, aeq g.e2, mmV_idV_left (hN ▸ rowS f.sβ) le_rfl, ← hN, f.e6,
    mmV_zero_right]

theorem comp_e3 (hM : f.M = g.m) (hN : f.N = g.n) :
    mmV g.M (ctV (compφ f g)) (compφ f g) + mmV f.n (mmV g.n g.β f.β) (ctV (mmV g.n g.β f.β)) = idV g.N := by
  have h5' : mmV g.M (ctV g.φ) g.α = 0 := by
    rw [← ctV_ctV g.α, ← ctV_mmV, g.e5, ctV_zero]
  have t1 : mmV g.M (mmV g.n g.β (mmV g.m (ctV f.φ) (ctV g.α))) (mmV g.n (mmV g.m g.α f.φ) (ctV g.β)) =
      mmV g.n g.β (mmV g.m (ctV f.φ) (mmV g.n f.φ (ctV g.β))) := by
    simp only [mmV_assoc]
    rw [aeq g.e1, mmV_idV_left (rowsMM _ (hM ▸ rowS f.sφ)) le_rfl]
  have t2 : mmV g.M (mmV g.n g.β (mmV g.m (ctV f.φ) (ctV g.α))) g.φ = 0 := by
    simp only [mmV_assoc]
    rw [g.e5, mmV_zero_right, mmV_zero_right]
  have t3 : mmV g.M (ctV g.φ) (mmV g.n (mmV g.m g.α f.φ) (ctV g.β)) = 0 := by
    rw [mmV_assoc, aeq h5', mmV_zero_left]
  have t5 : mmV f.n (mmV g.n g.β f.β) (ctV (mmV g.n g.β f.β)) =
      mmV g.n g.β (mmV f.n f.β (mmV g.n (ctV f.β) (ctV g.β))) := by
    rw [ctV_mmV, mmV_assoc]
  have key : mmV g.n g.β (mmV g.m (ctV f.φ) (mmV g.n f.φ (ctV g.β))) +
      mmV g.n g.β (mmV f.n f.β (mmV g.n (ctV f.β) (ctV g.β))) = mmV g.n g.β (ctV g.β) := by
    rw [← mmV_add_right, ← mmV_assoc g.n g.m, ← mmV_assoc g.n f.n, ← mmV_add_left, ← hM, f.e3, hN,
      mmV_idV_left (rowS (RS_ctV g.sβ)) le_rfl]
  rw [t5, compφ, ctV_add, ctV_mmV, ctV_mmV, ctV_ctV, mmV_add_left, mmV_add_right, mmV_add_right, t1, t2, t3,
    add_zero, zero_add, add_right_comm, key, add_comm]
  exact g.e3

theorem comp_e4 (hM : f.M = g.m) (hN : f.N = g.n) :
    mmV g.N (compφ f g) (ctV (compφ f g)) + mmV f.m (mmV g.m g.α f.α) (ctV (mmV g.m g.α f.α)) = idV g.M := by
  have h6' : mmV g.N (ctV g.β) (ctV g.φ) = 0 := by
    rw [← ctV_mmV, g.e6, ctV_zero]
  have t1 : mmV g.N (mmV g.n (mmV g.m g.α f.φ) (ctV g.β)) (mmV g.n g.β (mmV g.m (ctV f.φ) (ctV g.α))) =
      mmV g.m g.α (mmV g.n f.φ (mmV g.m (ctV f.φ) (ctV g.α))) := by
    simp only [mmV_assoc]
    rw [aeq g.e2, mmV_idV_left (rowsMM _ (hN ▸ rowS (RS_ctV f.sφ))) le_rfl]
  have t2 : mmV g.N (mmV g.n (mmV g.m g.α f.φ) (ctV g.β)) (ctV g.φ) = 0 := by
    simp only [mmV_assoc]
    rw [h6', mmV_zero_right, mmV_zero_right]
  have t3 : mmV g.N g.φ (mmV g.n g.β (mmV g.m (ctV f.φ) (ctV g.α))) = 0 := by
    rw [aeq g.e6, mmV_zero_left]
  have t5 : mmV f.m (mmV g.m g.α f.α) (ctV (mmV g.m g.α f.α)) =
      mmV g.m g.α (mmV f.m f.α (mmV g.m (ctV f.α) (ctV g.α))) := by
    rw [ctV_mmV, mmV_assoc]
  have key : mmV g.m g.α (mmV g.n f.φ (mmV g.m (ctV f.φ) (ctV g.α))) +
      mmV g.m g.α (mmV f.m f.α (mmV g.m (ctV f.α) (ctV g.α))) = mmV g.m g.α (ctV g.α) := by
    rw [← mmV_add_right, ← mmV_assoc g.m g.n, ← mmV_assoc g.m f.m, ← mmV_add_left, ← hN, f.e4, hM,
      mmV_idV_left (rowS (RS_ctV g.sα)) le_rfl]
  rw [t5, compφ, ctV_add, ctV_mmV, ctV_mmV, ctV_ctV, mmV_add_left, mmV_add_right, mmV_add_right, t1, t2, t3,
    add_zero, zero_add, add_right_comm, key, add_comm]
  exact g.e4

/-- **The composite** of `f : (m, n) → (M, N)` and `g : (M, N) → (M', N')`. -/
def sComp (h : (f.M, f.N) = (g.m, g.n)) : SMor where
  m := f.m
  n := f.n
  M := g.M
  N := g.N
  α := mmV g.m g.α f.α
  β := mmV g.n g.β f.β
  φ := compφ f g
  hrank := by
    have h1 := f.hrank; have h2 := g.hrank
    have hM : f.M = g.m := congrArg Prod.fst h
    have hN : f.N = g.n := congrArg Prod.snd h
    omega
  sα := RS_mmV (rowS g.sα) (colS f.sα)
  sβ := RS_mmV (rowS g.sβ) (colS f.sβ)
  sφ := RS_add (RS_mmV (rowsMM _ (rowS g.sα)) (colS (RS_ctV g.sβ))) g.sφ
  e1 := comp_e1 f g (congrArg Prod.fst h)
  e2 := comp_e2 f g (congrArg Prod.snd h)
  e3 := comp_e3 f g (congrArg Prod.fst h) (congrArg Prod.snd h)
  e4 := comp_e4 f g (congrArg Prod.fst h) (congrArg Prod.snd h)
  e5 := comp_e5 f g (congrArg Prod.fst h)
  e6 := comp_e6 f g (congrArg Prod.snd h)

end Comp

/-! ### The category laws -/

theorem sId_sComp (f : SMor) : sComp (sId (f.m, f.n)) f rfl = f :=
  SMor.ext rfl rfl rfl rfl (mmV_idV_right (colS f.sα) le_rfl) (mmV_idV_right (colS f.sβ) le_rfl)
    (by
      change mmV f.n (mmV f.m f.α 0) (ctV f.β) + f.φ = f.φ
      rw [mmV_zero_right, mmV_zero_left, zero_add])

theorem sComp_sId (f : SMor) : sComp f (sId (f.M, f.N)) rfl = f :=
  SMor.ext rfl rfl rfl rfl (mmV_idV_left (rowS f.sα) le_rfl) (mmV_idV_left (rowS f.sβ) le_rfl)
    (by
      change mmV f.N (mmV f.M (idV f.M) f.φ) (ctV (idV f.N)) + 0 = f.φ
      rw [add_zero, mmV_idV_left (rowS f.sφ) le_rfl, ctV_idV, mmV_idV_right (colS f.sφ) le_rfl])

theorem sComp_assoc (f g k : SMor) (h₁ : (f.M, f.N) = (g.m, g.n)) (h₂ : (g.M, g.N) = (k.m, k.n)) :
    sComp (sComp f g h₁) k h₂ = sComp f (sComp g k h₂) h₁ :=
  SMor.ext rfl rfl rfl rfl (mmV_assoc _ _ _ _ _).symm (mmV_assoc _ _ _ _ _).symm (by
    change mmV k.n (mmV k.m k.α (compφ f g)) (ctV k.β) + k.φ =
      mmV g.n (mmV g.m (mmV k.m k.α g.α) f.φ) (ctV (mmV k.n k.β g.β)) + compφ g k
    simp only [compφ, ctV_mmV, mmV_add_left, mmV_add_right, mmV_assoc, add_assoc])

/-! ### Tensor and symmetry -/

/-- **The tensor of arrows**: block sums of `α`, `β`, `φ`. -/
def sTen (f g : SMor) : SMor where
  m := f.m + g.m
  n := f.n + g.n
  M := f.M + g.M
  N := f.N + g.N
  α := blk2 f.M f.m f.α g.α
  β := blk2 f.N f.n f.β g.β
  φ := blk2 f.M f.N f.φ g.φ
  hrank := by have := f.hrank; have := g.hrank; omega
  sα := RS_blk2 f.sα g.sα
  sβ := RS_blk2 f.sβ g.sβ
  sφ := RS_blk2 f.sφ g.sφ
  e1 := by rw [ctV_blk2, mmV_blk2, f.e1, g.e1, ← idV_add_eq_blk2]
  e2 := by rw [ctV_blk2, mmV_blk2, f.e2, g.e2, ← idV_add_eq_blk2]
  e3 := by rw [ctV_blk2, ctV_blk2, mmV_blk2, mmV_blk2, ← blk2_add, f.e3, g.e3, ← idV_add_eq_blk2]
  e4 := by rw [ctV_blk2, ctV_blk2, mmV_blk2, mmV_blk2, ← blk2_add, f.e4, g.e4, ← idV_add_eq_blk2]
  e5 := by rw [ctV_blk2, mmV_blk2, f.e5, g.e5, blk2_zero]
  e6 := by rw [mmV_blk2, f.e6, g.e6, blk2_zero]

theorem RS_sigV (i j : ℕ) : RS (i + j) (j + i) (sigV i j) := fun k l h => by
  have := permV_supp (i + j) (flipN i j) k l (by omega)
  rwa [← sigV_eq_permV] at this

/-- **The symmetry** `(a₁ + b₁, a₂ + b₂) → (b₁ + a₁, b₂ + a₂)`: block transpositions, with no complement. -/
def sSym (a b : ℕ × ℕ) : SMor where
  m := a.1 + b.1
  n := a.2 + b.2
  M := b.1 + a.1
  N := b.2 + a.2
  α := sigV b.1 a.1
  β := sigV b.2 a.2
  φ := 0
  hrank := by omega
  sα := RS_sigV _ _
  sβ := RS_sigV _ _
  sφ := RS_zero _ _
  e1 := by rw [ctV_sigV, mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  e2 := by rw [ctV_sigV, mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  e3 := by rw [ctV_zero, mmV_zero_right, zero_add, ctV_sigV, mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  e4 := by rw [ctV_zero, mmV_zero_right, zero_add, ctV_sigV, mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  e5 := mmV_zero_right _ _
  e6 := mmV_zero_left _ _

theorem sTen_sId (a b : ℕ × ℕ) : sTen (sId a) (sId b) = sId (a.1 + b.1, a.2 + b.2) :=
  SMor.ext rfl rfl rfl rfl (idV_add_eq_blk2 _ _).symm (idV_add_eq_blk2 _ _).symm (blk2_zero _ _)

theorem sTen_sComp (f f' g g' : SMor) (h : (f.M, f.N) = (f'.m, f'.n)) (h' : (g.M, g.N) = (g'.m, g'.n)) :
    sTen (sComp f f' h) (sComp g g' h') =
      sComp (sTen f g) (sTen f' g') (by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        have h3 := congrArg Prod.fst h'; have h4 := congrArg Prod.snd h'
        simp only at h1 h2 h3 h4
        show (f.M + g.M, f.N + g.N) = (f'.m + g'.m, f'.n + g'.n)
        rw [h1, h2, h3, h4]) := by
  have hM : f.M = f'.m := congrArg Prod.fst h
  have hN : f.N = f'.n := congrArg Prod.snd h
  have gM : g.M = g'.m := congrArg Prod.fst h'
  have gN : g.N = g'.n := congrArg Prod.snd h'
  refine SMor.ext rfl rfl rfl rfl ?_ ?_ ?_
  · change blk2 f'.M f.m (mmV f'.m f'.α f.α) (mmV g'.m g'.α g.α) =
      mmV (f'.m + g'.m) (blk2 f'.M f'.m f'.α g'.α) (blk2 f.M f.m f.α g.α)
    rw [hM, mmV_blk2]
  · change blk2 f'.N f.n (mmV f'.n f'.β f.β) (mmV g'.n g'.β g.β) =
      mmV (f'.n + g'.n) (blk2 f'.N f'.n f'.β g'.β) (blk2 f.N f.n f.β g.β)
    rw [hN, mmV_blk2]
  · change blk2 f'.M f'.N (compφ f f') (compφ g g') =
      mmV (f'.n + g'.n) (mmV (f'.m + g'.m) (blk2 f'.M f'.m f'.α g'.α) (blk2 f.M f.N f.φ g.φ))
        (ctV (blk2 f'.N f'.n f'.β g'.β)) + blk2 f'.M f'.N f'.φ g'.φ
    rw [hM, hN, mmV_blk2, ctV_blk2, mmV_blk2, ← blk2_add]
    rfl

theorem sTen_assoc (f g k : SMor) : sTen (sTen f g) k = sTen f (sTen g k) :=
  SMor.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
    (blk2_assoc _ _ _ _ _ _ _) (blk2_assoc _ _ _ _ _ _ _) (blk2_assoc _ _ _ _ _ _ _)

theorem sId_zero_sTen (f : SMor) : sTen (sId (0, 0)) f = f :=
  SMor.ext (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _)
    (blk2_zero_left (idV 0) f.α) (blk2_zero_left (idV 0) f.β) (blk2_zero_left 0 f.φ)

theorem sTen_sId_zero (f : SMor) : sTen f (sId (0, 0)) = f :=
  SMor.ext (Nat.add_zero _) (Nat.add_zero _) (Nat.add_zero _) (Nat.add_zero _)
    (blk2_zero_right f.sα (idV 0) idV_zero) (blk2_zero_right f.sβ (idV 0) idV_zero)
    (blk2_zero_right f.sφ 0 fun _ _ => rfl)

theorem sym_natural' (f g : SMor) :
    sComp (sTen f g) (sSym (f.M, f.N) (g.M, g.N)) rfl = sComp (sSym (f.m, f.n) (g.m, g.n)) (sTen g f) rfl := by
  refine SMor.ext rfl rfl rfl rfl ?_ ?_ ?_
  · exact sigV_mmV_blk2 f.sα g.sα
  · exact sigV_mmV_blk2 f.sβ g.sβ
  · change mmV (f.N + g.N) (mmV (f.M + g.M) (sigV g.M f.M) (blk2 f.M f.N f.φ g.φ)) (ctV (sigV g.N f.N)) + 0 =
      mmV (g.n + f.n) (mmV (g.m + f.m) (blk2 g.M g.m g.α f.α) 0) (ctV (blk2 g.N g.n g.β f.β)) +
        blk2 g.M g.N g.φ f.φ
    rw [add_zero, mmV_zero_right, mmV_zero_left, zero_add, sigV_mmV_blk2 f.sφ g.sφ, ctV_sigV, mmV_assoc,
      mmV_congr_size (show f.N + g.N = g.N + f.N from Nat.add_comm _ _) (sigV g.N f.N), sigV_mul_sigV,
      mmV_idV_right (colS (RS_blk2 g.sφ f.sφ)) le_rfl]

theorem sSym_zero_left (a : ℕ × ℕ) : sSym (0, 0) a = sId a :=
  SMor.ext (Nat.zero_add _) (Nat.zero_add _) (Nat.add_zero _) (Nat.add_zero _)
    (sigV_zero_right _) (sigV_zero_right _) rfl

theorem sSym_zero_right (a : ℕ × ℕ) : sSym a (0, 0) = sId a :=
  SMor.ext (Nat.add_zero _) (Nat.add_zero _) (Nat.zero_add _) (Nat.zero_add _)
    (sigV_zero_left _) (sigV_zero_left _) rfl

theorem sSym_sSym (a b : ℕ × ℕ) : sComp (sSym a b) (sSym b a) rfl = sId (a.1 + b.1, a.2 + b.2) := by
  refine SMor.ext rfl rfl rfl rfl ?_ ?_ ?_
  · change mmV (b.1 + a.1) (sigV a.1 b.1) (sigV b.1 a.1) = idV (a.1 + b.1)
    rw [mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  · change mmV (b.2 + a.2) (sigV a.2 b.2) (sigV b.2 a.2) = idV (a.2 + b.2)
    rw [mmV_congr_size (Nat.add_comm _ _), sigV_mul_sigV]
  · change mmV (b.2 + a.2) (mmV (b.1 + a.1) (sigV a.1 b.1) 0) (ctV (sigV a.2 b.2)) + 0 = 0
    rw [mmV_zero_right, mmV_zero_left, add_zero]

/-- The hexagon on values: `σ_{k, i+j} = (σ_{k,i} ⊕ 1_j)(1_i ⊕ σ_{k,j})`. -/
theorem sigV_hexagon' (i j k : ℕ) :
    sigV k (i + j) = mmV (i + k + j) (blk2 (k + i) (i + k) (sigV k i) (idV j)) (blk2 i i (idV i) (sigV k j)) := by
  have h := congrArg ctV (sigV_hexagon i j k)
  rw [ctV_sigV, ctV_mmV, blk_eq_blk2, blk_eq_blk2, ctV_blk2, ctV_blk2, ctV_idV, ctV_idV, ctV_sigV, ctV_sigV] at h
  rw [h, show k + i = i + k from Nat.add_comm _ _]
  exact mmV_congr_size (by omega) _ _

theorem sSym_hexagon (a b c : ℕ × ℕ) :
    sSym (a.1 + b.1, a.2 + b.2) c =
      sComp (sTen (sId a) (sSym b c)) (sTen (sSym a c) (sId b))
        (by simp only [sTen, sId, sSym, Prod.mk.injEq]; omega) := by
  refine SMor.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (by simp only [sTen, sComp, sId, sSym]; omega)
    (by simp only [sTen, sComp, sId, sSym]; omega) ?_ ?_ ?_
  · exact sigV_hexagon' _ _ _
  · exact sigV_hexagon' _ _ _
  · change (0 : ℕ → ℕ → ℂ) = mmV _ (mmV _ _ (blk2 a.1 a.2 0 0)) _ + blk2 (c.1 + a.1) (c.2 + a.2) 0 0
    rw [blk2_zero, blk2_zero, mmV_zero_right, mmV_zero_left, add_zero]

/-! ### The permutative category -/

/-- **The localization `S⁻¹𝒰` as a strict permutative category.** -/
abbrev sPermCat : StableAdams.SectionedFibrationClassification.PermCat.{0} where
  Ob := ℕ × ℕ
  Mor := SMor
  src f := (f.m, f.n)
  tgt f := (f.M, f.N)
  ident := sId
  comp := sComp
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  ident_comp f := sId_sComp f
  comp_ident f := sComp_sId f
  assoc f g k h₁ h₂ := sComp_assoc f g k h₁ h₂
  unit := (0, 0)
  tensorOb a b := (a.1 + b.1, a.2 + b.2)
  tensorMor := sTen
  src_tensor _ _ := rfl
  tgt_tensor _ _ := rfl
  tensor_ident a b := sTen_sId a b
  tensor_comp f f' g g' h h' := sTen_sComp f f' g g' h h'
  tensorOb_assoc a b c := Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  tensorMor_assoc f g k := sTen_assoc f g k
  unit_tensorOb a := Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  tensorOb_unit a := Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  unit_tensorMor f := sId_zero_sTen f
  tensorMor_unit f := sTen_sId_zero f
  sym := sSym
  src_sym _ _ := rfl
  tgt_sym _ _ := rfl
  sym_natural f g := sym_natural' f g
  sym_unit_left a := sSym_zero_left a
  sym_unit_right a := sSym_zero_right a
  sym_sym a b := sSym_sSym a b
  hexagon a b c := sSym_hexagon a b c

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
