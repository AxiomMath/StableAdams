module

public import StableAdams.Topology.CWComplex.Classical.ReducedSuspension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.CWComplex.Classical.CollapseQuotient
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CellularMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Iterated reduced suspensions of realizations: cells, dimensions and cellular maps

* `PtCW`: pointed Hausdorff CW complexes (a CW structure on `univ`) whose basepoint is a
  `0`-cell; `PtCW.susp` is the ordered reduced suspension `Σ X = (I ×_k X)/~` of
  `StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp` with its product-and-quotient CW structure, and
  `iterSusp k = Σ ∘ ⋯ ∘ Σ` with each new interval outermost (`iterSusp_succ`);
* `susp_cellZeroUnique`, `susp_cellSuccEquiv`: the suspension `Σ X` has exactly one `0`-cell (the
  collapsed point) and one `(a+1)`-cell for each nonbasepoint `a`-cell of `X`; `Σᵏ X` has no cells
  in dimensions `1, …, k - 1` (`iterSusp_isEmpty_cell`), and every nonbasepoint cell of `Σᵏ X` has
  dimension `≥ k` (`le_dim_of_ne_basepoint`), with no connectivity, finiteness or dimension
  assumption on `X`;
* `susp_cellular`, `iterSusp_cellular`: suspensions of based cellular maps are cellular;
* `realPtCW K`: the realization `|K|` of a pointed simplicial set with its fixed CW structure and
  the basepoint `0`-cell; realized simplicial maps are cellular (`TwoSidedNerveBarComparison.Cellular`), hence so are
  all their iterated suspensions (`iterSusp_realMap_cellular`).
-/

open Topology Set Metric unitInterval CategoryTheory

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

open Topology.RelCWComplex StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

/-! ### Skeleta -/

lemma mem_skeletonLT_iff {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (n : ℕ∞) (x : X) :
    x ∈ (skeletonLT C n : Set X) ↔ ∃ m : ℕ, (m : ℕ∞) < n ∧ ∃ j : cell C m, x ∈ closedCell m j := by
  rw [coe_skeletonLT]
  simp only [mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (h | h)
    · exact absurd h (by simp)
    · exact h
  · intro h; exact Or.inr h

/-- A map is cellular if it maps every skeleton into the corresponding skeleton. -/
def IsCellular {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [T2Space X']
    [CWComplex (univ : Set X)] [CWComplex (univ : Set X')] (f : X → X') : Prop :=
  ∀ n : ℕ∞, f '' (skeletonLT (univ : Set X) n : Set X) ⊆ (skeletonLT (univ : Set X') n : Set X')

section OneStep

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (x₀ : X) (c₀ : cell (univ : Set X) 0) (hc₀ : closedCell 0 c₀ = {x₀})

/-- Points of a closed cell of `Σ X`: the collapsed point, or `[t, x]` with `x` in a closed
`d`-cell of `X`, `d + 1 ≤ m`. -/
lemma mem_closedCell_susp {m : ℕ} (c : letI := suspCW x₀ c₀ hc₀; cell (univ : Set (Susp x₀)) m)
    {q : Susp x₀} (hq : letI := suspCW x₀ c₀ hc₀; q ∈ closedCell (C := univ) m c) :
    q = Susp.pt x₀ ∨ ∃ d, d + 1 ≤ m ∧ ∃ (j : cell (univ : Set X) d) (t : I) (x : X),
      x ∈ closedCell (C := (univ : Set X)) d j ∧ q = Susp.mk x₀ (show KSpace (I × X) from (t, x)) := by
  letI := suspCW x₀ c₀ hc₀
  rcases c with ⟨c, hc⟩ | ⟨⟨h⟩⟩
  · rcases m with _ | d
    · rcases c with ⟨j, b⟩ | e
      · exact absurd (Or.inl rfl) hc
      · exact PEmpty.elim e
    · rcases c with ⟨j, b⟩ | j
      · exact absurd (Or.inl rfl) hc
      · have h1 := closedCell_inl (isCollapse_suspMap x₀ c₀ hc₀) (collSub_nonempty x₀ c₀ hc₀)
          ⟨Sum.inr j, hc⟩
        change q ∈ closedCell (C := (univ : Set (Susp x₀))) (d + 1) (Sum.inl ⟨Sum.inr j, hc⟩)
          at hq
        rw [h1] at hq
        obtain ⟨y, hy, rfl⟩ := hq
        have hy' : (y : X × I) ∈ closedCell (C := (univ : Set X)) d j ×ˢ univ :=
          Eq.mp (congrArg ((y : X × I) ∈ ·) (closedCell_prod_inr (A := (univ : Set X)) d j)) hy
        exact Or.inr ⟨d, le_rfl, j, y.1.2, y.1.1, hy'.1, rfl⟩
  · obtain ⟨h⟩ := h
    subst h
    have h1 := closedCell_suspPtCell x₀ c₀ hc₀
    change q ∈ closedCell (C := (univ : Set (Susp x₀))) 0 (suspPtCell x₀ c₀ hc₀) at hq
    rw [h1] at hq
    exact Or.inl hq

lemma pt_mem_skeletonLT {n : ℕ∞} (hn : 0 < n) :
    letI := suspCW x₀ c₀ hc₀
    haveI := t2Space_susp x₀ c₀ hc₀
    Susp.pt x₀ ∈ (skeletonLT (univ : Set (Susp x₀)) n : Set (Susp x₀)) := by
  letI := suspCW x₀ c₀ hc₀
  haveI := t2Space_susp x₀ c₀ hc₀
  rw [mem_skeletonLT_iff]
  refine ⟨0, by exact_mod_cast hn, suspPtCell x₀ c₀ hc₀, ?_⟩
  rw [closedCell_suspPtCell]
  rfl

lemma mk_mem_skeletonLT {d : ℕ} (j : cell (univ : Set X) d) {x : X}
    (hx : x ∈ closedCell (C := (univ : Set X)) d j) (t : I) {n : ℕ∞} (hn : ((d + 1 : ℕ) : ℕ∞) < n) :
    letI := suspCW x₀ c₀ hc₀
    haveI := t2Space_susp x₀ c₀ hc₀
    Susp.mk x₀ (show KSpace (I × X) from (t, x)) ∈
      (skeletonLT (univ : Set (Susp x₀)) n : Set (Susp x₀)) := by
  letI := suspCW x₀ c₀ hc₀
  haveI := t2Space_susp x₀ c₀ hc₀
  by_cases hj : (⟨d, j⟩ : Σ m, cell (univ : Set X) m) = ⟨0, c₀⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hj
    obtain rfl := eq_of_heq h
    rw [hc₀] at hx
    have hx' : x₀ = x := (mem_singleton_iff.1 hx).symm
    subst hx'
    have e : Susp.mk x₀ (show KSpace (I × X) from (t, x₀)) = Susp.pt x₀ :=
      Susp.mk_eq_pt (Or.inr rfl)
    rw [e]
    exact pt_mem_skeletonLT x₀ _ hc₀ (lt_of_le_of_lt (by simp) hn)
  · rw [mem_skeletonLT_iff]
    refine ⟨d + 1, hn, suspCell x₀ c₀ hc₀ ⟨j, hj⟩, ?_⟩
    rw [closedCell_susp_succ]
    exact ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩

variable {X' : Type u} [TopologicalSpace X'] [T2Space X'] [CWComplex (univ : Set X')]
  (x₀' : X') (c₀' : cell (univ : Set X') 0) (hc₀' : closedCell 0 c₀' = {x₀'})

/-- **The suspension of a based cellular map is cellular** for the product-and-quotient CW
structures. -/
theorem susp_cellular (f : C(X, X')) (hf : f x₀ = x₀') (hcell : IsCellular f) :
    letI := suspCW x₀ c₀ hc₀
    letI := suspCW x₀' c₀' hc₀'
    haveI := t2Space_susp x₀ c₀ hc₀
    haveI := t2Space_susp x₀' c₀' hc₀'
    IsCellular (Susp.map f hf) := by
  letI := suspCW x₀ c₀ hc₀
  letI := suspCW x₀' c₀' hc₀'
  haveI := t2Space_susp x₀ c₀ hc₀
  haveI := t2Space_susp x₀' c₀' hc₀'
  intro n
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_skeletonLT_iff] at hq
  obtain ⟨m, hm, c, hqc⟩ := hq
  rcases mem_closedCell_susp x₀ c₀ hc₀ c hqc with rfl | ⟨d, hdm, j, t, x, hx, rfl⟩
  · rw [Susp.map_pt]
    exact pt_mem_skeletonLT x₀' c₀' hc₀' (lt_of_le_of_lt (by simp) hm)
  · rw [Susp.map_mk]
    have hfx : f x ∈ (skeletonLT (univ : Set X') ((d + 1 : ℕ) : ℕ∞) : Set X') :=
      hcell _ ⟨x, closedCell_subset_skeletonLT d j hx, rfl⟩
    rw [mem_skeletonLT_iff] at hfx
    obtain ⟨d', hd', j', hj'⟩ := hfx
    have hd'' : d' + 1 ≤ d + 1 := by exact_mod_cast Order.add_one_le_of_lt hd'
    exact mk_mem_skeletonLT x₀' c₀' hc₀' j' hj' t
      (lt_of_le_of_lt (by exact_mod_cast hd''.trans hdm) hm)

end OneStep

/-! ### Pointed CW complexes and iterated suspensions -/

/-- A pointed Hausdorff CW complex (CW structure on `univ`) whose basepoint is a `0`-cell. -/
structure PtCW : Type (u + 1) where
  /-- the space -/
  X : Type u
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [cw : CWComplex (univ : Set X)]
  /-- the basepoint -/
  x₀ : X
  /-- the basepoint `0`-cell -/
  c₀ : cell (univ : Set X) 0
  hc₀ : closedCell 0 c₀ = {x₀}

attribute [instance] PtCW.top PtCW.t2 PtCW.cw

/-- **The ordered reduced suspension** of a pointed CW complex, with the product-and-quotient
CW structure and the collapsed point as the basepoint `0`-cell. -/
def PtCW.susp (P : PtCW.{u}) : PtCW.{u} :=
  letI := suspCW P.x₀ P.c₀ P.hc₀
  { X := Susp P.x₀
    t2 := t2Space_susp P.x₀ P.c₀ P.hc₀
    cw := suspCW P.x₀ P.c₀ P.hc₀
    x₀ := Susp.pt P.x₀
    c₀ := suspPtCell P.x₀ P.c₀ P.hc₀
    hc₀ := closedCell_suspPtCell P.x₀ P.c₀ P.hc₀ }

/-- **The `k`-fold reduced suspension**, each new interval outermost: `Σ⁰ X = X`,
`Σᵏ⁺¹ X = Σ (Σᵏ X)`. -/
def iterSusp (k : ℕ) (P : PtCW.{u}) : PtCW.{u} :=
  match k with
  | 0 => P
  | k + 1 => (iterSusp k P).susp

lemma iterSusp_succ (k : ℕ) (P : PtCW.{u}) : iterSusp (k + 1) P = (iterSusp k P).susp := rfl

lemma iterSusp_X_succ (k : ℕ) (P : PtCW.{u}) :
    (iterSusp (k + 1) P).X = Susp (iterSusp k P).x₀ := rfl

/-- `Σ X` has exactly one `0`-cell, the basepoint. -/
@[instance_reducible]
def susp_cellZeroUnique (P : PtCW.{u}) : Unique (cell (univ : Set P.susp.X) 0) :=
  suspCellZeroUnique P.x₀ P.c₀ P.hc₀

lemma susp_c₀_eq (P : PtCW.{u}) (c : cell (univ : Set P.susp.X) 0) : c = P.susp.c₀ :=
  (susp_cellZeroUnique P).uniq c

/-- The `(a+1)`-cells of `Σ X` are the nonbasepoint `a`-cells of `X`. -/
def susp_cellSuccEquiv (P : PtCW.{u}) (a : ℕ) :
    cell (univ : Set P.susp.X) (a + 1) ≃
      {j : cell (univ : Set P.X) a // (⟨a, j⟩ : Σ m, cell (univ : Set P.X) m) ≠ ⟨0, P.c₀⟩} :=
  suspCellSuccEquiv P.x₀ P.c₀ P.hc₀ a

/-- **There are no cells of `Σᵏ X` in dimensions `1, …, k - 1`.** -/
lemma iterSusp_isEmpty_cell (P : PtCW.{u}) : ∀ (k m : ℕ), 0 < m → m < k →
    IsEmpty (cell (univ : Set (iterSusp k P).X) m)
  | 0, m, _, h => absurd h (Nat.not_lt_zero m)
  | k + 1, m, h0, hk => by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    refine ⟨fun c => ?_⟩
    obtain ⟨j, hj⟩ := susp_cellSuccEquiv (iterSusp k P) d c
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- `k ≥ 1`, so the only `0`-cell of `Σᵏ X` is its basepoint
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact hj (by rw [susp_c₀_eq (iterSusp k P) j]; rfl)
    · exact (iterSusp_isEmpty_cell P k d hd (by omega)).false j

/-- **Every nonbasepoint cell of `Σᵏ X` has dimension at least `k`** (for arbitrary `X`: any
number of components, cells and dimensions). -/
theorem le_dim_of_ne_basepoint (P : PtCW.{u}) (k m : ℕ)
    (c : cell (univ : Set (iterSusp k P).X) m)
    (hc : (⟨m, c⟩ : Σ n, cell (univ : Set (iterSusp k P).X) n) ≠ ⟨0, (iterSusp k P).c₀⟩) :
    k ≤ m := by
  by_contra hlt
  push_neg at hlt
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact hc (by rw [susp_c₀_eq (iterSusp k P) c]; rfl)
  · exact (iterSusp_isEmpty_cell P k m hm hlt).false c

/-! ### Iterated suspensions of cellular maps -/

/-- A based map of pointed CW complexes. -/
structure PtCW.Hom (P P' : PtCW.{u}) where
  /-- the map -/
  f : C(P.X, P'.X)
  map_pt : f P.x₀ = P'.x₀

/-- The suspension of a based map. -/
def PtCW.Hom.susp {P P' : PtCW.{u}} (g : P.Hom P') : P.susp.Hom P'.susp :=
  ⟨Susp.map g.f g.map_pt, Susp.map_pt g.f g.map_pt⟩

/-- `Σᵏ g`, iterating with each new interval outermost. -/
def PtCW.Hom.iterSusp {P P' : PtCW.{u}} (g : P.Hom P') :
    (k : ℕ) → (Susp.iterSusp k P).Hom (Susp.iterSusp k P')
  | 0 => g
  | k + 1 => (g.iterSusp k).susp

theorem PtCW.Hom.susp_cellular {P P' : PtCW.{u}} (g : P.Hom P') (hg : IsCellular g.f) :
    IsCellular g.susp.f :=
  Susp.susp_cellular P.x₀ P.c₀ P.hc₀ P'.x₀ P'.c₀ P'.hc₀ g.f g.map_pt hg

/-- **Iterated suspensions of based cellular maps are cellular.** -/
theorem iterSusp_cellular {P P' : PtCW.{u}} (g : P.Hom P') (hg : IsCellular g.f) :
    ∀ k, IsCellular (g.iterSusp k).f
  | 0 => hg
  | k + 1 => (g.iterSusp k).susp_cellular (iterSusp_cellular g hg k)

/-! ### Realizations -/

/-- **The realization of a pointed simplicial set** with its fixed CW structure (cells the
nondegenerate simplices) and the basepoint `0`-cell. -/
def realPtCW (K : PtSSet.{u}) : PtCW.{u} where
  X := SSet.toTop.obj (PtSSet.toSSet.obj K)
  x₀ := PtSSet.realBase K
  c₀ := DegreewiseHammockComparison.basepointCell K
  hc₀ := DegreewiseHammockComparison.closedCell_basepointCell K

/-- The realization of a pointed simplicial map, as a based map. -/
def realHom {K L : PtSSet.{u}} (f : K ⟶ L) : (realPtCW K).Hom (realPtCW L) :=
  ⟨(SSet.toTop.map (PtSSet.toSSet.map f)).hom, Spectrum.realBase_naturality f⟩

/-- Realized simplicial maps are cellular. -/
theorem realHom_cellular {K L : PtSSet.{u}} (f : K ⟶ L) : IsCellular (realHom f).f :=
  TwoSidedNerveBarComparison.Cellular.toTop_map_skeletonLT (PtSSet.toSSet.map f)

/-- **Every iterated reduced suspension `Σᵏ |f|` of a realized simplicial map is cellular** for
the product-and-quotient CW structures. -/
theorem iterSusp_realMap_cellular {K L : PtSSet.{u}} (f : K ⟶ L) (k : ℕ) :
    IsCellular ((realHom f).iterSusp k).f :=
  iterSusp_cellular (realHom f) (realHom_cellular f) k

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp
