/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.Grid.CellCoordinates
import all TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic
public import Mathlib.Tactic.TypeStar
public import TauCeti.Topology.Homotopy.Extension.Cube

@[expose] public section

/-!
# Extending homotopies over the grid one skeleton at a time, with control

Let `f : I^M → Y` and let `G` be a homotopy of `f` defined (continuously) on `I × sk_d`. For each cell
`Q` of dimension `d + 1`, a homotopy `E Q` of `f` on `I × Q` agreeing with `G` on `I × ∂Q` glues with `G` to a
homotopy on `I × sk_{d+1}` (`exists_extendStep`). Since the cells of dimension `d + 1` meet the
`d`-skeleton only along their boundaries, the glued map agrees with `E Q` on each such cell.

Two choices of `E Q` are provided.

* `retractExt`: compose with the cylinder retraction `I × Q → {0} × Q ∪ I × ∂Q` of the cell. It is
  read off the canonical retraction of `I × I^L` onto `{0} × I^L ∪ I × ∂I^L` (from the homotopy
  extension property of the cube boundary) through cell coordinates. Its values lie in `f (Q)`
  together with the values of `G` on `I × ∂Q` (`retractExt_mem`).
* The constant homotopy of `f`, when `G` is already stationary on `∂Q`.
-/

noncomputable section

open Set TauCeti
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision.Grid

variable {K : ℕ} {M : Type*} [Fintype M] [DecidableEq M] {Y : Type*} [TopologicalSpace Y]

/-! ### Gluing over a skeleton -/

open Classical in
/-- The glued homotopy on `I × sk_{d+1}`. -/
def glue (hK : 0 < K) (d : ℕ) (f : C(I^M, Y)) (G : I × (I^M) → Y) (E : Cell M K → I × (I^M) → Y) :
    I × (I^M) → Y := fun p =>
  if p.2 ∈ skeleton K d then G p
  else if offGrid K p.2 = d + 1 then E (carrier hK p.2) p else f p.2

omit [DecidableEq M] in
/-- **The skeleton extension step.** -/
theorem exists_extendStep (hK : 0 < K) (d : ℕ) (f : C(I^M, Y)) (G : I × (I^M) → Y)
    (hG : ContinuousOn G (univ ×ˢ skeleton K d)) (hG0 : ∀ x, G (0, x) = f x)
    (E : Cell M K → I × (I^M) → Y)
    (hE : ∀ Q, dim Q = d + 1 → ContinuousOn (E Q) (univ ×ˢ cellSet Q))
    (hE0 : ∀ Q, dim Q = d + 1 → ∀ x ∈ cellSet Q, E Q (0, x) = f x)
    (hEb : ∀ Q, dim Q = d + 1 → ∀ t, ∀ x ∈ bdry Q, E Q (t, x) = G (t, x)) :
    ContinuousOn (glue hK d f G E) (univ ×ˢ skeleton K (d + 1)) ∧
      (∀ x, glue hK d f G E (0, x) = f x) ∧
      (∀ t, ∀ x ∈ skeleton K d, glue hK d f G E (t, x) = G (t, x)) ∧
      ∀ Q, dim Q = d + 1 → ∀ t, ∀ x ∈ cellSet Q, glue hK d f G E (t, x) = E Q (t, x) := by
  classical
  have hcell : ∀ Q : Cell M K, dim Q = d + 1 → ∀ t, ∀ x ∈ cellSet Q,
      glue hK d f G E (t, x) = E Q (t, x) := by
    intro Q hQ t x hx
    unfold glue
    by_cases hs : x ∈ skeleton K d
    · simp only [hs, ↓reduceIte]
      have : x ∈ bdry Q := mem_bdry_of_offGrid_lt hK hx (by
        have : offGrid K x ≤ d := hs; omega)
      exact (hEb Q hQ t x this).symm
    · simp only [hs, ↓reduceIte]
      have hle := offGrid_le_dim hx
      have hgt : d < offGrid K x := not_le.1 hs
      have hoff : offGrid K x = d + 1 := by omega
      simp only [hoff, ↓reduceIte]
      rw [← eq_carrier hK hx (by omega)]
  refine ⟨?_, fun x => ?_, fun t x hx => by simp [glue, hx], hcell⟩
  · -- Paste over the finite closed cover by `I × sk_d` and the `I × Q`, `dim Q = d + 1`.
    let U : Option {Q : Cell M K // dim Q = d + 1} → Set (I × (I^M)) := fun o =>
      o.elim (univ ×ˢ skeleton K d) fun Q => univ ×ˢ cellSet Q.1
    have hcov : univ ×ˢ skeleton K (d + 1) = ⋃ o, U o := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_univ, true_and, mem_iUnion]
      constructor
      · intro hx
        by_cases hs : x ∈ skeleton K d
        · exact ⟨none, mem_prod.2 ⟨mem_univ _, hs⟩⟩
        · have hle : offGrid K x ≤ d + 1 := hx
          have hs' : ¬ offGrid K x ≤ d := hs
          have hoff : offGrid K x = d + 1 := by omega
          exact ⟨some ⟨carrier hK x, (dim_carrier hK x).trans hoff⟩,
            mem_prod.2 ⟨mem_univ _, mem_carrier hK x⟩⟩
      · rintro ⟨o, ho⟩
        cases o with
        | none => exact (show offGrid K x ≤ d from (mem_prod.1 ho).2).trans (Nat.le_succ d)
        | some Q => exact (offGrid_le_dim (mem_prod.1 ho).2).trans Q.2.le
    rw [hcov]
    refine (locallyFinite_of_finite U).continuousOn_iUnion (fun o => ?_) (fun o => ?_)
    · cases o with
      | none => exact isClosed_univ.prod (isClosed_skeleton hK d)
      | some Q => exact isClosed_univ.prod (isClosed_cellSet Q.1)
    · cases o with
      | none => exact hG.congr fun p hp => by simp [glue, (mem_prod.1 hp).2]
      | some Q =>
        exact (hE Q.1 Q.2).congr fun p hp => hcell Q.1 Q.2 p.1 p.2 (mem_prod.1 hp).2
  · unfold glue
    split_ifs with h1 h2
    · exact hG0 x
    · rw [hE0 _ ((dim_carrier hK x).trans h2) x (mem_carrier hK x)]
    · rfl

/-! ### The cylinder retraction of a cell -/

/-- The canonical cylinder retraction of `I × I^L` onto `{0} × I^L ∪ I × ∂I^L`. -/
def cubeRet (L : Type*) [Finite L] : C(I × (I^L), I × (I^L)) :=
  (HasHomotopyExtensionProperty.exists_retraction (hasHomotopyExtensionProperty_cubeBoundary (N := L))).choose

theorem cubeRet_mem (L : Type*) [Finite L] (p : I × (I^L)) :
    (cubeRet L p).1 = 0 ∨ (cubeRet L p).2 ∈ Cube.boundary L :=
  (HasHomotopyExtensionProperty.exists_retraction (hasHomotopyExtensionProperty_cubeBoundary (N := L))).choose_spec.1 p

theorem cubeRet_eq (L : Type*) [Finite L] {p : I × (I^L)} (hp : p.1 = 0 ∨ p.2 ∈ Cube.boundary L) :
    cubeRet L p = p :=
  (HasHomotopyExtensionProperty.exists_retraction (hasHomotopyExtensionProperty_cubeBoundary (N := L))).choose_spec.2 p hp

/-- The cylinder retraction of the cell `Q`, read through cell coordinates. -/
def cellRet (hK : 0 < K) (Q : Cell M K) (p : I × (I^M)) : I × (I^M) :=
  ((cubeRet (FreeIdx Q) (p.1, cellCoord Q p.2)).1, cellEmb hK Q (cubeRet (FreeIdx Q) (p.1, cellCoord Q p.2)).2)

theorem continuous_cellRet (hK : 0 < K) (Q : Cell M K) : Continuous (cellRet hK Q) := by
  unfold cellRet
  have h : Continuous fun p : I × (I^M) => cubeRet (FreeIdx Q) (p.1, cellCoord Q p.2) :=
    (cubeRet (FreeIdx Q)).continuous.comp (continuous_fst.prodMk ((continuous_cellCoord Q).comp continuous_snd))
  exact (continuous_fst.comp h).prodMk ((continuous_cellEmb hK Q).comp (continuous_snd.comp h))

theorem cellRet_mem (hK : 0 < K) (Q : Cell M K) (p : I × (I^M)) :
    (cellRet hK Q p).1 = 0 ∧ (cellRet hK Q p).2 ∈ cellSet Q ∨ (cellRet hK Q p).2 ∈ bdry Q := by
  rcases cubeRet_mem (FreeIdx Q) (p.1, cellCoord Q p.2) with h | h
  · exact .inl ⟨h, cellEmb_mem hK Q _⟩
  · exact .inr ((cellEmb_mem_bdry_iff hK Q _).2 h)

theorem cellRet_zero (hK : 0 < K) (Q : Cell M K) {x : I^M} (hx : x ∈ cellSet Q) :
    cellRet hK Q (0, x) = (0, x) := by
  have := cubeRet_eq (FreeIdx Q) (p := ((0 : I), cellCoord Q x)) (.inl rfl)
  simp only [cellRet, this, cellEmb_cellCoord hK Q hx]

theorem cellRet_bdry (hK : 0 < K) (Q : Cell M K) (t : I) {x : I^M} (hx : x ∈ bdry Q) :
    cellRet hK Q (t, x) = (t, x) := by
  have hb : cellCoord Q x ∈ Cube.boundary (FreeIdx Q) := by
    rw [← cellEmb_mem_bdry_iff hK Q, cellEmb_cellCoord hK Q hx.1]; exact hx
  have := cubeRet_eq (FreeIdx Q) (p := (t, cellCoord Q x)) (.inr hb)
  simp only [cellRet, this, cellEmb_cellCoord hK Q hx.1]

/-- The homotopy `G` on `I × ∂Q`, completed by `f` on `{0} × Q`. -/
def baseOrG (f : C(I^M, Y)) (G : I × (I^M) → Y) (p : I × (I^M)) : Y :=
  if p.1 = 0 then f p.2 else G p

/-- **The retraction extension** over a cell. -/
def retractExt (hK : 0 < K) (f : C(I^M, Y)) (G : I × (I^M) → Y) (Q : Cell M K) :
    I × (I^M) → Y := fun p => baseOrG f G (cellRet hK Q p)

theorem continuousOn_retractExt (hK : 0 < K) (d : ℕ) (f : C(I^M, Y)) (G : I × (I^M) → Y)
    (hG : ContinuousOn G (univ ×ˢ skeleton K d)) (hG0 : ∀ x, G (0, x) = f x) {Q : Cell M K}
    (hQ : dim Q = d + 1) : ContinuousOn (retractExt hK f G Q) (univ ×ˢ cellSet Q) := by
  classical
  -- `baseOrG` is continuous on the closed set `{0} × Q ∪ I × ∂Q`.
  let T : Set (I × (I^M)) := ({0} ×ˢ cellSet Q) ∪ (univ ×ˢ bdry Q)
  have hbdry_closed : IsClosed (bdry Q) := by
    have : bdry Q = cellSet Q ∩ ⋃ i ∈ free Q, ({x : I^M | (x i : ℝ) = (Q i).lo} ∪
        {x | (x i : ℝ) = (Q i).hi}) := by
      ext x; simp [bdry]
    rw [this]
    exact (isClosed_cellSet Q).inter (isClosed_biUnion_finset fun i _ =>
      (isClosed_eq (continuous_apply i).subtype_val continuous_const).union
        (isClosed_eq (continuous_apply i).subtype_val continuous_const))
  have hT : ContinuousOn (baseOrG f G) T := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod (isClosed_cellSet Q))
      (isClosed_univ.prod hbdry_closed)
    · exact (f.continuous.comp continuous_snd).continuousOn.congr fun p hp => by
        have h1 : p.1 = 0 := (mem_prod.1 hp).1
        simp [baseOrG, h1]
    · refine (hG.mono fun p (hp : p ∈ univ ×ˢ bdry Q) => ⟨mem_univ _, bdry_subset_skeleton hQ hp.2⟩).congr fun p hp => ?_
      simp only [baseOrG]
      split_ifs with h
      · obtain ⟨t, x⟩ := p
        change t = 0 at h
        subst h
        exact (hG0 x).symm
      · rfl
  refine hT.comp (continuous_cellRet hK Q).continuousOn fun p _ => ?_
  rcases cellRet_mem hK Q p with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨mem_univ _, h⟩

theorem retractExt_zero (hK : 0 < K) (f : C(I^M, Y)) (G : I × (I^M) → Y) (Q : Cell M K)
    {x : I^M} (hx : x ∈ cellSet Q) : retractExt hK f G Q (0, x) = f x := by
  simp [retractExt, cellRet_zero hK Q hx, baseOrG]

theorem retractExt_bdry (hK : 0 < K) (f : C(I^M, Y)) (G : I × (I^M) → Y) (hG0 : ∀ x, G (0, x) = f x)
    (Q : Cell M K) (t : I) {x : I^M} (hx : x ∈ bdry Q) : retractExt hK f G Q (t, x) = G (t, x) := by
  simp only [retractExt, cellRet_bdry hK Q t hx, baseOrG]
  split_ifs with h
  · change t = 0 at h; subst h; exact (hG0 x).symm
  · rfl

/-- The values of the retraction extension lie in `f (Q)` or among the values of `G` on `I × ∂Q`. -/
theorem retractExt_mem (hK : 0 < K) (f : C(I^M, Y)) (G : I × (I^M) → Y) (Q : Cell M K)
    (p : I × (I^M)) : (∃ x ∈ cellSet Q, retractExt hK f G Q p = f x) ∨
      ∃ t, ∃ x ∈ bdry Q, retractExt hK f G Q p = G (t, x) := by
  unfold retractExt baseOrG
  rcases cellRet_mem hK Q p with ⟨h1, h2⟩ | h
  · left; exact ⟨_, h2, by simp only [h1, ↓reduceIte]⟩
  · by_cases h1 : (cellRet hK Q p).1 = 0
    · left; exact ⟨_, bdry_subset Q h, by simp only [h1, ↓reduceIte]⟩
    · right; exact ⟨(cellRet hK Q p).1, _, h, by simp only [h1, ↓reduceIte]⟩

end StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
