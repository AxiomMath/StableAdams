module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.QuotientMap
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Cube skeleta of the suspension smash

For a locally compact Hausdorff group `G` and `n`, the `d`-skeleton `skel G n d` of
`S_G^{∧ n} = Smash (Susp G) v₋ n` consists of the basepoint and the images of the characteristic
maps `charMap G n J` with `|J| ≤ d`.

* `preimage_skel`: its preimage under `q_n = smashQ G n` is
  `P_d = B ∪ ⋃_{|J| ≤ d} F_J`, `B = {some tᵢ = 0}`, `F_J = {tᵢ = 1 for i ∉ J}`;
* `isClosed_skel`: the skeleton is closed;
* `isQuotientMap_skelQ`: `q_n` restricted to `P_d → skel d` is a quotient map;
* `skel_final`: the subspace topology of the skeleton is final for the corestricted
  characteristic maps with `|J| ≤ d` and the basepoint (finite closed pasting on `P_d`);
* `skelAttachHomeo`: the `(d + 1)`-skeleton is homeomorphic to the topological pushout
  (`StableAdams.ArithmeticFractureSquare.NDR.Pushout`, the quotient of the disjoint sum) of the `d`-skeleton and
  `∐_{|J| = d + 1} G^J × I^J` along the boundary `G^J × ∂I^J`, attached by `skelAttach`, which
  sends zero faces to the basepoint (`charMap_of_zero`) and one faces to the lower
  characteristic maps (`charMap_of_one`).

No discreteness or compactness of `G` is used. The attachment holds for every `d` (for `d ≥ n`
there are no `(d + 1)`-cells and both sides are the whole smash); the range `d < n` is a
special case. For `n > 0`, `X G n = Smash (Susp G) v₋ n` definitionally (`X_succ`).
-/

open Topology Set unitInterval StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

universe u v

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

variable (G : Type u) [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-! ### Faces of the cube and the skeleton -/

/-- The pieces of `P_d`: zero faces `{tᵢ = 0}` and the faces `F_J = {tᵢ = 1, i ∉ J}`, `|J| ≤ d`. -/
def skelPiece (d : ℕ) :
    Fin n ⊕ {J : Finset (Fin n) // J.card ≤ d} → Set ((Fin n → G) × (Fin n → I))
  | .inl i => {p | p.2 i = 0}
  | .inr J => {p | ∀ i ∉ J.1, p.2 i = 1}

/-- `P_d = B ∪ ⋃_{|J| ≤ d} F_J ⊆ G^n × I^n`. -/
def skelPre (d : ℕ) : Set ((Fin n → G) × (Fin n → I)) := ⋃ k, skelPiece G n d k

lemma mem_skelPre {d : ℕ} {p : (Fin n → G) × (Fin n → I)} :
    p ∈ skelPre G n d ↔
      (∃ i, p.2 i = 0) ∨ ∃ J : Finset (Fin n), J.card ≤ d ∧ ∀ i ∉ J, p.2 i = 1 := by
  simp only [skelPre, mem_iUnion]
  constructor
  · rintro ⟨i | J, h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨J.1, J.2, h⟩
  · rintro (⟨i, h⟩ | ⟨J, hJ, h⟩)
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr ⟨J, hJ⟩, h⟩

lemma isClosed_skelPiece (d : ℕ) (k) : IsClosed (skelPiece G n d k) := by
  rcases k with i | J
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp only [skelPiece, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const

lemma isClosed_skelPre (d : ℕ) : IsClosed (skelPre G n d) :=
  isClosed_iUnion_of_finite (isClosed_skelPiece G n d)

/-- **The `d`-skeleton** `X_n^{(d)}`: the basepoint and the images of the characteristic maps
with at most `d` active coordinates. -/
def skel (d : ℕ) : Set (Smash (Susp G) (vMinus G) n) :=
  {x | x = Smash.base _ _ n ∨ ∃ J : Finset (Fin n), J.card ≤ d ∧ ∃ y, charMap G n J y = x}

variable {G n}

/-- On `F_J`, `q_n` factors through the characteristic map of `J`. -/
lemma smashQ_eq_charMap_of_one {J : Finset (Fin n)} {p : (Fin n → G) × (Fin n → I)}
    (hp : ∀ i ∉ J, p.2 i = 1) :
    smashQ G n p = charMap G n J (fun j => p.1 j, fun j => p.2 j) := by
  rw [charMap_apply, smashQ_apply, smashQ_apply]
  congr 1
  funext i
  change Susp.mk G (p.1 i, p.2 i) = Susp.mk G (extendFin 1 J (fun j => p.1 j) i,
    extendFin 1 J (fun j => p.2 j) i)
  by_cases h : i ∈ J
  · rw [extendFin_of_mem _ _ h, extendFin_of_mem _ _ h]
  · rw [extendFin_of_notMem _ _ h, extendFin_of_notMem _ _ h, hp i h, Susp.mk_one, Susp.mk_one]

/-- The base point is `q_n` of any point with a zero time. -/
lemma smashQ_mem_skel_of_zero (d : ℕ) {p : (Fin n → G) × (Fin n → I)} {i : Fin n}
    (hi : p.2 i = 0) : smashQ G n p ∈ skel G n d :=
  Or.inl (smashQ_eq_base_of_zero (g := p.1) hi)

variable (G n) in
/-- **The preimage of the skeleton under `q_n` is `P_d`.** -/
theorem preimage_skel (d : ℕ) : smashQ G n ⁻¹' skel G n d = skelPre G n d := by
  ext ⟨g, t⟩
  simp only [mem_preimage, mem_skelPre]
  constructor
  · rintro (h | ⟨J, hJ, ⟨h', s⟩, h⟩)
    · by_cases hz : ∃ i, t i = 0
      · exact Or.inl hz
      rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
      · exact Or.inr ⟨∅, by simp, fun i => he.elim i⟩
      · have hb : smashQ G n (fun _ => 1, fun _ => 0) = Smash.base _ _ n :=
          smashQ_eq_base_of_zero (i := i₀) rfl
        rw [← hb, smashQ_eq_iff] at h
        rcases h with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · exact absurd h1 hz
        · exact absurd rfl (h2 i₀)
    · rw [charMap_apply, smashQ_eq_iff] at h
      rcases h with ⟨-, h2⟩ | ⟨-, -, hs, -⟩
      · exact Or.inl h2
      · refine Or.inr ⟨J, hJ, fun i hi => ?_⟩
        by_contra hne
        have hlt : i ∈ {i | t i < 1} := lt_of_le_of_ne le_one' hne
        rw [← hs] at hlt
        have : extendFin 1 J s i < 1 := hlt
        rw [extendFin_of_notMem _ _ hi] at this
        exact lt_irrefl _ this
  · rintro (⟨i, hi⟩ | ⟨J, hJ, h⟩)
    · exact smashQ_mem_skel_of_zero d (p := (g, t)) hi
    · exact Or.inr ⟨J, hJ, _, (smashQ_eq_charMap_of_one (p := (g, t)) h).symm⟩

variable (G n)

/-- **The skeleton is closed.** -/
theorem isClosed_skel (d : ℕ) : IsClosed (skel G n d) := by
  rw [← (isQuotientMap_smashQ G n).isClosed_preimage, preimage_skel]
  exact isClosed_skelPre G n d

lemma base_mem_skel (d : ℕ) : Smash.base _ _ n ∈ skel G n d := Or.inl rfl

lemma charMap_mem_skel {d : ℕ} {J : Finset (Fin n)} (hJ : J.card ≤ d) (y) :
    charMap G n J y ∈ skel G n d := Or.inr ⟨J, hJ, y, rfl⟩

lemma skel_mono {d e : ℕ} (h : d ≤ e) : skel G n d ⊆ skel G n e := by
  rintro x (hx | ⟨J, hJ, y, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨J, hJ.trans h, y, rfl⟩

/-- The `n`-skeleton is everything. -/
theorem skel_eq_univ {d : ℕ} (h : n ≤ d) : skel G n d = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨g, t⟩, rfl⟩ := (isQuotientMap_smashQ G n).surjective x
  rw [smashQ_eq_charMap]
  refine charMap_mem_skel G n ((Finset.card_filter_le _ _).trans ?_) _
  rw [Finset.card_univ, Fintype.card_fin]
  exact h

/-- `q_n` restricted to `P_d`, onto the skeleton. -/
def skelQ (d : ℕ) : C(skelPre G n d, skel G n d) where
  toFun p := ⟨smashQ G n p.1, (Set.ext_iff.1 (preimage_skel G n d) p.1).2 p.2⟩
  continuous_toFun := ((smashQ G n).continuous.comp continuous_subtype_val).subtype_mk _

/-- **`q_n|_{P_d}` is a quotient map onto the skeleton.** -/
theorem isQuotientMap_skelQ (d : ℕ) : IsQuotientMap (skelQ G n d) := by
  have h := (isQuotientMap_restrictPreimage_isClosed (isQuotientMap_smashQ G n)
    (isClosed_skel G n d)).comp (Homeomorph.setCongr (preimage_skel G n d).symm).isQuotientMap
  exact h

/-- The characteristic map of `J`, `|J| ≤ d`, corestricted to the skeleton. -/
def charMapSkel (d : ℕ) (J : Finset (Fin n)) (hJ : J.card ≤ d) :
    C((J → G) × (J → I), skel G n d) where
  toFun y := ⟨charMap G n J y, charMap_mem_skel G n hJ y⟩
  continuous_toFun := (charMap G n J).continuous.subtype_mk _

/-- The basepoint of the skeleton. -/
def baseSkel (d : ℕ) : skel G n d := ⟨Smash.base _ _ n, base_mem_skel G n d⟩

/-- **Finality of the subspace topology of the skeleton.** A map out of `X_n^{(d)}` is
continuous iff its composites with the corestricted characteristic maps with `|J| ≤ d` and with
the basepoint are continuous. -/
theorem skel_final (d : ℕ) {Z : Type v} [TopologicalSpace Z] (f : skel G n d → Z) :
    Continuous f ↔ (∀ (J : Finset (Fin n)) (hJ : J.card ≤ d),
      Continuous (f ∘ charMapSkel G n d J hJ)) ∧
        Continuous (f ∘ fun _ : PUnit.{1} => baseSkel G n d) := by
  refine ⟨fun hf => ⟨fun J hJ => hf.comp (charMapSkel G n d J hJ).continuous,
    continuous_of_discreteTopology⟩, fun hh => ?_⟩
  have h := hh.1
  rw [(isQuotientMap_skelQ G n d).continuous_iff]
  let P : Fin n ⊕ {J : Finset (Fin n) // J.card ≤ d} → Set (skelPre G n d) :=
    fun k => Subtype.val ⁻¹' skelPiece G n d k
  refine (locallyFinite_of_finite P).continuous ?_ (fun k =>
    (isClosed_skelPiece G n d k).preimage continuous_subtype_val) fun k => ?_
  · refine eq_univ_of_forall fun p => ?_
    have := p.2
    simp only [skelPre, mem_iUnion] at this
    obtain ⟨k, hk⟩ := this
    exact mem_iUnion.2 ⟨k, hk⟩
  · rcases k with i | ⟨J, hJ⟩
    · refine continuousOn_const (c := f (baseSkel G n d)).congr fun p hp => ?_
      change f (skelQ G n d p) = f (baseSkel G n d)
      congr 1
      exact Subtype.ext (smashQ_eq_base_of_zero (g := p.1.1) (t := p.1.2) hp)
    · refine ((h J hJ).comp (by fun_prop :
        Continuous fun p : skelPre G n d => ((fun j : J => p.1.1 j, fun j : J => p.1.2 j) :
          (J → G) × (J → I)))).continuousOn.congr fun p hp => ?_
      change f (skelQ G n d p) = f (charMapSkel G n d J hJ _)
      congr 1
      exact Subtype.ext (smashQ_eq_charMap_of_one hp)

/-! ### Boundary faces of the characteristic maps -/

variable {G n}

/-- A zero face of a characteristic map goes to the basepoint. -/
theorem charMap_of_zero {J : Finset (Fin n)} {y : (J → G) × (J → I)} {j : J} (hj : y.2 j = 0) :
    charMap G n J y = Smash.base _ _ n := by
  rw [charMap_apply]
  exact smashQ_eq_base_of_zero (i := j.1) (by rw [extendFin_of_mem _ _ j.2]; exact hj)

/-- A one face of a characteristic map is the lower characteristic map of `J \ {j}`. -/
theorem charMap_of_one {J : Finset (Fin n)} {y : (J → G) × (J → I)} {j : J} (hj : y.2 j = 1) :
    charMap G n J y = charMap G n (J.erase j)
      (fun i => y.1 ⟨i.1, Finset.mem_of_mem_erase i.2⟩,
        fun i => y.2 ⟨i.1, Finset.mem_of_mem_erase i.2⟩) := by
  rw [charMap_apply, charMap_apply, smashQ_apply, smashQ_apply]
  congr 1
  funext i
  change Susp.mk G (extendFin 1 J y.1 i, extendFin 1 J y.2 i) =
    Susp.mk G (extendFin 1 (J.erase j) _ i, extendFin 1 (J.erase j) _ i)
  by_cases hi : i ∈ J.erase j
  · rw [extendFin_of_mem _ _ hi, extendFin_of_mem _ _ hi, extendFin_of_mem _ _
      (Finset.mem_of_mem_erase hi), extendFin_of_mem _ _ (Finset.mem_of_mem_erase hi)]
  · rw [extendFin_of_notMem _ _ hi, extendFin_of_notMem _ _ hi, Susp.mk_one]
    by_cases hJ : i ∈ J
    · have hij : i = j.1 := by
        by_contra hne
        exact hi (Finset.mem_erase.2 ⟨hne, hJ⟩)
      subst hij
      rw [extendFin_of_mem _ _ hJ, extendFin_of_mem _ _ hJ]
      change Susp.mk G (_, y.2 j) = _
      rw [hj, Susp.mk_one]
    · rw [extendFin_of_notMem _ _ hJ, extendFin_of_notMem _ _ hJ, Susp.mk_one]

/-! ### The cells of dimension `k` and the attaching maps -/

variable (G n)

/-- `∐_{|J| = k} G^J × I^J`. -/
abbrev SkelCells (k : ℕ) : Type u :=
  Σ J : {J : Finset (Fin n) // J.card = k}, (J.1 → G) × (J.1 → I)

/-- The boundary `∐_{|J| = k} G^J × ∂I^J`. -/
def skelCellBoundary (k : ℕ) : Set (SkelCells G n k) :=
  {x | ∃ j, x.2.2 j = 0 ∨ x.2.2 j = 1}

/-- The characteristic maps of all `k`-cells. -/
def skelCellMap (k : ℕ) : C(SkelCells G n k, Smash (Susp G) (vMinus G) n) where
  toFun x := charMap G n x.1.1 x.2
  continuous_toFun := continuous_sigma fun J => (charMap G n J.1).continuous

variable {G n}

lemma skelCellMap_mem_skel {k : ℕ} (x : SkelCells G n k) : skelCellMap G n k x ∈ skel G n k :=
  charMap_mem_skel G n x.1.2.le x.2

/-- Boundary points of `(d + 1)`-cells land in the `d`-skeleton. -/
lemma skelCellMap_mem_skel_of_boundary {d : ℕ} {x : SkelCells G n (d + 1)}
    (hx : x ∈ skelCellBoundary G n (d + 1)) : skelCellMap G n (d + 1) x ∈ skel G n d := by
  obtain ⟨⟨J, hJ⟩, g, s⟩ := x
  obtain ⟨j, hj | hj⟩ := hx
  · exact Or.inl (charMap_of_zero hj)
  · change charMap G n J (g, s) ∈ skel G n d
    rw [charMap_of_one hj]
    refine charMap_mem_skel G n ?_ _
    rw [Finset.card_erase_of_mem j.2, hJ]
    exact le_rfl

/-- Interior points of `(d + 1)`-cells are not in the `d`-skeleton. -/
lemma skelCellMap_notMem_skel {d : ℕ} {x : SkelCells G n (d + 1)}
    (hx : x ∉ skelCellBoundary G n (d + 1)) : skelCellMap G n (d + 1) x ∉ skel G n d := by
  obtain ⟨⟨J, hJ⟩, g, s⟩ := x
  simp only [skelCellBoundary, mem_ofPred_eq, not_exists, not_or] at hx
  intro hmem
  change smashQ G n (extendFin 1 J g, extendFin 1 J s) ∈ skel G n d at hmem
  rw [← mem_preimage, preimage_skel, mem_skelPre] at hmem
  rcases hmem with ⟨i, hi⟩ | ⟨K, hK, hi⟩
  · dsimp only at hi
    by_cases h : i ∈ J
    · rw [extendFin_of_mem _ _ h] at hi; exact (hx _).1 hi
    · rw [extendFin_of_notMem _ _ h] at hi; exact unitInterval_zero_ne_one hi.symm
  · have hsub : J ⊆ K := fun j hj => by
      by_contra hjK
      have := hi j hjK
      dsimp only at this
      rw [extendFin_of_mem _ _ hj] at this
      exact (hx _).2 this
    have := (Finset.card_le_card hsub).trans hK
    omega

/-- Interior points of the cells: distinct points have distinct images. -/
lemma skelCellMap_injOn {k : ℕ} {x x' : SkelCells G n k} (hx : x ∉ skelCellBoundary G n k)
    (hx' : x' ∉ skelCellBoundary G n k) (h : skelCellMap G n k x = skelCellMap G n k x') :
    x = x' := by
  obtain ⟨⟨J, hJ⟩, g, s⟩ := x
  obtain ⟨⟨J', hJ'⟩, g', s'⟩ := x'
  simp only [skelCellBoundary, mem_ofPred_eq, not_exists, not_or] at hx hx'
  change smashQ G n (extendFin 1 J g, extendFin 1 J s) =
    smashQ G n (extendFin 1 J' g', extendFin 1 J' s') at h
  rw [smashQ_eq_iff] at h
  have hlt : ∀ (K : Finset (Fin n)) (r : K → I), (∀ j, r j ≠ 0 ∧ r j ≠ 1) →
      {i | extendFin 1 K r i < 1} = (K : Set (Fin n)) := fun K r hr => by
    ext i
    simp only [mem_ofPred_eq, Finset.mem_coe]
    by_cases hi : i ∈ K
    · rw [extendFin_of_mem _ _ hi]
      exact ⟨fun _ => hi, fun _ => lt_of_le_of_ne le_one' (hr _).2⟩
    · rw [extendFin_of_notMem _ _ hi]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hi⟩
  have hnz : ∀ (K : Finset (Fin n)) (r : K → I), (∀ j, r j ≠ 0 ∧ r j ≠ 1) →
      ∀ i, extendFin 1 K r i ≠ 0 := fun K r hr i => by
    by_cases hi : i ∈ K
    · rw [extendFin_of_mem _ _ hi]; exact (hr _).1
    · rw [extendFin_of_notMem _ _ hi]; exact unitInterval_zero_ne_one.symm
  rcases h with ⟨⟨i, hi⟩, -⟩ | ⟨-, -, hs, he⟩
  · exact absurd hi (hnz J s hx i)
  rw [hlt J s hx, hlt J' s' hx', Finset.coe_inj] at hs
  subst hs
  have key : ∀ j : J, s j = s' j ∧ g j = g' j := fun j => by
    have := he j.1 (by rw [extendFin_of_mem _ _ j.2]; exact lt_of_le_of_ne le_one' (hx _).2)
    rwa [extendFin_of_mem _ _ j.2, extendFin_of_mem _ _ j.2, extendFin_of_mem _ _ j.2,
      extendFin_of_mem _ _ j.2] at this
  have hg : g = g' := funext fun j => (key j).2
  have hs' : s = s' := funext fun j => (key j).1
  subst hg hs'
  rfl

variable (G n)

/-- **The attaching map** `∐_{|J| = d + 1} G^J × ∂I^J → X_n^{(d)}`. -/
def skelAttach (d : ℕ) : C(skelCellBoundary G n (d + 1), skel G n d) where
  toFun x := ⟨skelCellMap G n (d + 1) x.1, skelCellMap_mem_skel_of_boundary x.2⟩
  continuous_toFun := ((skelCellMap G n (d + 1)).continuous.comp continuous_subtype_val).subtype_mk _

lemma coe_skelAttach (d : ℕ) (x : skelCellBoundary G n (d + 1)) :
    (skelAttach G n d x : Smash (Susp G) (vMinus G) n) = charMap G n x.1.1.1 x.1.2 := rfl

variable {G n}

/-! ### The attachment homeomorphism -/

variable (G n)

open StableAdams.ArithmeticFractureSquare.NDR in
/-- The comparison map from the pushout to the `(d + 1)`-skeleton. -/
def skelAttachMap (d : ℕ) : Pushout (skelAttach G n d) → skel G n (d + 1) :=
  Pushout.desc (fun b => ⟨skelCellMap G n (d + 1) b, skelCellMap_mem_skel b⟩)
    (fun x => ⟨x.1, skel_mono G n (Nat.le_succ d) x.2⟩) fun _ => rfl

open StableAdams.ArithmeticFractureSquare.NDR in
lemma continuous_skelAttachMap (d : ℕ) : Continuous (skelAttachMap G n d) :=
  Pushout.continuous_of (((skelCellMap G n (d + 1)).continuous).subtype_mk _)
    (continuous_subtype_val.subtype_mk _)

open StableAdams.ArithmeticFractureSquare.NDR in
lemma bijective_skelAttachMap (d : ℕ) : Function.Bijective (skelAttachMap G n d) := by
  constructor
  · intro p p' h
    have hval := congrArg Subtype.val h
    rcases Pushout.cases p with ⟨x, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      rcases Pushout.cases p' with ⟨x', rfl⟩ | ⟨b', hb', rfl⟩
    · exact congrArg _ (Subtype.ext hval)
    · refine (skelCellMap_notMem_skel hb' ?_).elim
      rw [← show (x : Smash (Susp G) (vMinus G) n) = skelCellMap G n (d + 1) b' from hval]
      exact x.2
    · refine (skelCellMap_notMem_skel hb ?_).elim
      rw [show skelCellMap G n (d + 1) b = (x' : Smash (Susp G) (vMinus G) n) from hval]
      exact x'.2
    · exact congrArg _ (skelCellMap_injOn hb hb' hval)
  · rintro ⟨x, hx | ⟨J, hJ, y, rfl⟩⟩
    · exact ⟨Pushout.inX _ ⟨x, Or.inl hx⟩, Subtype.ext rfl⟩
    · rcases Nat.lt_or_eq_of_le hJ with hlt | heq
      · exact ⟨Pushout.inX _ ⟨_, charMap_mem_skel G n (Nat.lt_succ_iff.1 hlt) y⟩, Subtype.ext rfl⟩
      · exact ⟨Pushout.inB _ ⟨⟨J, heq⟩, y⟩, Subtype.ext rfl⟩

open StableAdams.ArithmeticFractureSquare.NDR in
/-- **The attachment homeomorphism.** The `(d + 1)`-skeleton is the topological pushout of the
`d`-skeleton and `∐_{|J| = d + 1} G^J × I^J` along `∐ G^J × ∂I^J`, attached by `skelAttach`. -/
noncomputable def skelAttachHomeo (d : ℕ) : Pushout (skelAttach G n d) ≃ₜ skel G n (d + 1) where
  toEquiv := Equiv.ofBijective _ (bijective_skelAttachMap G n d)
  continuous_toFun := continuous_skelAttachMap G n d
  continuous_invFun := by
    set e := Equiv.ofBijective _ (bijective_skelAttachMap G n d)
    refine (skel_final G n (d + 1) e.symm).2 ⟨fun J hJ => ?_, continuous_of_discreteTopology⟩
    rcases Nat.lt_or_eq_of_le hJ with hlt | heq
    · have : e.symm ∘ charMapSkel G n (d + 1) J hJ =
          Pushout.inX (skelAttach G n d) ∘ charMapSkel G n d J (Nat.lt_succ_iff.1 hlt) := by
        funext y
        apply e.injective
        rw [Function.comp_apply, e.apply_symm_apply]
        exact Subtype.ext rfl
      rw [this]
      exact (Pushout.inX _).continuous.comp (charMapSkel G n d J _).continuous
    · have : e.symm ∘ charMapSkel G n (d + 1) J hJ =
          Pushout.inB (skelAttach G n d) ∘ Sigma.mk ⟨J, heq⟩ := by
        funext y
        apply e.injective
        rw [Function.comp_apply, e.apply_symm_apply]
        exact Subtype.ext rfl
      rw [this]
      exact (Pushout.inB _).continuous.comp continuous_sigmaMk

open StableAdams.ArithmeticFractureSquare.NDR in
@[simp]
lemma skelAttachHomeo_inB (d : ℕ) (b : SkelCells G n (d + 1)) :
    (skelAttachHomeo G n d (Pushout.inB _ b) : Smash (Susp G) (vMinus G) n) =
      charMap G n b.1.1 b.2 := rfl

open StableAdams.ArithmeticFractureSquare.NDR in
@[simp]
lemma skelAttachHomeo_inX (d : ℕ) (x : skel G n d) :
    (skelAttachHomeo G n d (Pushout.inX _ x) : Smash (Susp G) (vMinus G) n) = x := rfl

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
