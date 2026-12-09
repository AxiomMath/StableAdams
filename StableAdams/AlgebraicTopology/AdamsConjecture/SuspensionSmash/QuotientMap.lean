module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# The suspension–smash quotient and its characteristic maps

For a locally compact Hausdorff group `G` and `n`, the map
`smashQ G n : (Fin n → G) × (Fin n → I) → S_G^{∧ n}`, the suspension quotient on each coordinate
followed by the identity into the CGWH product `KPi (Susp G) n` and the fat-wedge collapse, is a
quotient map (`isQuotientMap_smashQ`): `G × I` is locally compact Hausdorff, so the ordinary
product `(G × I)^n` is its own `k`-ification, and finite `k`-products of quotient maps of
`k`-spaces are quotient maps (`StableAdams.ArithmeticFractureSquare.CompactTest.isQuotientMap_kifyMap_piMap`).

For Hausdorff `G` (no local compactness needed) the smash `S_G^{∧ n}` is Hausdorff
(`t2Space_smash_susp`): the CGWH product refines the Hausdorff product topology, and the product
of the heights `h : S_G → I` has zero set exactly the fat wedge.

The exact quotient relation (`smashQ_eq_iff`): two points are identified iff both have a zero
time, or neither has a zero time, their sets of times `< 1` agree, and on that set both times and
group labels agree.

The characteristic maps `charMap G n J : (J → G) × (J → I) → S_G^{∧ n}` (`J : Finset (Fin n)`)
insert time `1` and label `1` in the omitted coordinates; `smashQ G n` factors through the
characteristic map of `J = {i | tᵢ < 1}` (`smashQ_eq_charMap`).
-/

open Topology Set unitInterval StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

universe u v

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

/-! ### Heights -/

section Height

variable {G : Type u} [TopologicalSpace G]

/-- The height `h : S_G → I`, `h [g, t] = t`. -/
def suspHeight : Susp G → I :=
  Quotient.lift (s := suspSetoid G) (fun x : G × I => x.2) (fun _ _ h => suspRel.snd_eq h)

@[simp]
lemma suspHeight_mk (x : G × I) : suspHeight (Susp.mk G x) = x.2 := rfl

lemma continuous_suspHeight : Continuous (suspHeight (G := G)) :=
  (Susp.isQuotientMap_mk G).continuous_iff.2 continuous_snd

lemma Susp.mk_eq_vMinus_iff [One G] {x : G × I} : Susp.mk G x = vMinus G ↔ x.2 = 0 := by
  constructor
  · intro h
    exact congrArg suspHeight h
  · intro h
    obtain ⟨g, t⟩ := x
    simp only at h
    subst h
    exact Susp.mk_zero g

lemma suspHeight_eq_zero_iff [One G] {y : Susp G} : suspHeight y = 0 ↔ y = vMinus G := by
  obtain ⟨x, rfl⟩ := Susp.mk_surjective G y
  rw [Susp.mk_eq_vMinus_iff, suspHeight_mk]

lemma coe_unitInterval_eq_zero_iff {t : I} : (t : ℝ) = 0 ↔ t = 0 :=
  ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable (n : ℕ)

/-- The smash height `H(x) = ∏ᵢ h(xᵢ)` on the CGWH product. -/
def smashHeight (x : KPi (Susp G) n) : ℝ := ∏ i, (suspHeight (KPi.toPi _ n x i) : ℝ)

lemma continuous_smashHeight : Continuous (smashHeight (G := G) n) :=
  continuous_finsetProd _ fun i _ => continuous_subtype_val.comp
    (continuous_suspHeight.comp ((continuous_apply i).comp (KPi.continuous_toPi _ n)))

lemma smashHeight_nonneg (x : KPi (Susp G) n) : 0 ≤ smashHeight n x :=
  Finset.prod_nonneg fun i _ => (suspHeight (KPi.toPi _ n x i)).2.1

lemma smashHeight_eq_zero_iff [One G] (x : KPi (Susp G) n) :
    smashHeight n x = 0 ↔ x ∈ fatWedge (Susp G) (vMinus G) n := by
  simp only [smashHeight, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    coe_unitInterval_eq_zero_iff, suspHeight_eq_zero_iff]
  rfl

end Height

/-! ### Hausdorffness of the smash -/

section Hausdorff

/-- The CGWH product of a Hausdorff space is Hausdorff (its topology refines the product). -/
theorem t2Space_kPi {Y : Type u} [TopologicalSpace Y] [T2Space Y] (n : ℕ) : T2Space (KPi Y n) :=
  T2Space.of_injective_continuous (f := KPi.toPi Y n) (fun _ _ h => h) (KPi.continuous_toPi Y n)

variable {G : Type u} [TopologicalSpace G] [One G] {n : ℕ}

/-- A point off the fat wedge and the fat wedge have disjoint open neighbourhoods. -/
lemma exists_open_sep_fatWedge {z : KPi (Susp G) n} (hz : z ∉ fatWedge (Susp G) (vMinus G) n) :
    ∃ U V : Set (KPi (Susp G) n), IsOpen U ∧ IsOpen V ∧ fatWedge (Susp G) (vMinus G) n ⊆ U ∧
      z ∈ V ∧ Disjoint U V := by
  set H := smashHeight (G := G) n
  have hH := continuous_smashHeight (G := G) n
  have hc : 0 < H z := lt_of_le_of_ne (smashHeight_nonneg n z)
    (Ne.symm ((smashHeight_eq_zero_iff n z).not.2 hz))
  refine ⟨H ⁻¹' Iio (H z / 2), H ⁻¹' Ioi (H z / 2), isOpen_Iio.preimage hH,
    isOpen_Ioi.preimage hH, fun w hw => ?_, ?_, Set.disjoint_left.2
      fun w (h1 : H w < H z / 2) (h2 : H z / 2 < H w) => lt_asymm h1 h2⟩
  · change H w < H z / 2
    have hw0 : H w = 0 := (smashHeight_eq_zero_iff n w).2 hw
    rw [hw0]
    linarith
  · change H z / 2 < H z
    linarith

/-- **For Hausdorff `G`, the smash `S_G^{∧ n}` is Hausdorff.** -/
instance t2Space_smash_susp [T2Space G] : T2Space (Smash (Susp G) (vMinus G) n) := by
  have := t2Space_kPi (Y := Susp G) n
  refine t2Space_quotient_of_saturated (smashSetoid (Susp G) (vMinus G) n) fun x z hxz => ?_
  have satIn : ∀ U : Set (KPi (Susp G) n), fatWedge (Susp G) (vMinus G) n ⊆ U →
      Saturated (smashSetoid (Susp G) (vMinus G) n) U := by
    rintro U hU a b (rfl | ⟨-, hb⟩) _
    · assumption
    · exact hU hb
  have satOut : ∀ U : Set (KPi (Susp G) n), Disjoint U (fatWedge (Susp G) (vMinus G) n) →
      Saturated (smashSetoid (Susp G) (vMinus G) n) U := by
    rintro U hU a b (rfl | ⟨ha, -⟩) haU
    · exact haU
    · exact absurd ha (Set.disjoint_left.1 hU haU)
  by_cases hx : x ∈ fatWedge (Susp G) (vMinus G) n
  · have hz : z ∉ fatWedge (Susp G) (vMinus G) n := fun hz => hxz (Or.inr ⟨hx, hz⟩)
    obtain ⟨U, V, hU, hV, hAU, hzV, hUV⟩ := exists_open_sep_fatWedge hz
    exact ⟨U, V, hU, hV, satIn U hAU, satOut V (Set.disjoint_of_subset_right hAU hUV.symm),
      hAU hx, hzV, hUV⟩
  by_cases hz : z ∈ fatWedge (Susp G) (vMinus G) n
  · obtain ⟨U, V, hU, hV, hAU, hxV, hUV⟩ := exists_open_sep_fatWedge hx
    exact ⟨V, U, hV, hU, satOut V (Set.disjoint_of_subset_right hAU hUV.symm), satIn U hAU,
      hxV, hAU hz, hUV.symm⟩
  · have hxz' : x ≠ z := fun h => hxz (Or.inl h)
    obtain ⟨U, V, hU, hV, hxU, hzV, hUV⟩ := t2_separation hxz'
    set W : Set (KPi (Susp G) n) := smashHeight (G := G) n ⁻¹' Ioi 0
    have hW : IsOpen W := isOpen_Ioi.preimage (continuous_smashHeight n)
    have hWd : Disjoint W (fatWedge (Susp G) (vMinus G) n) := Set.disjoint_left.2 fun w hw hwA => by
      have h1 : (0 : ℝ) < smashHeight n w := hw
      rw [(smashHeight_eq_zero_iff n w).2 hwA] at h1
      exact lt_irrefl _ h1
    have mem : ∀ y, y ∉ fatWedge (Susp G) (vMinus G) n → y ∈ W := fun y hy =>
      lt_of_le_of_ne (smashHeight_nonneg n y) (Ne.symm ((smashHeight_eq_zero_iff n y).not.2 hy))
    exact ⟨U ∩ W, V ∩ W, hU.inter hW, hV.inter hW,
      satOut _ (Set.disjoint_of_subset_left Set.inter_subset_right hWd),
      satOut _ (Set.disjoint_of_subset_left Set.inter_subset_right hWd),
      ⟨hxU, mem x hx⟩, ⟨hzV, mem z hz⟩,
      Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hUV⟩

end Hausdorff

/-! ### The quotient map `q_n` -/

section Quotient

/-- The `k`-ification `kify (Fin n → Y)` is the CGWH product `KPi Y n` (identity on points). -/
def kifyPiHomeomorphKPi (Y : Type u) [TopologicalSpace Y] (n : ℕ) :
    kify.{u} (Fin n → Y) ≃ₜ KPi Y n where
  toFun x := KPi.ofPi Y n (WithGeneratedByTopology.equiv x)
  invFun x := WithGeneratedByTopology.equiv.symm (KPi.toPi Y n x)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (KPi.continuous_iff Y n _).2 WithGeneratedByTopology.continuous_equiv
  continuous_invFun := by
    have := isGeneratedBy_of_uCompactlyGeneratedSpace.{u} (KPi Y n)
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) _).2
      (KPi.continuous_toPi Y n)

/-- `G^n × I^n ≃ₜ (G × I)^n`. -/
def piProdHomeomorph (G : Type u) [TopologicalSpace G] (n : ℕ) :
    (Fin n → G) × (Fin n → I) ≃ₜ (Fin n → G × I) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (G : Type u) [TopologicalSpace G] [One G] (n : ℕ)

/-- The suspension quotient on each coordinate, landing in the CGWH product. -/
def suspCoords (p : (Fin n → G) × (Fin n → I)) : KPi (Susp G) n :=
  KPi.ofPi _ n fun i => Susp.mk G (p.1 i, p.2 i)

variable [LocallyCompactSpace G] [T2Space G]

instance isGeneratedBy_prod_unitInterval : IsGeneratedBy tests.{u} (G × I) :=
  isGeneratedBy_of_locallyCompact _

/-- The coordinatewise suspension quotient `G^n × I^n → KPi (Susp G) n` is a quotient map. -/
theorem isQuotientMap_suspCoords : IsQuotientMap (suspCoords G n) := by
  have : IsGeneratedBy tests.{u} (Susp G) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{u} (Fin n → G × I) := isGeneratedBy_of_locallyCompact _
  have h1 := isQuotientMap_kifyMap_piMap.{u} (A := fun _ : Fin n => G × I)
    (B := fun _ : Fin n => Susp G) (q := fun _ => ⟨Susp.mk G, Susp.continuous_mk G⟩)
    fun _ => Susp.isQuotientMap_mk G
  have h := (kifyPiHomeomorphKPi (Susp G) n).isQuotientMap.comp (h1.comp
    ((piProdHomeomorph G n).trans
      (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := Fin n → G × I)).symm).isQuotientMap)
  exact h

lemma continuous_suspCoords : Continuous (suspCoords G n) :=
  (isQuotientMap_suspCoords G n).continuous

/-- **The quotient map** `q_n : G^n × I^n → S_G^{∧ n}`. -/
def smashQ : C((Fin n → G) × (Fin n → I), Smash (Susp G) (vMinus G) n) where
  toFun p := Smash.mk _ _ n (suspCoords G n p)
  continuous_toFun := (Smash.continuous_mk _ _ n).comp (continuous_suspCoords G n)

lemma smashQ_apply (p : (Fin n → G) × (Fin n → I)) :
    smashQ G n p = Smash.mk _ _ n (suspCoords G n p) := rfl

/-- **`q_n` is a quotient map.** -/
theorem isQuotientMap_smashQ : IsQuotientMap (smashQ G n) :=
  (Smash.isQuotientMap_mk _ _ n).comp (isQuotientMap_suspCoords G n)

end Quotient

/-! ### The exact relation -/

section Relation

variable {G : Type u} [TopologicalSpace G] [One G] {n : ℕ}

lemma suspCoords_mem_fatWedge_iff (p : (Fin n → G) × (Fin n → I)) :
    suspCoords G n p ∈ fatWedge (Susp G) (vMinus G) n ↔ ∃ i, p.2 i = 0 := by
  simp only [fatWedge, suspCoords, KPi.ofPi]
  exact exists_congr fun i => Susp.mk_eq_vMinus_iff

variable [LocallyCompactSpace G] [T2Space G]

/-- Any zero time gives the basepoint. -/
theorem smashQ_eq_base_of_zero {g : Fin n → G} {t : Fin n → I} {i : Fin n} (hi : t i = 0) :
    smashQ G n (g, t) = Smash.base _ _ n :=
  Smash.mk_eq_base ((suspCoords_mem_fatWedge_iff (g, t)).2 ⟨i, hi⟩)

/-- **The exact quotient relation of `q_n`.** -/
theorem smashQ_eq_iff {g g' : Fin n → G} {t t' : Fin n → I} :
    smashQ G n (g, t) = smashQ G n (g', t') ↔
      ((∃ i, t i = 0) ∧ (∃ i, t' i = 0)) ∨
        ((∀ i, t i ≠ 0) ∧ (∀ i, t' i ≠ 0) ∧ {i | t i < 1} = {i | t' i < 1} ∧
          ∀ i, t i < 1 → t i = t' i ∧ g i = g' i) := by
  rw [smashQ_apply, smashQ_apply, Smash.mk_eq_mk_iff]
  have hw := suspCoords_mem_fatWedge_iff (G := G) (n := n) (g, t)
  have hw' := suspCoords_mem_fatWedge_iff (G := G) (n := n) (g', t')
  simp only at hw hw'
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · by_cases h0 : ∃ i, t i = 0
      · exact Or.inl ⟨h0, hw'.1 (h ▸ hw.2 h0)⟩
      · have h0' : ¬ ∃ i, t' i = 0 := fun h0' => h0 (hw.1 (h ▸ hw'.2 h0'))
        push Not at h0 h0'
        have hi : ∀ i, suspRel G (g i, t i) (g' i, t' i) := fun i =>
          Susp.mk_eq_mk_iff.1 (congrFun h i)
        refine Or.inr ⟨h0, h0', ?_, fun i hti => ?_⟩
        · ext i
          simp only [Set.mem_ofPred_eq]
          rcases hi i with e | ⟨e1, -⟩ | ⟨e1, e2⟩
          · rw [(Prod.mk.inj e).2]
          · exact absurd e1 (h0 i)
          · change t i = 1 at e1
            change t' i = 1 at e2
            rw [e1, e2]
        · rcases hi i with e | ⟨e1, -⟩ | ⟨e1, -⟩
          · exact ⟨(Prod.mk.inj e).2, (Prod.mk.inj e).1⟩
          · exact absurd e1 (h0 i)
          · change t i = 1 at e1
            rw [e1] at hti; exact absurd hti (lt_irrefl _)
    · exact Or.inl ⟨hw.1 h1, hw'.1 h2⟩
  · rintro (⟨h1, h2⟩ | ⟨-, -, hs, he⟩)
    · exact Or.inr ⟨hw.2 h1, hw'.2 h2⟩
    · refine Or.inl (funext fun i => ?_)
      change Susp.mk G (g i, t i) = Susp.mk G (g' i, t' i)
      by_cases hti : t i < 1
      · rw [(he i hti).1, (he i hti).2]
      · have ht' : ¬ t' i < 1 := fun h => hti (by
          have : i ∈ {i | t' i < 1} := h
          rw [← hs] at this
          exact this)
        rw [le_antisymm le_one' (not_lt.1 hti), le_antisymm le_one' (not_lt.1 ht'),
          Susp.mk_one, Susp.mk_one]

end Relation

/-! ### Characteristic maps -/

section CharMap

/-- Extend a family on `J ⊆ Fin n` by the constant `a` off `J`. -/
def extendFin {α : Type*} {n : ℕ} (a : α) (J : Finset (Fin n)) (f : J → α) : Fin n → α :=
  fun i => if h : i ∈ J then f ⟨i, h⟩ else a

@[simp]
lemma extendFin_of_mem {α : Type*} {n : ℕ} (a : α) {J : Finset (Fin n)} (f : J → α) {i : Fin n}
    (h : i ∈ J) : extendFin a J f i = f ⟨i, h⟩ := by
  simp [extendFin, h]

@[simp]
lemma extendFin_of_notMem {α : Type*} {n : ℕ} (a : α) {J : Finset (Fin n)} (f : J → α)
    {i : Fin n} (h : i ∉ J) : extendFin a J f i = a := by
  simp [extendFin, h]

lemma continuous_extendFin {α : Type*} [TopologicalSpace α] {n : ℕ} (a : α)
    (J : Finset (Fin n)) : Continuous (extendFin a J) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ J
  · simp only [extendFin_of_mem _ _ h]; exact continuous_apply _
  · simp only [extendFin_of_notMem _ _ h]; exact continuous_const

variable (G : Type u) [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-- **The characteristic map** of `J ⊆ {1, …, n}`: insert time `1` and label `1` in the
omitted coordinates, then apply `q_n`. -/
def charMap (J : Finset (Fin n)) : C((J → G) × (J → I), Smash (Susp G) (vMinus G) n) :=
  (smashQ G n).comp ⟨fun p => (extendFin 1 J p.1, extendFin 1 J p.2),
    ((continuous_extendFin _ J).comp continuous_fst).prodMk
      ((continuous_extendFin _ J).comp continuous_snd)⟩

lemma charMap_apply (J : Finset (Fin n)) (p : (J → G) × (J → I)) :
    charMap G n J p = smashQ G n (extendFin 1 J p.1, extendFin 1 J p.2) := rfl

/-- `q_n` factors through the characteristic map of `J = {i | tᵢ < 1}`: every coordinate with
time one is erased together with its label. -/
theorem smashQ_eq_charMap (g : Fin n → G) (t : Fin n → I) :
    smashQ G n (g, t) = charMap G n (Finset.univ.filter fun i => t i < 1)
      (fun j => g j, fun j => t j) := by
  rw [charMap_apply, smashQ_apply, smashQ_apply]
  congr 1
  funext i
  change Susp.mk G (g i, t i) = Susp.mk G (extendFin 1 _ (fun j => g j) i,
    extendFin 1 _ (fun j => t j) i)
  by_cases h : t i < 1
  · have hi : i ∈ Finset.univ.filter fun i => t i < 1 := by simp [h]
    rw [extendFin_of_mem _ _ hi, extendFin_of_mem _ _ hi]
  · have hi : i ∉ Finset.univ.filter fun i => t i < 1 := by simp [h]
    rw [extendFin_of_notMem _ _ hi, extendFin_of_notMem _ _ hi]
    rw [le_antisymm le_one' (not_lt.1 h), Susp.mk_one, Susp.mk_one]

end CharMap

/-! ### The models `X_n(G)`, `n > 0` -/

section Models

variable (G : Type u) [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-- `X_n(G)` is Hausdorff for `n > 0`. -/
instance t2Space_X : T2Space (X G (n + 1)) :=
  inferInstanceAs (T2Space (Smash (Susp G) (vMinus G) (n + 1)))

end Models

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
