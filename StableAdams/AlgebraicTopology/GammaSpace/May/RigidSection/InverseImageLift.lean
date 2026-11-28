module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidImage
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid lifts of the May inverse-image functors

For a pointed map `d : 𝐦 → 𝐧`, a rank `I` and a pointed subset `U ⊆ 𝐦`, the May
inverse-image functor `mayReindex d` maps the rigid section `𝒜_I^U(𝐦)` into
`𝒜_{d_* I}^{d_I(U)}(𝐧)`, where `d_I` is the graded rigid image
(`RigidSubset.image`).  The ingredients are the rank formula `(d^𝒜 a)_{{0,s}}` has grade
`(d_* I)(s)`, and the basepoint calculus: tensors of basepoints are basepoints, positive basepoints
absorb, and labels fix basepoints — so the object `a_{d⁻¹{0,s}}`, which is the inverse comparison
`γ⁻¹` applied to the ordered tensor of its singletons, is the basepoint as soon as `s ∉ d_I(U)`.

This requires zero-grade spaces to be points (`X 0 = *`), which holds for `N(ℂ, 𝕊)` and
`GL^top(ℂ, 𝕊)` (`𝕊^0` is the one-point space, *not* `OnePoint(ℂ⁰)`).

The lifts `rigidReindexF` are the restrictions of the actual functor `mayReindex d`.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.RigidSubset CategoryTheory MonoidalCategory
  Finset

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### The basepoint calculus -/

section PtCalc

variable {P : GradedTPC.{0}}

/-- An object is the basepoint of its grade. -/
def IsPtOb (b : P.Ob) : Prop := P.obEquiv b = ⟨P.grade b, P.pt (P.grade b)⟩

theorem isPtOb_of_eq {b : P.Ob} {i : ℕ} (h : P.obEquiv b = ⟨i, P.pt i⟩) : IsPtOb b := by
  unfold IsPtOb GradedTPC.grade
  rw [h]

theorem IsPtOb.eq {b : P.Ob} (hb : IsPtOb b) {i : ℕ} (hi : P.grade b = i) :
    P.obEquiv b = ⟨i, P.pt i⟩ := by
  rw [hb, hi]

theorem eq_unit_of_grade (h0 : ∀ x : P.X 0, x = P.pt 0) {b : P.Ob} (hb : P.grade b = 0) :
    b = P.unit := by
  apply P.obEquiv.injective
  rw [P.unit_eq]
  unfold GradedTPC.grade at hb
  revert hb
  generalize P.obEquiv b = q
  rintro hq
  obtain ⟨i, x⟩ := q
  simp only at hq
  subst hq
  rw [h0 x]

theorem snd_eq_pt (p : Σ i, P.X i) (h : p = ⟨p.1, P.pt p.1⟩) : p.2 = P.pt p.1 := by
  obtain ⟨i, x⟩ := p
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

theorem isPtOb_unit : IsPtOb (P := P) P.unit := isPtOb_of_eq P.unit_eq

theorem isPtOb_tensor (h0 : ∀ x : P.X 0, x = P.pt 0) {a b : P.Ob} (ha : IsPtOb a) (hb : IsPtOb b) :
    IsPtOb (P.tensorOb a b) := by
  rcases Nat.eq_zero_or_pos (P.grade a) with ha0 | ha0
  · rw [eq_unit_of_grade h0 ha0, P.unit_tensorOb]; exact hb
  rcases Nat.eq_zero_or_pos (P.grade b) with hb0 | hb0
  · rw [eq_unit_of_grade h0 hb0, P.tensorOb_unit]; exact ha
  refine isPtOb_of_eq (i := P.grade a + P.grade b) ?_
  rw [P.tensorOb_eq]
  revert ha0 hb0
  unfold IsPtOb GradedTPC.grade at *
  revert ha hb
  generalize P.obEquiv a = p
  generalize P.obEquiv b = q
  rintro hp' hq' hp hq
  rw [snd_eq_pt p hp', snd_eq_pt q hq']
  exact congrArg (Sigma.mk _) (P.collapse_left _ _ _ hp hq)

theorem isPtOb_tensor_left (h0 : ∀ x : P.X 0, x = P.pt 0) {a : P.Ob} (ha : IsPtOb a)
    (hpos : 0 < P.grade a) (b : P.Ob) : IsPtOb (P.tensorOb a b) := by
  rcases Nat.eq_zero_or_pos (P.grade b) with hb0 | hb0
  · rw [eq_unit_of_grade h0 hb0, P.tensorOb_unit]; exact ha
  refine isPtOb_of_eq (i := P.grade a + P.grade b) ?_
  rw [P.tensorOb_eq]
  revert hpos hb0
  unfold IsPtOb GradedTPC.grade at *
  revert ha
  generalize P.obEquiv a = p
  generalize P.obEquiv b = q
  rintro hp' hp hq
  rw [snd_eq_pt p hp']
  exact congrArg (Sigma.mk _) (P.collapse_left _ _ _ hp hq)

theorem isPtOb_tensor_right (h0 : ∀ x : P.X 0, x = P.pt 0) (a : P.Ob) {b : P.Ob} (hb : IsPtOb b)
    (hpos : 0 < P.grade b) : IsPtOb (P.tensorOb a b) := by
  rcases Nat.eq_zero_or_pos (P.grade a) with ha0 | ha0
  · rw [eq_unit_of_grade h0 ha0, P.unit_tensorOb]; exact hb
  refine isPtOb_of_eq (i := P.grade a + P.grade b) ?_
  rw [P.tensorOb_eq]
  revert hpos ha0
  unfold IsPtOb GradedTPC.grade at *
  revert hb
  generalize P.obEquiv a = p
  generalize P.obEquiv b = q
  rintro hq' hq hp
  rw [snd_eq_pt q hq']
  exact congrArg (Sigma.mk _) (P.collapse_right _ _ _ hp hq)

variable {ι : Type} (x : ι → P.Obj)

theorem isPtOb_tensorFam_of_forall (h0 : ∀ x : P.X 0, x = P.pt 0) :
    ∀ l : List ι, (∀ k ∈ l, IsPtOb (x k)) → IsPtOb (P := P) (Shuffle.tensorFam x l)
  | [], _ => isPtOb_unit
  | k :: l, h => isPtOb_tensor h0 (h k List.mem_cons_self)
      (isPtOb_tensorFam_of_forall h0 l fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))

theorem isPtOb_tensorFam_of_exists (h0 : ∀ x : P.X 0, x = P.pt 0) :
    ∀ l : List ι, (∃ k ∈ l, IsPtOb (x k) ∧ 0 < P.grade (x k)) →
      IsPtOb (P := P) (Shuffle.tensorFam x l) ∧ 0 < P.grade (Shuffle.tensorFam x l)
  | [], ⟨_, hk, _⟩ => absurd hk List.not_mem_nil
  | k :: l, ⟨k', hk', hpt, hpos⟩ => by
    have hg : P.grade (Shuffle.tensorFam x (k :: l)) =
        P.grade (x k) + P.grade (Shuffle.tensorFam x l) := P.grade_tensorOb _ _
    rcases List.mem_cons.1 hk' with rfl | hl
    · exact ⟨isPtOb_tensor_left h0 hpt hpos _, by rw [hg]; omega⟩
    · obtain ⟨h1, h2⟩ := isPtOb_tensorFam_of_exists h0 l ⟨k', hl, hpt, hpos⟩
      exact ⟨isPtOb_tensor_right h0 _ h1 h2, by rw [hg]; omega⟩

end PtCalc

/-! ### Grades and basepoints of reindexed May objects -/

section Reindex

variable (P : GradedTPC.{0}) {m n : ℕ}

/-- The grade of a May object at `T` is the rank sum over `T`. -/
theorem grade_mayOb (a : MayObj P.toPermCat (Fin (m + 1)) 0) (T : RigidSubset (Fin (m + 1)) 0) :
    P.grade (a.ob T) = gradeSum (extGrade fun t => P.grade (a.ob (single t))) T := by
  have h1 := P.grade_src ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  have h2 := P.grade_tgt ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  rw [((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq] at h1
  rw [((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq] at h2
  rw [h1, ← h2]
  exact P.grade_sectionObj _ T

/-- The rank sum over a block `d⁻¹{0, s}` is the pushed-forward grade. -/
theorem gradeSum_blk (d : Fin (m + 1) → Fin (n + 1)) (I : JJ m → ℕ) (s : JJ n) :
    gradeSum (extGrade I) (pullback d 0 (single s)) = NatGrade.push d 0 (extGrade I) s.1 := by
  rw [NatGrade.push_apply_of_ne _ _ s.2]
  unfold gradeSum pullback
  have hF : (univ.filter fun a : Fin (m + 1) => d a ∈ (single s).carrier ∧ d a ≠ 0) =
      univ.filter fun a => d a = s.1 := by
    refine Finset.filter_congr fun a _ => ?_
    simp only [single, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h; exact ⟨Or.inr h, h ▸ s.2⟩
  simp only
  rw [hF]
  by_cases h0 : (0 : Fin (m + 1)) ∈ univ.filter fun a => d a = s.1
  · rw [Finset.insert_eq_of_mem h0]
  · rw [Finset.sum_insert h0, (extGrade I).2, zero_add]

/-- **Ranks of reindexed objects are pushed forward**: `rank(d^𝒜 a) = d_* I`. -/
theorem rank_reindex (d : Fin (m + 1) → Fin (n + 1)) {I : JJ m → ℕ}
    (a : MayTop P.toContPermCat (Fin (m + 1)) 0) (hI : P.rank m a = I) :
    P.rank n (show MayTop P.toContPermCat (Fin (n + 1)) 0 from
      MayObj.reindexObj d 0 (show MayObj P.toPermCat (Fin (m + 1)) 0 from a)) =
      fun s => NatGrade.push d 0 (extGrade I) s.1 := by
  funext s
  change P.grade ((show MayObj P.toPermCat (Fin (m + 1)) 0 from a).ob (pullback d 0 (single s))) = _
  rw [grade_mayOb, ← gradeSum_blk d I s]
  exact congrArg (fun J => gradeSum (extGrade J) (pullback d 0 (single s))) hI

variable {P}

/-- **Rigidity of reindexed objects**: if `a` is `U`-rigid of rank `I` and `s ∉ d_I(U)`, then
`(d^𝒜 a)_{{0,s}} = a_{d⁻¹{0,s}}` is the basepoint. -/
theorem isPtOb_reindex (h0 : ∀ x : P.X 0, x = P.pt 0) (hpt : PointedLabels P)
    (d : Fin (m + 1) → Fin (n + 1)) {I : JJ m → ℕ} {U : RigidSubset (Fin (m + 1)) 0}
    (a : MayTop P.toContPermCat (Fin (m + 1)) 0) (ha : RigidOb P m I U a) (s : JJ n)
    (hs : s.1 ∉ (RigidSubset.image d 0 (extGrade I) U).carrier) :
    IsPtOb (P := P) ((show MayObj P.toPermCat (Fin (m + 1)) 0 from a).ob (pullback d 0 (single s))) := by
  set a' : MayObj P.toPermCat (Fin (m + 1)) 0 := a
  set V : RigidSubset (Fin (m + 1)) 0 := pullback d 0 (single s)
  -- the ordered tensor of the singletons over `V` is a basepoint
  have hsing : ∀ t : JJ m, t.1 ∉ U.carrier → IsPtOb (P := P) (singles a' t) :=
    fun t ht => isPtOb_of_eq (ha.2 t ht)
  have hw : IsPtOb (P := P) (Shuffle.tensorFam (singles a') (ordList V)) := by
    have hs' : ¬ ((∃ b ∈ U.carrier, d b = s.1) ∧ ∀ b, d b = s.1 → b ∈ U.carrier ∨ extGrade I b = 0) := by
      intro h
      exact hs (mem_rigidImage.2 (Or.inr ⟨s.2, h⟩))
    by_cases hex : ∃ b ∈ U.carrier, d b = s.1
    · have hall : ¬ ∀ b, d b = s.1 → b ∈ U.carrier ∨ extGrade I b = 0 := fun h => hs' ⟨hex, h⟩
      simp only [not_forall, not_or, exists_prop] at hall
      obtain ⟨b, hdb, hbU, hbI⟩ := hall
      have hb0 : b ≠ 0 := fun h => hbI (by rw [h]; exact (extGrade I).2)
      refine (isPtOb_tensorFam_of_exists (P := P) (singles a') h0 (ordList V)
        ⟨⟨b, hb0⟩, mem_ordList_blk.2 hdb, hsing ⟨b, hb0⟩ hbU, ?_⟩).1
      have hg : P.grade (singles a' ⟨b, hb0⟩) = I ⟨b, hb0⟩ := congrArg Sigma.fst (ha.2 ⟨b, hb0⟩ hbU)
      rw [hg, ← extGrade_coe I ⟨b, hb0⟩]
      exact Nat.pos_of_ne_zero hbI
    · refine isPtOb_tensorFam_of_forall (P := P) (singles a') h0 (ordList V) fun t ht => hsing t ?_
      intro htU
      exact hex ⟨t.1, htU, mem_ordList_blk.1 ht⟩
  -- the inverse comparison `γ⁻¹ : w → a_V` moves the basepoint to the basepoint
  have hγ := isIso_gammaApp a' V
  let g := ((@inv _ _ _ _ (gammaApp a' V) hγ : _ ⟶ _) : ArrowCat.Hom _ _ _)
  have hsrc : P.obEquiv (P.src g.val) = ⟨P.grade (P.src g.val), P.pt (P.grade (P.src g.val))⟩ := by
    rw [g.src_eq]; exact hw
  have htgt := P.obEquiv_tgt_of_src g.val hsrc (P.grade_src g.val).symm
  rw [hpt] at htgt
  rw [g.tgt_eq] at htgt
  exact isPtOb_of_eq htgt

/-- **`d^𝒜` maps `𝒜_I^U(𝐦)` into `𝒜_{d_* I}^{d_I(U)}(𝐧)`.** -/
theorem rigidOb_reindex (h0 : ∀ x : P.X 0, x = P.pt 0) (hpt : PointedLabels P)
    (d : Fin (m + 1) → Fin (n + 1)) {I : JJ m → ℕ} {U : RigidSubset (Fin (m + 1)) 0}
    (a : MayTop P.toContPermCat (Fin (m + 1)) 0) (ha : RigidOb P m I U a) :
    RigidOb P n (fun s => NatGrade.push d 0 (extGrade I) s.1) (RigidSubset.image d 0 (extGrade I) U)
      (show MayTop P.toContPermCat (Fin (n + 1)) 0 from
        MayObj.reindexObj d 0 (show MayObj P.toPermCat (Fin (m + 1)) 0 from a)) := by
  have hr := rank_reindex P d a ha.1
  refine ⟨hr, fun s hs => (isPtOb_reindex h0 hpt d a ha s hs).eq (congrFun hr s)⟩

end Reindex

/-! ### The rigid lifts as internal functors -/

section Lift

/-- The inclusion of a full subcategory into the ambient internal category. -/
def subValF (A : ContArrowCat.{0}) (s : Set A.Ob) : ContArrowFunctor (fullSub A s) A where
  obMap a := (show s from a).1
  morMap f := (show subMor A s from f).1
  continuous_obMap := continuous_subtype_val.comp (continuous_kspace_val (Y := s))
  continuous_morMap := continuous_subtype_val.comp (continuous_kspace_val (Y := subMor A s))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable (P : GradedTPC.{0}) (h0 : ∀ x : P.X 0, x = P.pt 0) (hpt : PointedLabels P) {m n : ℕ}
  (d : Fin (m + 1) → Fin (n + 1)) (I : JJ m → ℕ) (U : RigidSubset (Fin (m + 1)) 0)

/-- The pushed-forward rank `d_* I` on `J n`. -/
abbrev pushRank : JJ n → ℕ := fun s => NatGrade.push d 0 (extGrade I) s.1

/-- The graded rigid image `d_I(U)`. -/
abbrev imageR : RigidSubset (Fin (n + 1)) 0 := RigidSubset.image d 0 (extGrade I) U

/-- **The rigid lift** `d^𝒜 : 𝒜_I^U(𝐦) ⟶ 𝒜_{d_* I}^{d_I(U)}(𝐧)` of the May inverse-image functor. -/
def rigidReindexF : ContArrowFunctor (rigidMay P m I U) (rigidMay P n (pushRank d I) (imageR d I U)) where
  obMap a := (⟨(mayReindex P.toContPermCat (a₀ := 0) d 0).obMap (show rigidSet P m I U from a).1,
    rigidOb_reindex h0 hpt d _ (show rigidSet P m I U from a).2⟩ : rigidSet P n _ _)
  morMap f := (⟨(mayReindex P.toContPermCat (a₀ := 0) d 0).morMap
      (show subMor (mayCat P m) (rigidSet P m I U) from f).1,
    rigidOb_reindex h0 hpt d _ (show subMor (mayCat P m) (rigidSet P m I U) from f).2.1,
    rigidOb_reindex h0 hpt d _ (show subMor (mayCat P m) (rigidSet P m I U) from f).2.2⟩ :
      subMor (mayCat P n) (rigidSet P n _ _))
  continuous_obMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun a : rigidSet P m I U => (⟨(mayReindex P.toContPermCat (a₀ := 0) d 0).obMap a.1,
      rigidOb_reindex h0 hpt d _ a.2⟩ : rigidSet P n (pushRank d I) (imageR d I U)),
      ((mayReindex P.toContPermCat (a₀ := 0) d 0).continuous_obMap.comp
        continuous_subtype_val).subtype_mk _⟩
  continuous_morMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun f : subMor (mayCat P m) (rigidSet P m I U) =>
      (⟨(mayReindex P.toContPermCat (a₀ := 0) d 0).morMap f.1,
        rigidOb_reindex h0 hpt d _ f.2.1, rigidOb_reindex h0 hpt d _ f.2.2⟩ :
          subMor (mayCat P n) (rigidSet P n (pushRank d I) (imageR d I U))),
      ((mayReindex P.toContPermCat (a₀ := 0) d 0).continuous_morMap.comp
        continuous_subtype_val).subtype_mk _⟩
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := Subtype.ext ((mayReindex P.toContPermCat (a₀ := 0) d 0).morMap_ident _)
  morMap_comp _ _ _ := Subtype.ext ((mayReindex P.toContPermCat (a₀ := 0) d 0).morMap_comp _ _ _)

end Lift

end StableAdams.ConnectiveComplexKTheory.Graded
