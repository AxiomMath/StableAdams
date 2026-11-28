module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.FixedSmashData
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.NatGrade
public import StableAdams.Topology.Algebra.Monoid.CGWHProduct
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Coordinates

@[expose] public section

/-!
# The inverse-pair May model

For continuous fixed-smash action data `P`, a finite pointed set `(A, a₀)` and a grade `I`, the
forward May category `𝓜_I(A)` has the coherent objects `(a_T, i_{R,T})` of May's category of the
underlying permutative category with `a_T` of grade `μ_I(T)`; its object topology is the k-ified
subspace topology of the forward coordinates `a_T ∈ V_{μ_I(T)}`, `i_{R,T} ∈ M_{μ_I(R ∪ T)}`. Total
arrows `(a, b, (α_T))` retain both coherent endpoints, with the k-ified subspace topology of the
product of the two object spaces and the component labels. The enriched model `𝓜_I^±(A)` has the
same records, retaining for every comparison label its inverse as a coordinate of `U^±(M_{μ_I(R∪T)})`;
`W : 𝓜_I^±(A) → 𝓜_I(A)` is the setwise bijective forgetful map. Pointed inverse images act by the
original formulas. For a pointed `S ⊆ A`, `ε_{I,S}(T) ⇔ ∃ t ∈ T \ S, I(t) > 0`; the proposed reset
replaces `a_T` by the grade basepoint when `ε_{I,S}(T)` and keeps all labels; `𝓜_I^S(A)`,
`𝓜_I^{±,S}(A)` are the fixed-record subcategories. Finally `M^I = ∏_{a ≠ 0} M_{I(a)}` and
`H_I^± = ∏_{|T \ 0| ≥ 2} U^±(M_{μ_I(T)})`.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset

namespace FixedSmashData

variable (P : FixedSmashData.{u})

/-! ### Labels of arrows -/

/-- The grade of an arrow. -/
def morGrade (m : P.Mor) : ℕ := (P.morEquiv m).1

/-- The label of an arrow. -/
def label (m : P.Mor) : P.M (P.morGrade m) := (show P.V _ × P.M _ from (P.morEquiv m).2).2

/-- The label of an arrow, read in a grade known to be its own. -/
def labelAt (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) : P.M k := e ▸ P.label m

/-- The point of an object, read in a grade known to be its own. -/
def ptAt (a : P.Ob) {k : ℕ} (e : P.grade a = k) : P.V k := e ▸ (P.obEquiv a).2

lemma grade_src (m : P.Mor) : P.grade (P.src m) = P.morGrade m := congrArg Sigma.fst (P.src_eq m)

lemma grade_tgt (m : P.Mor) : P.grade (P.tgt m) = P.morGrade m := congrArg Sigma.fst (P.tgt_eq m)

lemma labelAt_eq (m : P.Mor) {k : ℕ} {x : P.V k} {g : P.M k}
    (hm : P.morEquiv m = ⟨k, show KSpace (P.V k × P.M k) from (x, g)⟩) (e : P.morGrade m = k) :
    P.labelAt m e = g := by
  unfold labelAt label morGrade at *
  revert e
  rw [hm]
  intro e
  rfl

lemma morEquiv_ident' (a : P.Ob) {i : ℕ} {x : P.V i} (h : P.obEquiv a = ⟨i, x⟩) :
    P.morEquiv (P.ident a) = ⟨i, show KSpace (P.V i × P.M i) from (x, 1)⟩ := by
  rw [P.ident_eq, h]

lemma morEquiv_comp' (f g : P.Mor) (hfg : P.tgt f = P.src g) {i : ℕ} {x y : P.V i} {a b : P.M i}
    (hf : P.morEquiv f = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩)
    (hg : P.morEquiv g = ⟨i, show KSpace (P.V i × P.M i) from (y, b)⟩) :
    P.morEquiv (P.comp f g hfg) = ⟨i, show KSpace (P.V i × P.M i) from (x, a * b)⟩ := by
  rw [P.comp_eq f g hfg (by rw [hf, hg])]
  generalize_proofs e
  revert e
  rw [hf, hg]
  intro e
  rfl

lemma obEquiv_src' (m : P.Mor) {i : ℕ} {x : P.V i} {a : P.M i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩) :
    P.obEquiv (P.src m) = ⟨i, x⟩ := by rw [P.src_eq, hm]

/-- Every arrow has coordinates. -/
lemma exists_coords (m : P.Mor) :
    ∃ (i : ℕ) (x : P.V i) (a : P.M i), P.morEquiv m = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩ :=
  ⟨(P.morEquiv m).1, (show P.V _ × P.M _ from (P.morEquiv m).2).1,
    (show P.V _ × P.M _ from (P.morEquiv m).2).2, rfl⟩

/-- **The label of an invertible arrow is a unit**, with inverse the label of the inverse arrow. -/
lemma labelAt_mul_inv (m m' : P.Mor) (h₁ : P.tgt m = P.src m') (h₂ : P.tgt m' = P.src m)
    (e₁ : P.comp m m' h₁ = P.ident (P.src m)) (e₂ : P.comp m' m h₂ = P.ident (P.tgt m))
    {k : ℕ} (hk : P.morGrade m = k) (hk' : P.morGrade m' = k) :
    P.labelAt m hk * P.labelAt m' hk' = 1 ∧ P.labelAt m' hk' * P.labelAt m hk = 1 := by
  obtain ⟨i, x, a, hm⟩ := P.exists_coords m
  obtain ⟨i', x', a', hm'⟩ := P.exists_coords m'
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans hk
  have hi' : i' = k := (congrArg Sigma.fst hm').symm.trans hk'
  subst hi hi'
  rw [P.labelAt_eq m hm, P.labelAt_eq m' hm']
  have c₁ := P.morEquiv_comp' m m' h₁ hm hm'
  rw [e₁, P.morEquiv_ident' _ (P.obEquiv_src' m hm)] at c₁
  have hsrc : P.obEquiv (P.src m) = P.obEquiv (P.tgt m') := by rw [h₂]
  have c₂ := P.morEquiv_comp' m' m h₂ hm' hm
  rw [e₂, P.morEquiv_ident' _ ((congrArg P.obEquiv h₁).trans (P.obEquiv_src' m' hm'))] at c₂
  exact ⟨(congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 c₁).2)).symm,
    (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 c₂).2)).symm⟩

end FixedSmashData

namespace InversePair

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] {a₀ : A}

/-! ### Grades of pointed subsets -/

/-- The total grade `μ_I(T) = Σ_{t ∈ T} I(t)` of a pointed subset. -/
def mu (I : NatGrade A a₀) (T : RigidSubset A a₀) : ℕ := ∑ t ∈ T.carrier, I t

/-- Disjoint pairs of pointed subsets, indexing the comparison labels. -/
abbrev DisjPair (A : Type) [DecidableEq A] (a₀ : A) : Type :=
  {p : RigidSubset A a₀ × RigidSubset A a₀ // Disj p.1 p.2}

/-! ### The forward May category `𝓜_I(A)` -/

variable (I : NatGrade A a₀)

/-- The grade-`I` condition on a May family: `a_T` has grade `μ_I(T)`. -/
def GradeI (a : MayObj P.toPermCat A a₀) : Prop := ∀ T, P.grade (a.ob T) = mu I T

/-- **Objects of `𝓜_I(A)`**: coherent May objects `(a_T, i_{R,T})` with `a_T ∈ V_{μ_I(T)}`. -/
abbrev FwdOb : Type u := {a : MayObj P.toPermCat A a₀ // GradeI P I a}

/-- The ambient product of forward coordinates `∏_T V_{μ_I(T)} × ∏_{R,T} M_{μ_I(R ∪ T)}`. -/
abbrev FwdRec : Type u :=
  (∀ T : RigidSubset A a₀, P.V (mu I T)) × (∀ p : DisjPair A a₀, P.M (mu I (p.1.1 ⊔ p.1.2)))

variable {P I}

lemma cmp_grade (a : FwdOb P I) (p : DisjPair A a₀) :
    P.morGrade (a.1.cmpVal p.1.1 p.1.2 p.2) = mu I (p.1.1 ⊔ p.1.2) :=
  (P.grade_src _).symm.trans ((congrArg P.grade (MayObj.src_cmpVal (a := a.1) _ _ p.2)).trans (a.2 _))

/-- The comparison label `i_{R,T} ∈ M_{μ_I(R ∪ T)}`. -/
def cmpLabel (a : FwdOb P I) (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) :=
  P.labelAt (a.1.cmpVal p.1.1 p.1.2 p.2) (cmp_grade a p)

/-- **The forward coordinates** `(a_T, i_{R,T})` of an object. -/
def fwdRec (a : FwdOb P I) : FwdRec P I :=
  (fun T => P.ptAt (a.1.ob T) (a.2 T), cmpLabel a)

noncomputable instance : TopologicalSpace (FwdOb P I) :=
  @compactlyGenerated.{u} (FwdOb P I) (induced fwdRec inferInstance)

instance : UCompactlyGeneratedSpace.{u} (FwdOb P I) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (FwdOb P I) (induced fwdRec inferInstance)

/-- Grade-`I` total arrows: both coherent endpoints and the components, subject to naturality. -/
abbrev FwdMor (P : FixedSmashData.{u}) (I : NatGrade A a₀) : Type u :=
  {f : MayArr P.toPermCat A a₀ // GradeI P I f.src ∧ GradeI P I f.tgt}

/-- The source of a total arrow. -/
def FwdMor.srcOb (f : FwdMor P I) : FwdOb P I := ⟨f.1.src, f.2.1⟩

/-- The target of a total arrow. -/
def FwdMor.tgtOb (f : FwdMor P I) : FwdOb P I := ⟨f.1.tgt, f.2.2⟩

lemma FwdMor.comp_grade (f : FwdMor P I) (T : RigidSubset A a₀) : P.morGrade (f.1.cv T) = mu I T :=
  (P.grade_src _).symm.trans ((congrArg P.grade (MayArr.src_cv f.1 T)).trans (f.2.1 T))

/-- The component label `α_T ∈ M_{μ_I(T)}`. -/
def FwdMor.compLabel (f : FwdMor P I) (T : RigidSubset A a₀) : P.M (mu I T) :=
  P.labelAt (f.1.cv T) (f.comp_grade T)

/-- **The total arrow record** `(a, b, (α_T))`. -/
def arrRec (f : FwdMor P I) : FwdOb P I × FwdOb P I × (∀ T : RigidSubset A a₀, P.M (mu I T)) :=
  (f.srcOb, f.tgtOb, f.compLabel)

noncomputable instance : TopologicalSpace (FwdMor P I) :=
  @compactlyGenerated.{u} (FwdMor P I) (induced arrRec inferInstance)

instance : UCompactlyGeneratedSpace.{u} (FwdMor P I) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (FwdMor P I) (induced arrRec inferInstance)

variable (P I) in
/-- **The forward May category `𝓜_I(A)`** as a category object: grade-`I` coherent objects, total
arrows retaining both endpoints, componentwise identities and composition. -/
def fwdCat : ArrowCat.{u} where
  Ob := FwdOb P I
  Mor := FwdMor P I
  src := FwdMor.srcOb
  tgt := FwdMor.tgtOb
  ident a := ⟨MayArr.ident a.1, a.2, a.2⟩
  comp f g h := ⟨MayArr.comp f.1 g.1 (congrArg Subtype.val h), f.2.1, g.2.2⟩
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  ident_comp f := Subtype.ext ((mayPermCat P.toPermCat A a₀).ident_comp f.1)
  comp_ident f := Subtype.ext ((mayPermCat P.toPermCat A a₀).comp_ident f.1)
  assoc f g k h₁ h₂ := Subtype.ext ((mayPermCat P.toPermCat A a₀).assoc f.1 g.1 k.1 _ _)

/-! ### The enriched model `𝓜_I^±(A)` -/

instance (b : MayObj P.toPermCat A a₀) (R T : RigidSubset A a₀) (h : Disj R T) : IsIso (b.cmp R T h) :=
  b.isIso_cmp R T h

lemma cmp_inv_facts (b : MayObj P.toPermCat A a₀) (R T : RigidSubset A a₀) (h : Disj R T) :
    ∃ (h₁ : P.tgt (b.cmpVal R T h) = P.src ((inv (b.cmp R T h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
      (h₂ : P.tgt ((inv (b.cmp R T h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.src (b.cmpVal R T h)),
      P.comp _ _ h₁ = P.ident (P.src (b.cmpVal R T h)) ∧ P.comp _ _ h₂ = P.ident (P.tgt (b.cmpVal R T h)) := by
  refine ⟨(ArrowCat.Hom.tgt_eq _).trans (ArrowCat.Hom.src_eq _).symm,
    (ArrowCat.Hom.tgt_eq _).trans (ArrowCat.Hom.src_eq _).symm, ?_, ?_⟩
  · exact (MayObj.hom_inv_val (P := P.toPermCat) (b.cmp R T h) _).trans
      (congrArg P.ident (ArrowCat.Hom.src_eq _).symm)
  · have := congrArg (fun k => ((k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (IsIso.inv_hom_id (b.cmp R T h))
    exact this.trans (congrArg P.ident (ArrowCat.Hom.tgt_eq _).symm)

lemma inv_grade (a : FwdOb P I) (p : DisjPair A a₀) :
    P.morGrade ((inv (a.1.cmp p.1.1 p.1.2 p.2) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I (p.1.1 ⊔ p.1.2) := by
  obtain ⟨h₁, -, -, -⟩ := cmp_inv_facts a.1 p.1.1 p.1.2 p.2
  exact (P.grade_src _).symm.trans ((congrArg P.grade h₁.symm).trans ((P.grade_tgt _).trans (cmp_grade a p)))

/-- The label of the inverse comparison. -/
noncomputable def invLabel (a : FwdOb P I) (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) :=
  P.labelAt _ (inv_grade a p)

lemma cmpLabel_mul_invLabel (a : FwdOb P I) (p : DisjPair A a₀) :
    cmpLabel a p * invLabel a p = 1 ∧ invLabel a p * cmpLabel a p = 1 := by
  obtain ⟨h₁, h₂, e₁, e₂⟩ := cmp_inv_facts a.1 p.1.1 p.1.2 p.2
  exact P.labelAt_mul_inv _ _ h₁ h₂ e₁ e₂ (cmp_grade a p) (inv_grade a p)

/-- The comparison label as an inverse pair in `U^±(M_{μ_I(R ∪ T)})`. -/
noncomputable def pairUnit (a : FwdOb P I) (p : DisjPair A a₀) : UnitsP (P.M (mu I (p.1.1 ⊔ p.1.2))) :=
  show (P.M _)ˣ from ⟨cmpLabel a p, invLabel a p, (cmpLabel_mul_invLabel a p).1, (cmpLabel_mul_invLabel a p).2⟩

variable (P I) in
/-- **Objects of `𝓜_I^±(A)`**: the same coherent records, retaining every inverse label. -/
def EnrOb : Type u := FwdOb P I

/-- The enriched coordinates: forward coordinates and the inverse pairs of comparison labels. -/
noncomputable def enrRec (a : EnrOb P I) : FwdRec P I × (∀ p : DisjPair A a₀, UnitsP (P.M (mu I (p.1.1 ⊔ p.1.2)))) :=
  (fwdRec (show FwdOb P I from a), pairUnit (show FwdOb P I from a))

noncomputable instance : TopologicalSpace (EnrOb P I) :=
  @compactlyGenerated.{u} (EnrOb P I) (induced enrRec inferInstance)

instance : UCompactlyGeneratedSpace.{u} (EnrOb P I) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (EnrOb P I) (induced enrRec inferInstance)

variable (P I) in
/-- Enriched total arrows: enriched endpoints and the same (possibly noninvertible) components. -/
def EnrMor : Type u := FwdMor P I

/-- The enriched total arrow record. -/
def enrArrRec (f : EnrMor P I) : EnrOb P I × EnrOb P I × (∀ T : RigidSubset A a₀, P.M (mu I T)) :=
  (show FwdOb P I from (show FwdMor P I from f).srcOb, show FwdOb P I from (show FwdMor P I from f).tgtOb,
    (show FwdMor P I from f).compLabel)

noncomputable instance : TopologicalSpace (EnrMor P I) :=
  @compactlyGenerated.{u} (EnrMor P I) (induced enrArrRec inferInstance)

instance : UCompactlyGeneratedSpace.{u} (EnrMor P I) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (EnrMor P I) (induced enrArrRec inferInstance)

/-- **The forgetful map** `W : 𝓜_I^±(A) → 𝓜_I(A)` on objects (no topology identification). -/
def W (a : EnrOb P I) : FwdOb P I := a

/-- `W` on total arrows. -/
def WMor (f : EnrMor P I) : FwdMor P I := f

/-- The enriched coordinates refine the forward ones: `W` is continuous. -/
theorem continuous_W : Continuous (W (P := P) (I := I)) := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (EnrOb P I) (FwdOb P I) _
    (induced fwdRec inferInstance) _ W).1 ?_
  rw [continuous_induced_rng]
  have h : Continuous (enrRec (P := P) (I := I)) :=
    @Continuous.comp (EnrOb P I) (EnrOb P I) _ _ (induced enrRec inferInstance) _ _ _ continuous_induced_dom
      (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (EnrOb P I) (induced enrRec inferInstance))
  exact continuous_fst.comp h

/-! ### Pointed inverse images -/

section Reindex

variable [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B)

omit [DecidableEq A] in
/-- `μ_I(d^* S) = μ_{d_* I}(S)`. -/
lemma mu_pullback [DecidableEq A] (I : NatGrade A a₀) (S : RigidSubset B b₀) :
    mu I (pullback (a₀ := a₀) d b₀ S) = mu (NatGrade.push d b₀ I) S := by
  classical
  set F := Finset.univ.filter (fun a => d a ∈ S.carrier ∧ d a ≠ b₀) with hF
  have hL : mu I (pullback (a₀ := a₀) d b₀ S) = ∑ t ∈ F, I t := by
    change ∑ t ∈ insert a₀ F, I t = _
    by_cases h : a₀ ∈ F
    · rw [Finset.insert_eq_of_mem h]
    · rw [Finset.sum_insert h, I.base, zero_add]
  rw [hL]
  change _ = ∑ s ∈ S.carrier, NatGrade.push d b₀ I s
  have hR : ∑ s ∈ S.carrier, NatGrade.push d b₀ I s =
      ∑ s ∈ S.carrier.filter (· ≠ b₀), ∑ a ∈ F.filter (fun a => d a = s), I a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases hb : s = b₀
    · subst hb; simp
    · rw [ite_eq_left hb, NatGrade.push_apply_of_ne _ _ hb]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨⟨h ▸ hs, h ▸ hb⟩, h⟩
      · exact fun h => h.2
  rw [hR, Finset.sum_fiberwise_of_maps_to]
  intro a ha
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact Finset.mem_filter.2 ha

/-- **Pointed inverse images on objects** (the original formulas `(d a)_S = a_{d^* S}`). -/
def reindexOb (a : FwdOb P I) : FwdOb P (NatGrade.push d b₀ I) :=
  ⟨MayObj.reindexObj d b₀ a.1, fun S => (a.2 _).trans (mu_pullback d b₀ I S)⟩

/-- **Pointed inverse images on total arrows.** -/
def reindexMor (f : FwdMor P I) : FwdMor P (NatGrade.push d b₀ I) :=
  ⟨MayArr.reindex d b₀ f.1, fun S => (f.2.1 _).trans (mu_pullback d b₀ I S),
    fun S => (f.2.2 _).trans (mu_pullback d b₀ I S)⟩

end Reindex

/-! ### Resets and fixed-record subcategories -/

variable (I) in
/-- `ε_{I,S}(T) ⇔ ∃ t ∈ T \ S, I(t) > 0`. -/
def eps (S T : RigidSubset A a₀) : Prop := ∃ t ∈ T.carrier, t ∉ S.carrier ∧ 0 < I t

open Classical in
/-- **The proposed reset** on forward records: `a_T` becomes the grade basepoint when
`ε_{I,S}(T)`, otherwise is kept; every comparison label is kept. -/
noncomputable def resetRec (S : RigidSubset A a₀) (r : FwdRec P I) : FwdRec P I :=
  (fun T => if eps I S T then P.pt (mu I T) else r.1 T, r.2)

variable (P I) in
/-- Raw total arrow records: both endpoint records and the component labels. -/
abbrev ArrRec : Type u := FwdRec P I × FwdRec P I × (∀ T : RigidSubset A a₀, P.M (mu I T))

/-- The raw record of a total arrow. -/
def arrRaw (f : FwdMor P I) : ArrRec P I := (fwdRec f.srcOb, fwdRec f.tgtOb, f.compLabel)

/-- The reset on total arrow records: both endpoints are reset, every component label is kept. -/
noncomputable def resetArr (S : RigidSubset A a₀) (x : ArrRec P I) : ArrRec P I :=
  (resetRec S x.1, resetRec S x.2.1, x.2.2)

variable (P I) in
/-- **Objects of `𝓜_I^S(A)`**: the records fixed by the reset. -/
abbrev FixOb (S : RigidSubset A a₀) : Type u := {a : FwdOb P I // resetRec S (fwdRec a) = fwdRec a}

variable (P I) in
/-- Total arrows of `𝓜_I^S(A)`: the arrow records fixed by the reset. -/
abbrev FixMor (S : RigidSubset A a₀) : Type u := {f : FwdMor P I // resetArr S (arrRaw f) = arrRaw f}

lemma fixMor_iff (S : RigidSubset A a₀) (f : FwdMor P I) :
    resetArr S (arrRaw f) = arrRaw f ↔
      resetRec S (fwdRec f.srcOb) = fwdRec f.srcOb ∧ resetRec S (fwdRec f.tgtOb) = fwdRec f.tgtOb := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun x : ArrRec P I => x.2.1) h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ (Prod.ext h₂ rfl)

variable (P I) in
/-- Objects of `𝓜_I^{±,S}(A)`: enriched records fixed by the reset (which keeps every inverse
coordinate). -/
abbrev EnrFixOb (S : RigidSubset A a₀) : Type u := {a : EnrOb P I // resetRec S (fwdRec (W a)) = fwdRec (W a)}

variable (P I) in
/-- Total arrows of `𝓜_I^{±,S}(A)`. -/
abbrev EnrFixMor (S : RigidSubset A a₀) : Type u := {f : EnrMor P I // resetArr S (arrRaw (WMor f)) = arrRaw (WMor f)}

/-! ### Later coordinates -/

variable (P I) in
/-- `M^I = ∏_{a ≠ 0} M_{I(a)}`. -/
abbrev MI : Type u := KPi fun a : {a : A // a ≠ a₀} => P.M (I a)

variable (P I) in
/-- `H_I^± = ∏_{T pointed, |T \ 0| ≥ 2} U^±(M_{μ_I(T)})`. -/
abbrev HI : Type u := KPi fun T : {T : RigidSubset A a₀ // 2 ≤ T.deg} => UnitsP (P.M (mu I T.1))

/-! ### Assembled -/

end InversePair

end StableAdams.SectionedFibrationClassification
