module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.InternalCategory
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Coordinates on the inverse-pair May model

For continuous fixed-smash action data, a coherent record of grade `I` is equivalently its
singleton points `v_t ∈ V_{I(t)}` together with the units `h_T = γ_T⁻¹ ∈ M_{μ_I(T)}ˣ` (`|T∖0| ≥ 2`),
`γ_T` the iterated forward comparison into the ordered tensor of singletons; a total arrow out of
it is its singleton labels `g_t` and the higher increments `k_T = h_T⁻¹ h'_T`, with target
`(v g, h k)`. In the enriched topology these coordinates are continuous in both directions.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset Shuffle PermCat KBar

namespace FixedSmashData

variable (P : FixedSmashData.{u})

/-! ### Invertible arrows and units -/

lemma obEquiv_tgt' (m : P.Mor) {i : ℕ} {x : P.V i} {a : P.M i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩) :
    P.obEquiv (P.tgt m) = ⟨i, P.act i x a⟩ := by rw [P.tgt_eq, hm]

/-- **Invertible arrows are exactly the arrows with unit labels.** -/
theorem isInvVal_iff_isUnit (m : P.Mor) {i : ℕ} {x : P.V i} {a : P.M i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩) :
    IsInvVal (P := P.toPermCat) m ↔ IsUnit a := by
  constructor
  · rintro ⟨m', h₁, h₂, e₁, e₂⟩
    obtain ⟨i', x', a', hm'⟩ := P.exists_coords m'
    have hst : (⟨i, P.act i x a⟩ : Σ j, P.V j) = ⟨i', x'⟩ := by
      rw [← P.obEquiv_tgt' m hm, ← P.obEquiv_src' m' hm', h₁]
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hst
    obtain rfl := eq_of_heq hx
    have c₁ := P.morEquiv_comp' m m' h₁ hm hm'
    rw [e₁, P.morEquiv_ident' _ (P.obEquiv_src' m hm)] at c₁
    have c₂ := P.morEquiv_comp' m' m h₂ hm' hm
    rw [e₂, P.morEquiv_ident' _ (P.obEquiv_tgt' m hm)] at c₂
    have d₁ := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 c₁).2)
    have d₂ := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 c₂).2)
    exact ⟨⟨a, a', d₁.symm, d₂.symm⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hl : P.labelAt m (congrArg Sigma.fst hm) = u := (P.labelAt_eq m hm _).trans hu.symm
    exact P.isInvVal_of_labelAt m (congrArg Sigma.fst hm) (↑u⁻¹ : P.M i)
      (by rw [hl]; exact Units.mul_inv u) (by rw [hl]; exact Units.inv_mul u)

lemma morGrade_eq_of_tgt {m : P.Mor} {k : ℕ} {w : P.V k} (h : P.obEquiv (P.tgt m) = ⟨k, w⟩) :
    P.morGrade m = k := (P.grade_tgt m).symm.trans (congrArg Sigma.fst h)

lemma isUnit_labelAt {m : P.Mor} {k : ℕ} {w : P.V k}
    (h : P.obEquiv (P.tgt m) = ⟨k, w⟩) (hm : IsInvVal (P := P.toPermCat) m) :
    IsUnit (P.labelAt m (P.morGrade_eq_of_tgt h)) := by
  obtain ⟨i, x, a, hc⟩ := P.exists_coords m
  have h' := (P.obEquiv_tgt' m hc).symm.trans h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h'
  rw [P.labelAt_eq m hc]
  exact (P.isInvVal_iff_isUnit m hc).1 hm

/-- The invertible arrow `(w h, h⁻¹) : w h → w` of a unit `h`. -/
def invFunAux (k : ℕ) (w : P.V k) (u : (P.M k)ˣ) :
    {m : P.Mor // P.obEquiv (P.tgt m) = ⟨k, w⟩ ∧ IsInvVal (P := P.toPermCat) m} :=
  ⟨P.mkMor k (P.act k w u) (↑u⁻¹ : P.M k),
    by rw [P.obEquiv_tgt' _ (P.morEquiv_mkMor _ _ _), ← P.act_mul, Units.mul_inv, P.act_one],
    (P.isInvVal_iff_isUnit _ (P.morEquiv_mkMor _ _ _)).2 (Units.isUnit _)⟩

/-- **Invertible arrows into a fixed object of grade `k` are the units of `M_k`**, via the
inverse `h = g⁻¹` of the label. -/
noncomputable def invArrowsEquiv (k : ℕ) (w : P.V k) :
    {m : P.Mor // P.obEquiv (P.tgt m) = ⟨k, w⟩ ∧ IsInvVal (P := P.toPermCat) m} ≃ (P.M k)ˣ where
  toFun m := (P.isUnit_labelAt m.2.1 m.2.2).unit⁻¹
  invFun u := P.invFunAux k w u
  left_inv m := by
    obtain ⟨m, h, hm⟩ := m
    obtain ⟨i, x, a, hc⟩ := P.exists_coords m
    have h' := (P.obEquiv_tgt' m hc).symm.trans h
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 h'
    obtain rfl := eq_of_heq hx
    have hu : ((P.isUnit_labelAt h hm).unit : P.M i) = a := by
      rw [IsUnit.unit_spec, P.labelAt_eq m hc]
    refine Subtype.ext (P.morEquiv.injective ?_)
    change P.morEquiv (P.mkMor i (P.act i (P.act i x a) ↑(P.isUnit_labelAt h hm).unit⁻¹)
      ↑(P.isUnit_labelAt h hm).unit⁻¹⁻¹) = _
    generalize (P.isUnit_labelAt h hm).unit = u at hu ⊢
    subst hu
    rw [P.morEquiv_mkMor, hc, inv_inv, ← P.act_mul, Units.mul_inv, P.act_one]
  right_inv u := by
    have hv : ((P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit : P.M k) =
        ↑u⁻¹ := by
      rw [IsUnit.unit_spec]; exact P.labelAt_eq _ (P.morEquiv_mkMor _ _ _) _
    change (P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit⁻¹ = u
    rw [show (P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit = u⁻¹ from
      Units.ext hv, inv_inv]

lemma grade_unit : P.grade P.unit = 0 := congrArg Sigma.fst P.unit_eq

lemma grade_tensorFam {ι : Type*} (x : ι → P.Obj) :
    ∀ l : List ι, P.grade (Shuffle.tensorFam x l) = (l.map fun t => P.grade (x t)).sum
  | [] => P.grade_unit
  | k :: l => by
    change P.grade (P.tensorOb (x k) (Shuffle.tensorFam x l)) = _
    rw [P.grade_tensorOb, grade_tensorFam x l, List.map_cons, List.sum_cons]

/-- Invertible arrows into `w` are the units of `M_{|w|}`. -/
noncomputable def invArrowsToEquiv (w : P.Ob) :
    {m : P.Mor // P.tgt m = w ∧ IsInvVal (P := P.toPermCat) m} ≃ (P.M (P.grade w))ˣ :=
  (Equiv.subtypeEquivRight fun _ => and_congr_left' P.obEquiv.injective.eq_iff.symm).trans
    (P.invArrowsEquiv (P.grade w) (P.obEquiv w).2)

/-- Objects of a fixed grade are its points. -/
noncomputable def gradeFiberEquiv (k : ℕ) : {x : P.Ob // P.grade x = k} ≃ P.V k where
  toFun x := P.ptAt x.1 x.2
  invFun v := ⟨P.obEquiv.symm ⟨k, v⟩, congrArg Sigma.fst (P.obEquiv.apply_symm_apply _)⟩
  left_inv x := Subtype.ext (P.obEquiv.injective ((P.obEquiv.apply_symm_apply _).trans
    (P.obEquiv_eq_ptAt x.1 x.2).symm))
  right_inv v := InversePair.ptAt_of_obEquiv (P.obEquiv.apply_symm_apply _) _

end FixedSmashData

namespace InversePair

open FixedSmashData

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} {I : NatGrade A a₀}

/-! ### Setwise coordinates on objects -/

/-- Pointed subsets with at least two non-basepoints. -/
abbrev Higher (A : Type) [DecidableEq A] (a₀ : A) : Type := {T : RigidSubset A a₀ // 2 ≤ T.deg}

variable (P I) in
/-- **Coordinates of objects**: singleton points `v_t ∈ V_{I(t)}` and higher units
`h_T ∈ M_{μ_I(T)}ˣ`. -/
abbrev ObCoord : Type u := (∀ t : {t : A // t ≠ a₀}, P.V (I t)) × (∀ T : Higher A a₀, (P.M (mu I T.1))ˣ)

lemma mu_ordList (T : RigidSubset A a₀) :
    mu I T = ((ordList T).map fun t : {t : A // t ≠ a₀} => I (t : A)).sum := by
  rw [← List.sum_toFinset _ (ordList_nodup T), ordList, Finset.sort_toFinset,
    Finset.sum_subtype_eq_sum_filter (f := fun t : A => I t)]
  refine (Finset.sum_filter_of_ne (f := fun t => I t) (p := fun t : A => t ≠ a₀) fun t _ ht h0 => ht ?_).symm
  rw [h0]; exact I.base

lemma grade_sectionObj_eq {x : {t : A // t ≠ a₀} → P.Obj} (hx : ∀ t, P.grade (x t) = I t) (T : RigidSubset A a₀) :
    P.grade ((sectionObj (P := P.toPermCat) x).ob T) = mu I T := by
  change P.grade (tensorFam x (ordList T)) = _
  rw [P.grade_tensorFam, mu_ordList]
  exact congrArg List.sum (List.map_congr_left fun t _ => hx t)

omit [LinearOrder A] in
lemma mu_single' (s : {s : A // s ≠ a₀}) : mu I (single s) = I s := mu_single s

/-- Grade-`I` records are exactly the May objects whose singletons have grades `I`. -/
lemma gradeI_iff (a : MayObj P.toPermCat A a₀) :
    GradeI P I a ↔ ∀ t, P.grade (((mayObjCoordEquiv a : MayCoord P.toPermCat A a₀)).1.1 t) = I t := by
  constructor
  · intro h t
    exact (h (single t)).trans (mu_single' t)
  · intro h T
    have hs := ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
    have ht := ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
    rw [← hs, P.grade_src, ← P.grade_tgt, ht]
    exact grade_sectionObj_eq h T

variable (P I) in
/-- Coordinates of May objects with singletons of grades `I`. -/
abbrev GradedCoord : Type u := {c : MayCoord P.toPermCat A a₀ // ∀ t, P.grade (c.1.1 t) = I t}

variable (P I) in
/-- `𝓜_I(A)` objects as graded coordinate data. -/
noncomputable def fwdObCoordEquiv : FwdOb P I ≃ GradedCoord P I :=
  mayObjCoordEquiv.subtypeEquiv gradeI_iff

variable (P I) in
/-- Splitting graded coordinate data into graded singletons and higher invertible arrows. -/
def gradedCoordSplit : GradedCoord P I ≃
    Σ x : {x : {t : A // t ≠ a₀} → P.Ob // ∀ t, P.grade (x t) = I t}, ∀ T : Higher A a₀,
      {m : P.Mor // P.tgt m = (sectionObj (P := P.toPermCat) x.1).ob T.1 ∧ IsInvVal (P := P.toPermCat) m} where
  toFun c := ⟨⟨c.1.1.1, c.2⟩, fun T => ⟨c.1.1.2 T, c.1.2 T⟩⟩
  invFun p := ⟨⟨(p.1.1, fun T => (p.2 T).1), fun T => (p.2 T).2⟩, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (P I) in
/-- Graded singleton families are their points. -/
noncomputable def singEquiv :
    {x : {t : A // t ≠ a₀} → P.Ob // ∀ t, P.grade (x t) = I t} ≃ ∀ t : {t : A // t ≠ a₀}, P.V (I t) :=
  (Equiv.subtypePiEquivPi (p := fun (t : {t : A // t ≠ a₀}) (x : P.Ob) => P.grade x = I (t : A))).trans
    (Equiv.piCongrRight fun t : {t : A // t ≠ a₀} => P.gradeFiberEquiv (I (t : A)))

/-- The higher comparisons of a graded singleton family are its higher units. -/
noncomputable def higherEquiv (x : {x : {t : A // t ≠ a₀} → P.Ob // ∀ t, P.grade (x t) = I t}) :
    (∀ T : Higher A a₀, {m : P.Mor // P.tgt m = (sectionObj (P := P.toPermCat) x.1).ob T.1 ∧
      IsInvVal (P := P.toPermCat) m}) ≃ ∀ T : Higher A a₀, (P.M (mu I T.1))ˣ :=
  Equiv.piCongrRight fun T => (P.invArrowsToEquiv _).trans
    (Equiv.cast (congrArg (fun k => (P.M k)ˣ) (grade_sectionObj_eq x.2 T.1)))

variable (P I) in
/-- **The setwise coordinates of `𝓜_I(A)`**: `a ↦ (v, h)` with `v_t = a_{{0,t}}` and `h_T = γ_T⁻¹`. -/
noncomputable def obCoordEquiv : FwdOb P I ≃ ObCoord P I :=
  (fwdObCoordEquiv P I).trans ((gradedCoordSplit P I).trans ((Equiv.sigmaCongrRight higherEquiv).trans
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr (singEquiv P I) (Equiv.refl _)))))

lemma obCoordEquiv_fst (a : FwdOb P I) (t : {t : A // t ≠ a₀}) :
    (obCoordEquiv P I a).1 t = P.ptAt (a.1.ob (single t)) ((a.2 _).trans (mu_single' t)) := rfl

/-- The higher coordinate `h_T = γ_T⁻¹`. -/
noncomputable def hcoord (a : FwdOb P I) (T : Higher A a₀) : (P.M (mu I T.1))ˣ := (obCoordEquiv P I a).2 T

/-- The singleton points. -/
noncomputable def vcoord (a : FwdOb P I) : ∀ t : {t : A // t ≠ a₀}, P.V (I t) := (obCoordEquiv P I a).1

/-! ### Setwise coordinates on arrows -/

variable (P I) in
/-- Label coordinates: singleton labels `g_t ∈ M_{I(t)}` and higher increments `k_T`. -/
abbrev LabCoord : Type u := (∀ t : {t : A // t ≠ a₀}, P.M (I t)) × (∀ T : Higher A a₀, (P.M (mu I T.1))ˣ)

lemma FwdMor.single_grade (f : FwdMor P I) (t : {t : A // t ≠ a₀}) : P.morGrade (f.1.cv (single t)) = I t :=
  (f.comp_grade _).trans (mu_single' t)

/-- **The label coordinates of a total arrow**: `g_t` and `k_T = h_T⁻¹ h'_T`. -/
noncomputable def outCoord (f : FwdMor P I) : LabCoord P I :=
  (fun t => P.labelAt (f.1.cv (single t)) (f.single_grade t), fun T => (hcoord f.srcOb T)⁻¹ * hcoord f.tgtOb T)

/-- Total arrows are their source coordinates and label coordinates. -/
noncomputable def morCoord (f : FwdMor P I) : ObCoord P I × LabCoord P I := (obCoordEquiv P I f.srcOb, outCoord f)

/-- The target singleton point is the source point acted on by the label: `y_t = v_t g_t`. -/
lemma vcoord_tgt (f : FwdMor P I) (t : {t : A // t ≠ a₀}) :
    vcoord f.tgtOb t = P.act _ (vcoord f.srcOb t) ((outCoord f).1 t) := by
  have hs := P.obEquiv_eq_ptAt (f.1.src.ob (single t)) ((f.2.1 _).trans (mu_single' t))
  obtain ⟨i, x, l, hc⟩ := P.exists_coords (f.1.cv (single t))
  have hsrc := (P.obEquiv_src' _ hc).symm.trans ((congrArg P.obEquiv (MayArr.src_cv f.1 (single t))).trans hs)
  obtain ⟨hi, hx⟩ := Sigma.mk.inj_iff.1 hsrc
  subst hi
  have hx' := eq_of_heq hx
  have htgt := (congrArg P.obEquiv (MayArr.tgt_cv f.1 (single t))).symm.trans (P.obEquiv_tgt' _ hc)
  change P.ptAt (f.1.tgt.ob (single t)) _ = P.act _ (P.ptAt (f.1.src.ob (single t)) _)
    (P.labelAt (f.1.cv (single t)) _)
  refine (ptAt_of_obEquiv htgt _).trans ?_
  rw [P.labelAt_eq _ hc, ← hx']

/-- Higher coordinates of the target: `h'_T = h_T k_T`. -/
lemma hcoord_tgt (f : FwdMor P I) (T : Higher A a₀) : hcoord f.tgtOb T = hcoord f.srcOb T * (outCoord f).2 T := by
  change _ = hcoord f.srcOb T * ((hcoord f.srcOb T)⁻¹ * hcoord f.tgtOb T)
  rw [mul_inv_cancel_left]

lemma obEquiv_single (a : FwdOb P I) (t : {t : A // t ≠ a₀}) :
    P.obEquiv (a.1.ob (single t)) = ⟨I t, vcoord a t⟩ :=
  P.obEquiv_eq_ptAt _ _

lemma vcoord_symm (c : ObCoord P I) : vcoord ((obCoordEquiv P I).symm c) = c.1 :=
  congrArg Prod.fst ((obCoordEquiv P I).apply_symm_apply c)

lemma hcoord_symm (c : ObCoord P I) : hcoord ((obCoordEquiv P I).symm c) = c.2 :=
  congrArg Prod.snd ((obCoordEquiv P I).apply_symm_apply c)

lemma eq_of_coords {a b : FwdOb P I} (hv : vcoord a = vcoord b) (hh : hcoord a = hcoord b) : a = b :=
  (obCoordEquiv P I).injective (Prod.ext hv hh)

/-- **A total arrow is determined by its source and label coordinates.** -/
theorem morCoord_injective : Function.Injective (morCoord (P := P) (I := I)) := by
  intro f f' h
  have hs : f.srcOb = f'.srcOb := (obCoordEquiv P I).injective (congrArg Prod.fst h)
  have hl := congrArg Prod.snd h
  have hcv : ∀ t, f.1.cv (single t) = f'.1.cv (single t) := fun t =>
    P.mor_ext (by rw [MayArr.src_cv, MayArr.src_cv]; exact congrArg (fun a : FwdOb P I => a.1.ob (single t)) hs)
      (f.single_grade t) (f'.single_grade t) (congrFun (congrArg Prod.fst hl) t)
  have ht : f.tgtOb = f'.tgtOb := by
    refine eq_of_coords (funext fun t => ?_) (funext fun T => ?_)
    · rw [vcoord_tgt, vcoord_tgt, hs]
      exact congrArg (P.act _ _) (congrFun (congrArg Prod.fst hl) t)
    · rw [hcoord_tgt, hcoord_tgt, hs]
      exact congrArg (hcoord f'.srcOb T * ·) (congrFun (congrArg Prod.snd hl) T)
  obtain ⟨⟨s, t, α⟩, hf⟩ := f
  obtain ⟨⟨s', t', α'⟩, hf'⟩ := f'
  have hs' : s = s' := congrArg Subtype.val hs
  have ht' : t = t' := congrArg Subtype.val ht
  subst hs' ht'
  refine Subtype.ext (congrArg (MayArr.mk _ _)
    ((mayEquivalence P.toPermCat A a₀).fullyFaithfulFunctor.map_injective (funext fun x => ArrowCat.hom_ext (hcv x))))

/-- The acted singleton points `v g`. -/
def actV (v : ∀ t : {t : A // t ≠ a₀}, P.V (I t)) (g : ∀ t : {t : A // t ≠ a₀}, P.M (I t)) :
    ∀ t : {t : A // t ≠ a₀}, P.V (I t) := fun t => P.act _ (v t) (g t)

/-- **Every source and label coordinate occurs**, with target `(v g, h k)`. -/
theorem morCoord_surjective : Function.Surjective (morCoord (P := P) (I := I)) := by
  rintro ⟨⟨v, h⟩, ⟨g, k⟩⟩
  let a := (obCoordEquiv P I).symm (v, h)
  let b := (obCoordEquiv P I).symm (actV v g, fun T => h T * k T)
  have hav : vcoord a = v := vcoord_symm _
  have hbv : vcoord b = actV v g := vcoord_symm _
  let m : ∀ t : {t : A // t ≠ a₀}, P.Mor := fun t => P.mkMor (I t) (v t) (g t)
  have hm : ∀ t, P.morEquiv (m t) = ⟨I t, show KSpace (P.V _ × P.M _) from (v t, g t)⟩ :=
    fun t => P.morEquiv_mkMor _ _ _
  have hsrc : ∀ t, P.src (m t) = a.1.ob (single t) := fun t =>
    P.obEquiv.injective ((P.obEquiv_src' _ (hm t)).trans (by rw [obEquiv_single, hav]))
  have htgt : ∀ t, P.tgt (m t) = b.1.ob (single t) := fun t =>
    P.obEquiv.injective ((P.obEquiv_tgt' _ (hm t)).trans (by rw [obEquiv_single, hbv]; rfl))
  let φ : (restriction P.toPermCat A a₀).obj a.1 ⟶ (restriction P.toPermCat A a₀).obj b.1 :=
    fun t => ⟨m t, hsrc t, htgt t⟩
  let α := (mayEquivalence P.toPermCat A a₀).fullyFaithfulFunctor.preimage φ
  have hα : (restriction P.toPermCat A a₀).map α = φ :=
    (mayEquivalence P.toPermCat A a₀).fullyFaithfulFunctor.map_preimage φ
  let f : FwdMor P I := ⟨⟨a.1, b.1, α⟩, a.2, b.2⟩
  refine ⟨f, Prod.ext ((obCoordEquiv P I).apply_symm_apply _) (Prod.ext (funext fun t => ?_) (funext fun T => ?_))⟩
  · have hv : f.1.cv (single t) = m t :=
      congrArg (fun ψ => ((ψ t : _ ⟶ _) : ArrowCat.Hom _ _ _).val) hα
    change P.labelAt (f.1.cv (single t)) _ = g t
    rw [P.labelAt_congr hv _ (congrArg Sigma.fst (hm t))]
    exact P.labelAt_eq _ (hm t) _
  · change (hcoord a T)⁻¹ * hcoord b T = k T
    rw [hcoord_symm, hcoord_symm]
    exact inv_mul_cancel_left _ _

variable (P I) in
/-- **The setwise coordinates of total arrows**: `f ↦ ((v, h), (g, k))`. -/
noncomputable def morCoordEquiv : FwdMor P I ≃ ObCoord P I × LabCoord P I :=
  Equiv.ofBijective _ ⟨morCoord_injective, morCoord_surjective⟩

/-! ### Labels of the iterated comparisons -/

omit [LinearOrder A] in
lemma mu_sup_disj {R T : RigidSubset A a₀} (h : Disj R T) : mu I (R ⊔ T) = mu I R + mu I T := by
  have h1 := Finset.sum_union_inter (s₁ := R.carrier) (s₂ := T.carrier) (f := fun t : A => (I : A → ℕ) t)
  rw [show R.carrier ∩ T.carrier = {a₀} from h, Finset.sum_singleton] at h1
  have hb : (I : A → ℕ) a₀ = 0 := I.base
  change ∑ t ∈ R.carrier ∪ T.carrier, (I : A → ℕ) t = ∑ t ∈ R.carrier, (I : A → ℕ) t + ∑ t ∈ T.carrier, (I : A → ℕ) t
  omega

/-- Transport of labels along an equality of grades. -/
def mcast {i j : ℕ} (e : i = j) (g : P.M i) : P.M j := e ▸ g

omit [DecidableEq A] [LinearOrder A] in
lemma mcast_mul {i j : ℕ} (e : i = j) (g g' : P.M i) : mcast e (g * g') = mcast e g * mcast e g' := by
  subst e; rfl

omit [DecidableEq A] [LinearOrder A] in
lemma mcast_one {i j : ℕ} (e : i = j) : mcast (P := P) e 1 = 1 := by subst e; rfl

omit [DecidableEq A] [LinearOrder A] in
lemma mcast_trans {i j k : ℕ} (e : i = j) (e' : j = k) (g : P.M i) : mcast e' (mcast e g) = mcast (e.trans e') g := by
  subst e e'; rfl

omit [DecidableEq A] [LinearOrder A] in
lemma labelAt_mcast (m : P.Mor) {k k' : ℕ} (e : P.morGrade m = k) (h : k = k') (e' : P.morGrade m = k') :
    P.labelAt m e' = mcast h (P.labelAt m e) := by subst h; rfl

omit [DecidableEq A] [LinearOrder A] in
lemma continuous_mcast {i j : ℕ} (e : i = j) : Continuous (mcast (P := P) e) := by
  subst e; exact continuous_id

omit [LinearOrder A] in
lemma mu_cons (s : {s : A // s ≠ a₀}) (l : List {s : A // s ≠ a₀}) (h : (s :: l).Nodup) :
    I s + mu I (ofList l) = mu I (single s ⊔ ofList l) :=
  (congrArg (· + _) (mu_single' s).symm).trans (mu_sup_disj (disj_single_ofList (List.nodup_cons.1 h).1)).symm

omit [LinearOrder A] in
lemma mu_cons' (s : {s : A // s ≠ a₀}) (l : List {s : A // s ≠ a₀}) :
    mu I (single s ⊔ ofList l) = mu I (ofList (s :: l)) := congrArg (mu I) (ofList_cons s l).symm

/-- The pair `({0, s}, {0} ∪ l)` of the first comparison of an iterated comparison. -/
abbrev consPair (s : {s : A // s ≠ a₀}) (l : List {s : A // s ≠ a₀}) (h : (s :: l).Nodup) : DisjPair A a₀ :=
  ⟨(single s, ofList l), disj_single_ofList (List.nodup_cons.1 h).1⟩

/-- **The label of the iterated comparison** `γ_l`. -/
noncomputable def Lab (a : FwdOb P I) : ∀ l : List {s : A // s ≠ a₀}, l.Nodup → P.M (mu I (ofList l))
  | [], _ => 1
  | s :: l, h => mcast (mu_cons' s l) (cmpLabel a (consPair s l h) *
      mcast (mu_cons s l h) (P.tM (I s) (mu I (ofList l)) 1 (Lab a l (List.nodup_cons.1 h).2)))

/-- **The label of the inverse of the iterated comparison**, from the stored inverse labels. -/
noncomputable def InvLab (a : FwdOb P I) : ∀ l : List {s : A // s ≠ a₀}, l.Nodup → P.M (mu I (ofList l))
  | [], _ => 1
  | s :: l, h => mcast (mu_cons' s l) (mcast (mu_cons s l h)
      (P.tM (I s) (mu I (ofList l)) 1 (InvLab a l (List.nodup_cons.1 h).2)) * invLabel a (consPair s l h))

omit [LinearOrder A] in
theorem Lab_mul_InvLab (a : FwdOb P I) : ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
    Lab a l h * InvLab a l h = 1 ∧ InvLab a l h * Lab a l h = 1
  | [], _ => ⟨mul_one 1, mul_one 1⟩
  | s :: l, h => by
    obtain ⟨ih₁, ih₂⟩ := Lab_mul_InvLab a l (List.nodup_cons.1 h).2
    obtain ⟨c₁, c₂⟩ := cmpLabel_mul_invLabel a (consPair s l h)
    simp only [Lab, InvLab, ← mcast_mul]
    constructor
    · rw [mul_assoc, ← mul_assoc (mcast _ _), ← mcast_mul, ← P.tM_mul, mul_one, ih₁, P.tM_one, mcast_one,
        one_mul, c₁, mcast_one]
    · rw [mul_assoc, ← mul_assoc (invLabel _ _), c₂, one_mul, ← mcast_mul, ← P.tM_mul, mul_one, ih₂,
        P.tM_one, mcast_one, mcast_one]

omit [LinearOrder A] in
lemma itVal_grade (a : FwdOb P I) (l : List {s : A // s ≠ a₀}) (h : l.Nodup) :
    P.morGrade (itVal a.1 l h) = mu I (ofList l) :=
  (P.grade_src _).symm.trans ((congrArg P.grade (src_itVal a.1 l h)).trans (a.2 _))

omit [LinearOrder A] in
/-- **`Lab` is the label of the iterated comparison.** -/
theorem Lab_eq (a : FwdOb P I) : ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
    Lab a l h = P.labelAt (itVal a.1 l h) (itVal_grade a l h)
  | [], h => by
    rw [P.labelAt_congr (itVal_nil a.1 h) _ ((P.morGrade_ident _).trans ((a.2 _)))]
    exact (P.labelAt_ident _ _).symm
  | s :: l, h => by
    have hv := itVal_cons a.1 s l h
    have e₀ : P.morGrade (itVal a.1 (s :: l) h) = mu I (ofList (s :: l)) := itVal_grade a _ h
    have e₁ : P.morGrade (a.1.cmpVal (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1)) =
        mu I (ofList (s :: l)) := (cmp_grade a (consPair s l h)).trans (mu_cons' s l)
    have e₃ : P.morGrade (P.tensorMor (P.ident (singles a.1 s)) (itVal a.1 l (List.nodup_cons.1 h).2)) =
        I s + mu I (ofList l) := (P.morGrade_tensorMor _ _).trans (congrArg₂ (· + ·)
          ((P.morGrade_ident _).trans ((a.2 _).trans (mu_single' s))) (itVal_grade a l _))
    have e₂ := e₃.trans ((mu_cons s l h).trans (mu_cons' s l))
    have gi : P.morGrade (P.ident (singles a.1 s)) = I s := (P.morGrade_ident _).trans ((a.2 _).trans (mu_single' s))
    have k1 := P.labelAt_congr hv e₀ ((P.morGrade_comp _ _ _).trans e₁)

    have hct : P.tgt (a.1.cmpVal (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1)) =
        P.src (P.tensorMor (P.ident (singles a.1 s)) (itVal a.1 l (List.nodup_cons.1 h).2)) := by
      rw [MayObj.tgt_cmpVal, P.src_tensor, P.src_ident, src_itVal]
    have k2 := P.labelAt_comp _ _ hct ((P.morGrade_comp _ _ hct).trans e₁) e₁ e₂
    have k3 := labelAt_mcast _ (cmp_grade a (consPair s l h)) (mu_cons' s l) e₁
    have k4 := labelAt_mcast _ e₃ ((mu_cons s l h).trans (mu_cons' s l)) e₂
    have k5 := P.labelAt_tensorMor _ _ e₃ gi (itVal_grade a l _)
    have k6 := P.labelAt_ident (singles a.1 s) gi
    refine Eq.symm (k1.trans (k2.trans ?_))
    rw [k3, k4, k5, k6, ← Lab_eq a l, ← mcast_trans (mu_cons s l h) (mu_cons' s l), ← mcast_mul]
    rfl

omit [LinearOrder A] in
lemma continuous_tM_fam {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] (i j : ℕ)
    {f : X → P.M i} {g : X → P.M j} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => P.tM i j (f x) (g x) := by
  have hp : Continuous fun x => (show KSpace (P.M i × P.M j) from (f x, g x)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (P.M i × P.M j) _).1 (hf.prodMk hg)
  exact (P.continuous_tM i j).comp hp

omit [LinearOrder A] in
lemma continuous_mul_fam {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] (k : ℕ)
    {f g : X → P.M k} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x * g x := by
  have hp : Continuous fun x => (show KSpace (P.M k × P.M k) from (f x, g x)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (P.M k × P.M k) _).1 (hf.prodMk hg)
  exact (P.continuous_mul k).comp hp

omit [LinearOrder A] in
/-- **The labels of the iterated comparisons are continuous** in the forward coordinates. -/
theorem continuous_Lab : ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
    Continuous fun a : FwdOb P I => Lab a l h
  | [], _ => continuous_const
  | s :: l, h => (continuous_mcast _).comp (continuous_mul_fam _ (continuous_cmpLabel _)
      ((continuous_mcast _).comp (continuous_tM_fam _ _ continuous_const (continuous_Lab l _))))

omit [LinearOrder A] in
lemma continuous_invLabel (p : DisjPair A a₀) :
    Continuous fun a : EnrOb P I => invLabel (show FwdOb P I from a) p :=
  continuous_inv_val_unitsP.comp ((continuous_apply p).comp (continuous_snd.comp continuous_enrRec))

omit [LinearOrder A] in
/-- **The inverse labels of the iterated comparisons are continuous** in the enriched coordinates. -/
theorem continuous_InvLab : ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
    Continuous fun a : EnrOb P I => InvLab (show FwdOb P I from a) l h
  | [], _ => continuous_const
  | s :: l, h => (continuous_mcast _).comp (continuous_mul_fam _
      ((continuous_mcast _).comp (continuous_tM_fam _ _ continuous_const (continuous_InvLab l _)))
      (continuous_invLabel _))

/-! ### Forward continuity of the coordinates -/

omit [DecidableEq A] [LinearOrder A] in
lemma units_cast_val {i j : ℕ} (e : i = j) (u : (P.M i)ˣ) :
    ((Equiv.cast (congrArg (fun k => (P.M k)ˣ) e) u : (P.M j)ˣ) : P.M j) = mcast e (u : P.M i) := by
  subst e; rfl

/-- The label of `γ_T` at the grade `μ_I(T)`. -/
noncomputable def LabT (a : FwdOb P I) (T : RigidSubset A a₀) : P.M (mu I T) :=
  mcast (congrArg (mu I) (ofList_ordList T)) (Lab a (ordList T) (ordList_nodup T))

/-- The label of `γ_T⁻¹` at the grade `μ_I(T)`, from stored inverse labels. -/
noncomputable def InvLabT (a : FwdOb P I) (T : RigidSubset A a₀) : P.M (mu I T) :=
  mcast (congrArg (mu I) (ofList_ordList T)) (InvLab a (ordList T) (ordList_nodup T))

lemma LabT_mul_InvLabT (a : FwdOb P I) (T : RigidSubset A a₀) :
    LabT a T * InvLabT a T = 1 ∧ InvLabT a T * LabT a T = 1 := by
  obtain ⟨h₁, h₂⟩ := Lab_mul_InvLab a (ordList T) (ordList_nodup T)
  exact ⟨by rw [LabT, InvLabT, ← mcast_mul, h₁, mcast_one], by rw [LabT, InvLabT, ← mcast_mul, h₂, mcast_one]⟩

omit [DecidableEq A] [LinearOrder A] in
lemma invArrowsEquiv_inv_val (k : ℕ) (w : P.V k)
    (m : {m : P.Mor // P.obEquiv (P.tgt m) = ⟨k, w⟩ ∧ IsInvVal (P := P.toPermCat) m}) :
    ((((P.invArrowsEquiv k w m)⁻¹ : (P.M k)ˣ)) : P.M k) = P.labelAt m.1 (P.morGrade_eq_of_tgt m.2.1) := by
  change (((P.isUnit_labelAt m.2.1 m.2.2).unit⁻¹)⁻¹ : (P.M k)ˣ).val = _
  rw [inv_inv, IsUnit.unit_spec]

omit [DecidableEq A] [LinearOrder A] in
lemma invArrowsToEquiv_inv_val (w : P.Ob) (m : {m : P.Mor // P.tgt m = w ∧ IsInvVal (P := P.toPermCat) m}) :
    ((((P.invArrowsToEquiv w m)⁻¹ : (P.M (P.grade w))ˣ)) : P.M (P.grade w)) =
      P.labelAt m.1 ((P.grade_tgt m.1).symm.trans (congrArg P.grade m.2.1)) :=
  invArrowsEquiv_inv_val (P.grade w) (P.obEquiv w).2 _

omit [DecidableEq A] [LinearOrder A] in
lemma units_cast_inv {i j : ℕ} (e : i = j) (u : (P.M i)ˣ) :
    (Equiv.cast (congrArg (fun k => (P.M k)ˣ) e) u)⁻¹ = Equiv.cast (congrArg (fun k => (P.M k)ˣ) e) u⁻¹ := by
  subst e; rfl

lemma hcoord_eq (a : FwdOb P I) (T : Higher A a₀) :
    hcoord a T = Equiv.cast (congrArg (fun k => (P.M k)ˣ)
      (grade_sectionObj_eq (x := (restriction P.toPermCat A a₀).obj a.1) (fun t => (a.2 (single t)).trans (mu_single' t)) T.1))
      (P.invArrowsToEquiv _ ⟨((gammaApp a.1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
        ((gammaApp a.1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
        by have := isIso_gammaApp a.1 T.1; exact isInvVal_of_isIso _⟩) := rfl

/-- **`h_T⁻¹` is the label of `γ_T`.** -/
lemma hcoord_inv_val (a : FwdOb P I) (T : Higher A a₀) :
    (((hcoord a T)⁻¹ : (P.M (mu I T.1))ˣ) : P.M _) = LabT a T.1 := by
  have eγ : P.morGrade ((gammaApp a.1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I T.1 :=
    (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (a.2 _))
  have eit : P.morGrade (itVal a.1 (ordList T.1) (ordList_nodup T.1)) = mu I T.1 :=
    (itVal_grade a _ _).trans (congrArg (mu I) (ofList_ordList T.1))
  rw [hcoord_eq, units_cast_inv, units_cast_val, invArrowsToEquiv_inv_val, LabT, Lab_eq,
    ← labelAt_mcast _ _ _ eγ, ← labelAt_mcast _ _ _ eit]
  · exact P.labelAt_congr (gammaApp_val a.1 T.1) _ _
  all_goals exact grade_sectionObj_eq (fun t => (a.2 (single t)).trans (mu_single' t)) T.1

/-- **`h_T` is the stored-inverse label of `γ_T`.** -/
lemma hcoord_val (a : FwdOb P I) (T : Higher A a₀) : ((hcoord a T : (P.M (mu I T.1))ˣ) : P.M _) = InvLabT a T.1 := by
  have h1 : LabT a T.1 * (hcoord a T : P.M _) = 1 := by
    rw [← hcoord_inv_val]; exact Units.inv_mul _
  obtain ⟨-, h2⟩ := LabT_mul_InvLabT a T.1
  calc (hcoord a T : P.M _) = (InvLabT a T.1 * LabT a T.1) * (hcoord a T : P.M _) := by rw [h2, one_mul]
    _ = InvLabT a T.1 := by rw [mul_assoc, h1, mul_one]

variable (P I) in
/-- The coordinate product `V_I × H_I^±` (inverse-pair unit topology on `H`). -/
abbrev ObCoordT : Type u := (∀ t : {t : A // t ≠ a₀}, P.V (I t)) × (∀ T : Higher A a₀, UnitsP (P.M (mu I T.1)))

variable (P I) in
/-- The coordinate space `V_I × H_I^±`, k-ified. -/
abbrev ObSp : Type u := KSpace (ObCoordT P I)

/-- The coordinates of an enriched record. -/
noncomputable def toSp (a : EnrOb P I) : ObSp P I :=
  show ObCoordT P I from (vcoord (show FwdOb P I from a), fun T => show UnitsP _ from hcoord (show FwdOb P I from a) T)

lemma vcoord_eq_fwdRec (a : FwdOb P I) (t : {t : A // t ≠ a₀}) :
    vcoord a t = mu_single' (I := I) t ▸ (fwdRec a).1 (single t) :=
  InversePair.ptAt_trans _ (a.2 _) (mu_single' t) _

lemma continuous_LabT (T : RigidSubset A a₀) : Continuous fun a : FwdOb P I => LabT a T :=
  (continuous_mcast _).comp (continuous_Lab _ _)

lemma continuous_InvLabT (T : RigidSubset A a₀) :
    Continuous fun a : EnrOb P I => InvLabT (show FwdOb P I from a) T :=
  (continuous_mcast _).comp (continuous_InvLab _ _)

/-- **The coordinates are continuous on the enriched model.** -/
theorem continuous_toSp : Continuous (toSp (P := P) (I := I)) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (EnrOb P I) (ObCoordT P I) _).1 ?_
  refine Continuous.prodMk (continuous_pi fun t => ?_) (continuous_pi fun T => ?_)
  · refine ((continuous_castV (mu_single' (I := I) t)).comp ((continuous_apply (single t)).comp
      (continuous_fst.comp (continuous_fwdRec.comp continuous_W)))).congr fun a => ?_
    exact (vcoord_eq_fwdRec (show FwdOb P I from a) t).symm
  · rw [continuous_unitsP_iff]
    refine ⟨(continuous_InvLabT T.1).congr fun a => (hcoord_val _ T).symm, ?_⟩
    exact ((continuous_LabT T.1).comp continuous_W).congr fun a => (hcoord_inv_val _ T).symm

/-! ### Universal coordinate formulas: points -/

/-- The point of the ordered tensor of singleton points. -/
def Wpt (v : ∀ t : {t : A // t ≠ a₀}, P.V (I t)) :
    ∀ l : List {t : A // t ≠ a₀}, P.V ((l.map fun t : {t : A // t ≠ a₀} => I (t : A)).sum)
  | [] => P.pt 0
  | s :: l => P.tV (I s) _ (v s) (Wpt v l)

lemma obEquiv_tensorFam (b : FwdOb P I) : ∀ l : List {t : A // t ≠ a₀},
    P.obEquiv (tensorFam (singles b.1) l) = ⟨_, Wpt (vcoord b) l⟩
  | [] => P.unit_eq
  | s :: l => by
    change P.obEquiv (P.tensorOb (b.1.ob (single s)) (tensorFam (singles b.1) l)) = _
    rw [P.tensorOb_eq, obEquiv_single, obEquiv_tensorFam b l]
    rfl

omit [LinearOrder A] in
lemma continuous_Wpt {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
    {v : X → ∀ t : {t : A // t ≠ a₀}, P.V (I t)} (hv : ∀ t, Continuous fun x => v x t) :
    ∀ l : List {t : A // t ≠ a₀}, Continuous fun x => Wpt (v x) l
  | [] => continuous_const
  | s :: l => by
    have hp : Continuous fun x => (show KSpace (P.V (I s) × P.V _) from (v x s, Wpt (v x) l)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (P.V (I s) × P.V _) _).1 ((hv s).prodMk (continuous_Wpt hv l))
    exact (P.continuous_tV _ _).comp hp

omit [DecidableEq A] [LinearOrder A] in
lemma sigma_eq_cast {i j : ℕ} {x : P.V i} {y : P.V j} (h : (⟨i, x⟩ : Σ k, P.V k) = ⟨j, y⟩) (e : j = i) :
    x = e ▸ y := by
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 h
  exact eq_of_heq hxy

omit [DecidableEq A] [LinearOrder A] in
/-- The target of an arrow is its source point acted on by its label. -/
lemma obEquiv_tgt_of_src (m : P.Mor) {k : ℕ} {z : P.V k} (hs : P.obEquiv (P.src m) = ⟨k, z⟩)
    (e : P.morGrade m = k) : P.obEquiv (P.tgt m) = ⟨k, P.act k z (P.labelAt m e)⟩ := by
  obtain ⟨i, x, l, hc⟩ := P.exists_coords m
  have h := (P.obEquiv_src' m hc).symm.trans hs
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hx
  rw [P.labelAt_eq m hc, P.obEquiv_tgt' m hc]

lemma LabT_eq_gamma (b : FwdOb P I) (T : RigidSubset A a₀) (e : P.morGrade ((gammaApp b.1 T : _ ⟶ _) :
    ArrowCat.Hom _ _ _).val = mu I T) : LabT b T = P.labelAt _ e := by
  rw [LabT, Lab_eq, ← labelAt_mcast _ _ _ ((itVal_grade b _ _).trans (congrArg (mu I) (ofList_ordList T)))]
  exact P.labelAt_congr (gammaApp_val b.1 T).symm _ _

/-- The point coordinate formula. -/
noncomputable def PtF (c : ObCoordT P I) (T : RigidSubset A a₀) : P.V (mu I T) :=
  if h : 2 ≤ T.deg then P.act _ ((mu_ordList T).symm ▸ Wpt c.1 (ordList T)) (c.2 ⟨T, h⟩).val
  else (mu_ordList T).symm ▸ Wpt c.1 (ordList T)

/-- **Points of a record in terms of its coordinates**: `a_T = (⊗ v) h_T`. -/
theorem fwdRec_fst_eq (b : FwdOb P I) (T : RigidSubset A a₀) :
    (fwdRec b).1 T = PtF (show ObCoordT P I from toSp (show EnrOb P I from b)) T := by
  have hJ := obEquiv_tensorFam b (ordList T)
  have eγ : P.morGrade ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I T :=
    (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (b.2 _))
  have hs : P.obEquiv (P.src ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val) = ⟨mu I T, (fwdRec b).1 T⟩ := by
    rw [ArrowCat.Hom.src_eq]; exact P.obEquiv_eq_ptAt _ _
  have ht := obEquiv_tgt_of_src _ hs eγ
  rw [ArrowCat.Hom.tgt_eq] at ht
  change P.obEquiv (tensorFam (singles b.1) (ordList T)) = _ at ht
  rw [hJ] at ht
  have hw := sigma_eq_cast ht.symm (mu_ordList T).symm
  unfold PtF
  split_ifs with h2
  · change (fwdRec b).1 T = P.act _ ((mu_ordList T).symm ▸ Wpt (vcoord b) (ordList T))
      (Units.val (hcoord b ⟨T, h2⟩))
    rw [← hw, ← LabT_eq_gamma b T eγ, ← P.act_mul, ← hcoord_inv_val b ⟨T, h2⟩, Units.inv_mul, P.act_one]
  · have hl : T.deg ≤ 1 := by omega
    have hid := gammaApp_val_of_deg_le_one b.1 T hl
    rw [P.labelAt_congr hid eγ ((P.morGrade_ident _).trans (b.2 T)), P.labelAt_ident, P.act_one] at hw
    exact hw

/-! ### Shuffle labels depend only on grades -/

section Shuffles

variable {ι : Type*} {x y : ι → P.Obj}

omit [DecidableEq A] [LinearOrder A] in
lemma grade_tensorFam_eq (hxy : ∀ i, P.grade (x i) = P.grade (y i)) (l : List ι) :
    P.grade (tensorFam x l) = P.grade (tensorFam y l) := by
  rw [P.grade_tensorFam, P.grade_tensorFam]
  exact congrArg List.sum (List.map_congr_left fun i _ => hxy i)

omit [DecidableEq A] [LinearOrder A] in
lemma sameLabel_swapVal (hxy : ∀ i, P.grade (x i) = P.grade (y i)) :
    ∀ (n : ℕ) (l : List ι), P.SameLabel (swapVal (P := P.toPermCat) x n l) (swapVal (P := P.toPermCat) y n l)
  | 0, [] => sameLabel_ident (grade_tensorFam_eq hxy [])
  | 0, [a] => sameLabel_ident (grade_tensorFam_eq hxy [a])
  | 0, a :: b :: l => by
    rw [swapVal_zero, swapVal_zero]
    exact sameLabel_tensorMor (sameLabel_sym (hxy a) (hxy b)) (sameLabel_ident (grade_tensorFam_eq hxy l))
  | _ + 1, [] => sameLabel_ident (grade_tensorFam_eq hxy [])
  | n + 1, a :: l => by
    rw [swapVal_succ, swapVal_succ]
    exact sameLabel_tensorMor (sameLabel_ident (hxy a)) (sameLabel_swapVal hxy n l)

omit [DecidableEq A] [LinearOrder A] in
lemma sameLabel_wordVal (hxy : ∀ i, P.grade (x i) = P.grade (y i)) :
    ∀ (w : List ℕ) (l : List ι), P.SameLabel (wordVal (P := P.toPermCat) x w l) (wordVal (P := P.toPermCat) y w l)
  | [], l => sameLabel_ident (grade_tensorFam_eq hxy l)
  | n :: w, l => by
    rw [wordVal_cons, wordVal_cons]
    exact sameLabel_comp _ _ (sameLabel_swapVal hxy n l) (sameLabel_wordVal hxy w _)

end Shuffles

variable (I) in
/-- The basepoint singleton family of grades `I`. -/
noncomputable def ptFam : {t : A // t ≠ a₀} → P.Obj := fun t => P.ptOb (I t)

omit [LinearOrder A] in
lemma grade_ptFam (t : {t : A // t ≠ a₀}) : P.grade (ptFam (P := P) I t) = I t := P.grade_ptOb _

lemma sigma_grade (p : DisjPair A a₀) :
    P.morGrade ((sectionObj (P := P.toPermCat) (ptFam (P := P) I)).cmpVal p.1.1 p.1.2 p.2) = mu I (p.1.1 ⊔ p.1.2) :=
  (P.grade_src _).symm.trans ((congrArg P.grade (MayObj.src_cmpVal _ _ _)).trans
    (grade_sectionObj_eq grade_ptFam _))

/-- **The fixed shuffle label** `σ_{R,T}` (it depends only on the grades). -/
noncomputable def sigmaLab (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) :=
  P.labelAt _ (sigma_grade (P := P) p)

lemma sigmaLab_eq (b : FwdOb P I) (p : DisjPair A a₀) (e : P.morGrade
    ((sectionObj (P := P.toPermCat) ((restriction P.toPermCat A a₀).obj b.1)).cmpVal p.1.1 p.1.2 p.2) =
      mu I (p.1.1 ⊔ p.1.2)) :
    P.labelAt _ e = sigmaLab (P := P) p :=
  (sameLabel_wordVal (fun t => ((b.2 (single t)).trans (mu_single' t)).trans (grade_ptFam t).symm) _ _).2 _ _ _

/-! ### Universal coordinate formulas: comparison labels -/

/-- `γ_S`'s label in coordinates (`1` on parts of degree `≤ 1`). -/
noncomputable def LF (c : ObCoordT P I) (S : RigidSubset A a₀) : P.M (mu I S) :=
  if h : 2 ≤ S.deg then (c.2 ⟨S, h⟩).invVal else 1

/-- `γ_S⁻¹`'s label in coordinates. -/
noncomputable def HF (c : ObCoordT P I) (S : RigidSubset A a₀) : P.M (mu I S) :=
  if h : 2 ≤ S.deg then (c.2 ⟨S, h⟩).val else 1

lemma LF_mul_HF (c : ObCoordT P I) (S : RigidSubset A a₀) : LF c S * HF c S = 1 ∧ HF c S * LF c S = 1 := by
  unfold LF HF
  split_ifs with h
  · exact ⟨Units.inv_mul _, Units.mul_inv _⟩
  · exact ⟨one_mul 1, one_mul 1⟩

lemma LabT_of_deg_le (b : FwdOb P I) (S : RigidSubset A a₀) (h : S.deg ≤ 1) : LabT b S = 1 := by
  have eγ : P.morGrade ((gammaApp b.1 S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I S :=
    (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (b.2 _))
  rw [LabT_eq_gamma b S eγ, P.labelAt_congr (gammaApp_val_of_deg_le_one b.1 S h) eγ
    ((P.morGrade_ident _).trans (b.2 S)), P.labelAt_ident]

lemma LabT_eq_LF (b : FwdOb P I) (S : RigidSubset A a₀) :
    LabT b S = LF (show ObCoordT P I from toSp (show EnrOb P I from b)) S := by
  unfold LF
  split_ifs with h
  · exact (hcoord_inv_val b ⟨S, h⟩).symm
  · exact LabT_of_deg_le b S (by omega)

lemma InvLabT_eq_HF (b : FwdOb P I) (S : RigidSubset A a₀) :
    InvLabT b S = HF (show ObCoordT P I from toSp (show EnrOb P I from b)) S := by
  unfold HF
  split_ifs with h
  · exact (hcoord_val b ⟨S, h⟩).symm
  · have h1 := (LabT_mul_InvLabT b S).1
    rwa [LabT_of_deg_le b S (by omega), one_mul] at h1

/-- The comparison-label formula `i_{R,T} = L_{R∪T} σ_{R,T} (h_R ⊗ h_T)` in coordinates. -/
noncomputable def CmpF (c : ObCoordT P I) (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) :=
  LF c (p.1.1 ⊔ p.1.2) * (sigmaLab (P := P) p * mcast (mu_sup_disj p.2).symm (P.tM _ _ (HF c p.1.1) (HF c p.1.2)))

/-- **Comparison labels of a record in terms of its coordinates.** -/
theorem cmpLabel_eq_CmpF (b : FwdOb P I) (p : DisjPair A a₀) :
    cmpLabel b p = CmpF (show ObCoordT P I from toSp (show EnrOb P I from b)) p := by
  obtain ⟨⟨R, T⟩, hRT⟩ := p
  have hn := congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) ((gammaHom b.1).naturality R T hRT)
  simp only [ArrowCat.comp_val, PermCat.tensorHom_val] at hn
  have eK : P.morGrade (b.1.cmpVal R T hRT) = mu I (R ⊔ T) := cmp_grade b ⟨(R, T), hRT⟩
  have eγ : ∀ S, P.morGrade ((gammaApp b.1 S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I S := fun S =>
    (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (b.2 _))
  have eT : P.morGrade (P.tensorMor ((gammaApp b.1 R : _ ⟶ _) : ArrowCat.Hom _ _ _).val
      ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val) = mu I R + mu I T :=
    (P.morGrade_tensorMor _ _).trans (congrArg₂ (· + ·) (eγ R) (eγ T))
  have eT' := eT.trans (mu_sup_disj hRT).symm
  have es : P.morGrade ((sectionObj (P := P.toPermCat) ((restriction P.toPermCat A a₀).obj b.1)).cmpVal R T hRT) =
      mu I (R ⊔ T) := (P.grade_src _).symm.trans ((congrArg P.grade (MayObj.src_cmpVal _ _ _)).trans
        (grade_sectionObj_eq (fun t => (b.2 (single t)).trans (mu_single' t)) _))
  have key : cmpLabel b ⟨(R, T), hRT⟩ * mcast (mu_sup_disj hRT).symm (P.tM _ _ (LabT b R) (LabT b T)) =
      LabT b (R ⊔ T) * sigmaLab (P := P) ⟨(R, T), hRT⟩ := by
    have hL : P.tgt (b.1.cmpVal R T hRT) = P.src (P.tensorMor ((gammaApp b.1 R : _ ⟶ _) : ArrowCat.Hom _ _ _).val
        ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val) := by
      rw [MayObj.tgt_cmpVal, P.src_tensor, ArrowCat.Hom.src_eq, ArrowCat.Hom.src_eq]
    have hR' : P.tgt ((gammaApp b.1 (R ⊔ T) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
        P.src ((sectionObj (P := P.toPermCat) ((restriction P.toPermCat A a₀).obj b.1)).cmpVal R T hRT) := by
      rw [ArrowCat.Hom.tgt_eq, MayObj.src_cmpVal]; rfl
    have l1 := P.labelAt_comp _ _ hL ((P.morGrade_comp _ _ hL).trans eK) eK eT'
    have l2 := P.labelAt_comp _ _ hR' ((P.morGrade_comp _ _ hR').trans (eγ _)) (eγ _) es
    have l3 := P.labelAt_congr hn ((P.morGrade_comp _ _ hL).trans eK) ((P.morGrade_comp _ _ hR').trans (eγ _))
    have l1 := l1.symm.trans (l3.trans l2)
    rw [labelAt_mcast _ eT (mu_sup_disj hRT).symm eT', P.labelAt_tensorMor _ _ eT (eγ R) (eγ T),
      ← LabT_eq_gamma b R, ← LabT_eq_gamma b T, ← LabT_eq_gamma b (R ⊔ T)] at l1
    exact l1.trans (congrArg (LabT b (R ⊔ T) * ·) (sigmaLab_eq b ⟨(R, T), hRT⟩ es))
  have hR := (LabT_mul_InvLabT b R).1
  have hT := (LabT_mul_InvLabT b T).1
  calc cmpLabel b ⟨(R, T), hRT⟩
      = cmpLabel b ⟨(R, T), hRT⟩ * mcast (mu_sup_disj hRT).symm (P.tM _ _ (LabT b R * InvLabT b R)
          (LabT b T * InvLabT b T)) := by rw [hR, hT, P.tM_one, mcast_one, mul_one]
    _ = (cmpLabel b ⟨(R, T), hRT⟩ * mcast (mu_sup_disj hRT).symm (P.tM _ _ (LabT b R) (LabT b T))) *
          mcast (mu_sup_disj hRT).symm (P.tM _ _ (InvLabT b R) (InvLabT b T)) := by
        rw [P.tM_mul, mcast_mul, mul_assoc]
    _ = _ := by
        rw [key, CmpF, LabT_eq_LF, InvLabT_eq_HF, InvLabT_eq_HF, mul_assoc]

/-! ### Universal coordinate formulas: inverse labels -/

lemma sigmaInv_grade (p : DisjPair A a₀) :
    P.morGrade ((inv ((sectionObj (P := P.toPermCat) (ptFam (P := P) I)).cmp p.1.1 p.1.2 p.2) : _ ⟶ _) :
      ArrowCat.Hom _ _ _).val = mu I (p.1.1 ⊔ p.1.2) := by
  obtain ⟨h₁, -, -, -⟩ := cmp_inv_facts (sectionObj (P := P.toPermCat) (ptFam (P := P) I)) p.1.1 p.1.2 p.2
  exact (P.grade_src _).symm.trans ((congrArg P.grade h₁.symm).trans ((P.grade_tgt _).trans (sigma_grade p)))

/-- The inverse of the fixed shuffle label. -/
noncomputable def sigmaInv (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) := P.labelAt _ (sigmaInv_grade (P := P) p)

lemma sigmaLab_mul_inv (p : DisjPair A a₀) :
    sigmaLab (P := P) (I := I) p * sigmaInv p = 1 ∧ sigmaInv (P := P) (I := I) p * sigmaLab p = 1 := by
  obtain ⟨h₁, h₂, e₁, e₂⟩ := cmp_inv_facts (sectionObj (P := P.toPermCat) (ptFam (P := P) I)) p.1.1 p.1.2 p.2
  exact P.labelAt_mul_inv _ _ h₁ h₂ e₁ e₂ (sigma_grade p) (sigmaInv_grade p)

/-- The inverse-label formula in coordinates. -/
noncomputable def InvCmpF (c : ObCoordT P I) (p : DisjPair A a₀) : P.M (mu I (p.1.1 ⊔ p.1.2)) :=
  mcast (mu_sup_disj p.2).symm (P.tM _ _ (LF c p.1.1) (LF c p.1.2)) * (sigmaInv (P := P) p * HF c (p.1.1 ⊔ p.1.2))

lemma CmpF_mul_InvCmpF (c : ObCoordT P I) (p : DisjPair A a₀) :
    CmpF c p * InvCmpF c p = 1 ∧ InvCmpF c p * CmpF c p = 1 := by
  obtain ⟨s₁, s₂⟩ := sigmaLab_mul_inv (P := P) (I := I) p
  obtain ⟨a₁, a₂⟩ := LF_mul_HF c p.1.1
  obtain ⟨b₁, b₂⟩ := LF_mul_HF c p.1.2
  obtain ⟨c₁, c₂⟩ := LF_mul_HF c (p.1.1 ⊔ p.1.2)
  unfold CmpF InvCmpF
  constructor
  · calc LF c (p.1.1 ⊔ p.1.2) * (sigmaLab p * mcast _ (P.tM _ _ (HF c p.1.1) (HF c p.1.2))) *
          (mcast _ (P.tM _ _ (LF c p.1.1) (LF c p.1.2)) * (sigmaInv p * HF c (p.1.1 ⊔ p.1.2)))
        = LF c (p.1.1 ⊔ p.1.2) * (sigmaLab p * (mcast _ (P.tM _ _ (HF c p.1.1) (HF c p.1.2)) *
            mcast _ (P.tM _ _ (LF c p.1.1) (LF c p.1.2))) * sigmaInv p) * HF c (p.1.1 ⊔ p.1.2) := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [← mcast_mul, ← P.tM_mul, a₂, b₂, P.tM_one, mcast_one, mul_one, s₁, mul_one, c₁]
          exact (mu_sup_disj p.2).symm
  · calc mcast _ (P.tM _ _ (LF c p.1.1) (LF c p.1.2)) * (sigmaInv p * HF c (p.1.1 ⊔ p.1.2)) *
          (LF c (p.1.1 ⊔ p.1.2) * (sigmaLab p * mcast _ (P.tM _ _ (HF c p.1.1) (HF c p.1.2))))
        = mcast _ (P.tM _ _ (LF c p.1.1) (LF c p.1.2)) * (sigmaInv p * (HF c (p.1.1 ⊔ p.1.2) *
            LF c (p.1.1 ⊔ p.1.2)) * sigmaLab p) * mcast _ (P.tM _ _ (HF c p.1.1) (HF c p.1.2)) := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [c₂, mul_one, s₂, mul_one, ← mcast_mul, ← P.tM_mul, a₁, b₁, P.tM_one, mcast_one]
          exact (mu_sup_disj p.2).symm

/-- The inverse-pair coordinate formula. -/
noncomputable def PairF (c : ObCoordT P I) (p : DisjPair A a₀) : UnitsP (P.M (mu I (p.1.1 ⊔ p.1.2))) :=
  show (P.M _)ˣ from ⟨CmpF c p, InvCmpF c p, (CmpF_mul_InvCmpF c p).1, (CmpF_mul_InvCmpF c p).2⟩

lemma pairUnit_eq_PairF (b : FwdOb P I) :
    pairUnit b = PairF (show ObCoordT P I from toSp (show EnrOb P I from b)) :=
  funext fun p => Units.ext (cmpLabel_eq_CmpF b p)

/-! ### The inverse coordinates and the homeomorphism on objects -/

/-- The enriched record with given coordinates. -/
noncomputable def fromSp (c : ObSp P I) : EnrOb P I :=
  show FwdOb P I from (obCoordEquiv P I).symm ((show ObCoordT P I from c).1, fun T => (show ObCoordT P I from c).2 T)

lemma toSp_fromSp (c : ObSp P I) : toSp (fromSp c) = c := by
  have h := (obCoordEquiv P I).apply_symm_apply ((show ObCoordT P I from c).1, fun T => (show ObCoordT P I from c).2 T)
  exact congrArg (fun q : ObCoord P I => (show ObSp P I from (q.1, fun T => (show UnitsP _ from q.2 T)))) h

lemma fromSp_toSp (a : EnrOb P I) : fromSp (toSp a) = a :=
  (obCoordEquiv P I).symm_apply_apply (show FwdOb P I from a)

lemma continuous_c1 (t : {t : A // t ≠ a₀}) : Continuous fun c : ObSp P I => (show ObCoordT P I from c).1 t :=
  (continuous_apply t).comp (continuous_fst.comp continuous_kspace_val)

lemma continuous_c2 (T : Higher A a₀) : Continuous fun c : ObSp P I => (show ObCoordT P I from c).2 T :=
  (continuous_apply T).comp (continuous_snd.comp continuous_kspace_val)

lemma continuous_LF (S : RigidSubset A a₀) : Continuous fun c : ObSp P I => LF (show ObCoordT P I from c) S := by
  unfold LF
  split_ifs with h
  · exact continuous_inv_val_unitsP.comp (continuous_c2 ⟨S, h⟩)
  · exact continuous_const

lemma continuous_HF (S : RigidSubset A a₀) : Continuous fun c : ObSp P I => HF (show ObCoordT P I from c) S := by
  unfold HF
  split_ifs with h
  · exact continuous_val_unitsP.comp (continuous_c2 ⟨S, h⟩)
  · exact continuous_const

lemma continuous_PtF (T : RigidSubset A a₀) : Continuous fun c : ObSp P I => PtF (show ObCoordT P I from c) T := by
  have hw : Continuous fun c : ObSp P I => ((mu_ordList T).symm ▸ Wpt (show ObCoordT P I from c).1 (ordList T) :
      P.V (mu I T)) :=
    (continuous_castV _).comp (continuous_Wpt (fun t => continuous_c1 t) _)
  unfold PtF
  split_ifs with h
  · have hp : Continuous fun c : ObSp P I => (show KSpace (P.V (mu I T) × P.M (mu I T)) from
        ((mu_ordList T).symm ▸ Wpt (show ObCoordT P I from c).1 (ordList T), ((show ObCoordT P I from c).2 ⟨T, h⟩).val)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (ObSp P I) (P.V (mu I T) × P.M (mu I T)) _).1
        (hw.prodMk (continuous_val_unitsP.comp (continuous_c2 ⟨T, h⟩)))
    exact (P.continuous_act (mu I T)).comp hp
  · exact hw

lemma continuous_CmpF (p : DisjPair A a₀) : Continuous fun c : ObSp P I => CmpF (show ObCoordT P I from c) p :=
  continuous_mul_fam _ (continuous_LF _) (continuous_mul_fam _ continuous_const ((continuous_mcast _).comp
    (continuous_tM_fam _ _ (continuous_HF _) (continuous_HF _))))

lemma continuous_InvCmpF (p : DisjPair A a₀) :
    Continuous fun c : ObSp P I => InvCmpF (show ObCoordT P I from c) p :=
  continuous_mul_fam _ ((continuous_mcast _).comp (continuous_tM_fam _ _ (continuous_LF _) (continuous_LF _)))
    (continuous_mul_fam _ continuous_const (continuous_HF _))

/-- **The record with given coordinates depends continuously on them.** -/
theorem continuous_fromSp : Continuous (fromSp (P := P) (I := I)) := by
  refine continuous_to_enrOb ?_
  have e : ∀ c : ObSp P I, enrRec (fromSp c) =
      ((fun T => PtF (show ObCoordT P I from c) T, fun p => CmpF (show ObCoordT P I from c) p),
        PairF (show ObCoordT P I from c)) := fun c => by
    have h1 := fun T => fwdRec_fst_eq (show FwdOb P I from fromSp c) T
    have h2 := fun p => cmpLabel_eq_CmpF (show FwdOb P I from fromSp c) p
    have h3 := pairUnit_eq_PairF (show FwdOb P I from fromSp c)
    simp only [toSp_fromSp] at h1 h2 h3
    exact Prod.ext (Prod.ext (funext h1) (funext h2)) h3
  simp only [e]
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun T => continuous_PtF T)
    (continuous_pi fun p => continuous_CmpF p)) (continuous_pi fun p => ?_)
  rw [continuous_unitsP_iff]
  exact ⟨continuous_CmpF p, continuous_InvCmpF p⟩

variable (P I) in
/-- **The coordinate homeomorphism on objects**: `Ob 𝓜_I^±(A) ≅ V_I × H_I^±`. -/
noncomputable def obHomeomorph : EnrOb P I ≃ₜ ObSp P I where
  toFun := toSp
  invFun := fromSp
  left_inv := fromSp_toSp
  right_inv := toSp_fromSp
  continuous_toFun := continuous_toSp
  continuous_invFun := continuous_fromSp

/-! ### Labels of components -/

/-- The ordered tensor of singleton labels. -/
def Gt (g : ∀ t : {t : A // t ≠ a₀}, P.M (I t)) :
    ∀ l : List {t : A // t ≠ a₀}, P.M ((l.map fun t : {t : A // t ≠ a₀} => I (t : A)).sum)
  | [] => 1
  | s :: l => P.tM (I s) _ (g s) (Gt g l)

omit [LinearOrder A] in
lemma continuous_Gt {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
    {g : X → ∀ t : {t : A // t ≠ a₀}, P.M (I t)} (hg : ∀ t, Continuous fun x => g x t) :
    ∀ l : List {t : A // t ≠ a₀}, Continuous fun x => Gt (g x) l
  | [] => continuous_const
  | s :: l => continuous_tM_fam _ _ (hg s) (continuous_Gt hg l)

lemma mapVal_grade (f : FwdMor P I) : ∀ l : List {t : A // t ≠ a₀},
    P.morGrade (mapVal (fun s => (f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (single s)) l) =
      (l.map fun t : {t : A // t ≠ a₀} => I (t : A)).sum
  | [] => (P.morGrade_ident _).trans P.grade_unit
  | s :: l => by
    rw [mapVal_cons, P.morGrade_tensorMor, mapVal_grade f l]
    exact congrArg (· + _) (f.single_grade s)

/-- The label of the tensor of the singleton components is the ordered tensor of their labels. -/
lemma labelAt_mapVal (f : FwdMor P I) : ∀ (l : List {t : A // t ≠ a₀}) (e : P.morGrade
    (mapVal (fun s => (f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (single s)) l) =
      (l.map fun t : {t : A // t ≠ a₀} => I (t : A)).sum),
    P.labelAt _ e = Gt (outCoord f).1 l
  | [], e => by
    rw [P.labelAt_congr (mapVal_nil _) e ((P.morGrade_ident _).trans P.grade_unit), P.labelAt_ident]; rfl
  | s :: l, e => by
    have e' := (P.morGrade_tensorMor _ _).trans (congrArg₂ (· + ·) (f.single_grade s) (mapVal_grade f l))
    refine (P.labelAt_congr (mapVal_cons _ s l) e e').trans
      ((P.labelAt_tensorMor _ _ e' (f.single_grade s) (mapVal_grade f l)).trans ?_)
    rw [labelAt_mapVal f l]
    rfl

/-- **Component labels of a total arrow in terms of coordinates**:
`α_T = L_T (⊗_{t ∈ T} g_t) H'_T`. -/
theorem compLabel_eq (f : FwdMor P I) (T : RigidSubset A a₀) :
    f.compLabel T = LabT f.srcOb T * (mcast (mu_ordList T).symm (Gt (outCoord f).1 (ordList T)) *
      InvLabT f.tgtOb T) := by
  set l := ordList T
  have hl : l.Nodup := ordList_nodup T
  have eOT : mu I (ofList l) = mu I T := congrArg (mu I) (ofList_ordList T)
  have e₁ : P.tgt ((f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (ofList l) : ArrowCat.Hom _ _ _).val =
      P.src (itVal f.1.tgt l hl) := by rw [ArrowCat.Hom.tgt_eq, src_itVal]
  have e₂ : P.tgt (itVal f.1.src l hl) = P.src (mapVal (fun s => (f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (single s)) l) := by
    rw [tgt_itVal, src_mapVal]
  have hn := itVal_natural f.1.src f.1.hom l hl e₁ e₂
  have gA : P.morGrade ((f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (ofList l) : ArrowCat.Hom _ _ _).val = mu I (ofList l) :=
    (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (f.2.1 _))
  have gM : P.morGrade (mapVal (fun s => (f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (single s)) l) = mu I (ofList l) :=
    (mapVal_grade f l).trans ((mu_ordList T).symm.trans eOT.symm)
  have l1 := P.labelAt_comp _ _ e₁ ((P.morGrade_comp _ _ e₁).trans gA) gA (itVal_grade f.tgtOb l hl)
  have l2 := P.labelAt_comp _ _ e₂ ((P.morGrade_comp _ _ e₂).trans (itVal_grade f.srcOb l hl)) (itVal_grade f.srcOb l hl) gM
  have l3 := P.labelAt_congr hn ((P.morGrade_comp _ _ e₁).trans gA) ((P.morGrade_comp _ _ e₂).trans (itVal_grade f.srcOb l hl))
  have key := l1.symm.trans (l3.trans l2)
  rw [show P.labelAt (itVal f.1.tgt l hl) (itVal_grade f.tgtOb l hl) = Lab f.tgtOb l hl from
      (Lab_eq f.tgtOb l hl).symm,
    show P.labelAt (itVal f.1.src l hl) (itVal_grade f.srcOb l hl) = Lab f.srcOb l hl from
      (Lab_eq f.srcOb l hl).symm,
    labelAt_mcast _ (mapVal_grade f l) ((mu_ordList T).symm.trans eOT.symm) gM, labelAt_mapVal] at key
  have key' := congrArg (mcast eOT) key
  rw [mcast_mul, mcast_mul, mcast_trans] at key'
  change _ * LabT f.tgtOb T = LabT f.srcOb T * mcast _ (Gt (outCoord f).1 l) at key'
  have hc : mcast eOT (P.labelAt ((f.1.hom : MayObj.Hom f.1.src f.1.tgt).app (ofList l) : ArrowCat.Hom _ _ _).val gA) =
      f.compLabel T := by
    rw [← labelAt_mcast _ gA eOT (gA.trans eOT)]
    exact P.labelAt_congr (app_val_congr f.1.hom (ofList_ordList T)) _ _
  rw [hc] at key'
  obtain ⟨h₁, -⟩ := LabT_mul_InvLabT f.tgtOb T
  calc f.compLabel T = f.compLabel T * (LabT f.tgtOb T * InvLabT f.tgtOb T) := by rw [h₁, mul_one]
    _ = _ := by rw [← mul_assoc, key', mul_assoc]

/-! ### The homeomorphism on total arrows -/

variable (P I) in
/-- Label coordinates `M^I × H_I^±`. -/
abbrev LabCoordT : Type u := (∀ t : {t : A // t ≠ a₀}, P.M (I t)) × (∀ T : Higher A a₀, UnitsP (P.M (mu I T.1)))

variable (P I) in
/-- The arrow coordinate space `(V_I × H_I^±) × (M^I × H_I^±)`, k-ified. -/
abbrev MorSp : Type u := KSpace (ObCoordT P I × LabCoordT P I)

/-- The action `(v, h)(g, k) = (v g, h k)`. -/
def actSp (c : ObCoordT P I) (x : LabCoordT P I) : ObCoordT P I := (actV c.1 x.1, fun T => c.2 T * x.2 T)

/-- The coordinates of an enriched total arrow. -/
noncomputable def toMorSp (f : EnrMor P I) : MorSp P I :=
  show ObCoordT P I × LabCoordT P I from (show ObCoordT P I from toSp (enrSrc f),
    ((outCoord (show FwdMor P I from f)).1, fun T => show UnitsP _ from (outCoord (show FwdMor P I from f)).2 T))

/-- The enriched total arrow with given coordinates. -/
noncomputable def fromMorSp (x : MorSp P I) : EnrMor P I :=
  show FwdMor P I from (morCoordEquiv P I).symm
    (((show ObCoordT P I × LabCoordT P I from x).1.1, fun T => (show ObCoordT P I × LabCoordT P I from x).1.2 T),
      ((show ObCoordT P I × LabCoordT P I from x).2.1, fun T => (show ObCoordT P I × LabCoordT P I from x).2.2 T))

lemma morCoord_fromMorSp (x : MorSp P I) :
    morCoord (show FwdMor P I from fromMorSp x) =
      (((show ObCoordT P I × LabCoordT P I from x).1.1, fun T => (show ObCoordT P I × LabCoordT P I from x).1.2 T),
        ((show ObCoordT P I × LabCoordT P I from x).2.1, fun T => (show ObCoordT P I × LabCoordT P I from x).2.2 T)) :=
  (morCoordEquiv P I).apply_symm_apply _

lemma toSp_inj {a b : EnrOb P I} (h : toSp a = toSp b) : a = b := (obHomeomorph P I).injective h

lemma toSp_enrTgt (f : EnrMor P I) :
    (show ObCoordT P I from toSp (enrTgt f)) =
      actSp (show ObCoordT P I from toSp (enrSrc f)) (show ObCoordT P I × LabCoordT P I from toMorSp f).2 :=
  Prod.ext (funext fun t => vcoord_tgt (show FwdMor P I from f) t)
    (funext fun T => hcoord_tgt (show FwdMor P I from f) T)

lemma toMorSp_fromMorSp (x : MorSp P I) : toMorSp (fromMorSp x) = x := by
  have h := morCoord_fromMorSp x
  exact congrArg (fun q : ObCoord P I × LabCoord P I => (show MorSp P I from ((q.1.1, fun T => (show UnitsP _ from q.1.2 T)),
    (q.2.1, fun T => (show UnitsP _ from q.2.2 T))))) h

lemma fromMorSp_toMorSp (f : EnrMor P I) : fromMorSp (toMorSp f) = f :=
  (morCoordEquiv P I).symm_apply_apply (show FwdMor P I from f)

lemma enrSrc_fromMorSp (x : MorSp P I) : enrSrc (fromMorSp x) = fromSp (show ObSp P I from (show ObCoordT P I × LabCoordT P I from x).1) := by
  apply toSp_inj
  rw [toSp_fromSp]
  exact congrArg (fun y : MorSp P I => (show ObSp P I from (show ObCoordT P I × LabCoordT P I from y).1)) (toMorSp_fromMorSp x)

lemma enrTgt_fromMorSp (x : MorSp P I) :
    enrTgt (fromMorSp x) = fromSp (show ObSp P I from actSp (show ObCoordT P I × LabCoordT P I from x).1
      (show ObCoordT P I × LabCoordT P I from x).2) := by
  apply toSp_inj
  rw [toSp_fromSp]
  exact (toSp_enrTgt _).trans (congrArg (fun y : MorSp P I => actSp (show ObCoordT P I × LabCoordT P I from y).1
    (show ObCoordT P I × LabCoordT P I from y).2) (toMorSp_fromMorSp x))

lemma compLabel_fromMorSp (x : MorSp P I) (T : RigidSubset A a₀) :
    (show FwdMor P I from fromMorSp x).compLabel T =
      LF (show ObCoordT P I × LabCoordT P I from x).1 T * (mcast (mu_ordList T).symm
        (Gt (show ObCoordT P I × LabCoordT P I from x).2.1 (ordList T)) *
          HF (actSp (show ObCoordT P I × LabCoordT P I from x).1 (show ObCoordT P I × LabCoordT P I from x).2) T) := by
  rw [compLabel_eq, LabT_eq_LF, InvLabT_eq_HF]
  have hs := congrArg (fun y : MorSp P I => (show ObCoordT P I × LabCoordT P I from y)) (toMorSp_fromMorSp x)
  have h1 : (show ObCoordT P I from toSp (show EnrOb P I from (show FwdMor P I from fromMorSp x).srcOb)) =
      (show ObCoordT P I × LabCoordT P I from x).1 := congrArg Prod.fst hs
  have h2 : (outCoord (show FwdMor P I from fromMorSp x)).1 = (show ObCoordT P I × LabCoordT P I from x).2.1 :=
    congrArg (fun y : ObCoordT P I × LabCoordT P I => y.2.1) hs
  have h3 : (show ObCoordT P I from toSp (show EnrOb P I from (show FwdMor P I from fromMorSp x).tgtOb)) =
      actSp (show ObCoordT P I × LabCoordT P I from x).1 (show ObCoordT P I × LabCoordT P I from x).2 := by
    have := toSp_enrTgt (fromMorSp x)
    rw [toMorSp_fromMorSp] at this
    exact this.trans (congrArg (fun y => actSp y _) h1)
  rw [h1, h2, h3]

lemma continuous_mulU {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] (k : ℕ)
    {f g : X → UnitsP (P.M k)} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x * g x := by
  have hp : Continuous fun x => (show KSpace (UnitsP (P.M k) × UnitsP (P.M k)) from (f x, g x)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (UnitsP (P.M k) × UnitsP (P.M k)) _).1 (hf.prodMk hg)
  exact (kContinuous_mul_unitsP (P.M k) (P.continuous_mul k)).comp hp

lemma continuous_act_fam {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] (k : ℕ)
    {f : X → P.V k} {g : X → P.M k} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => P.act k (f x) (g x) := by
  have hp : Continuous fun x => (show KSpace (P.V k × P.M k) from (f x, g x)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (P.V k × P.M k) _).1 (hf.prodMk hg)
  exact (P.continuous_act k).comp hp

lemma continuous_projObSp : Continuous fun y : MorSp P I => (show ObSp P I from (show ObCoordT P I × LabCoordT P I from y).1) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (MorSp P I) (ObCoordT P I) _).1 (continuous_fst.comp continuous_kspace_val)

lemma continuous_actObSp : Continuous fun y : MorSp P I => (show ObSp P I from
    actSp (show ObCoordT P I × LabCoordT P I from y).1 (show ObCoordT P I × LabCoordT P I from y).2) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (MorSp P I) (ObCoordT P I) _).1 ?_
  refine Continuous.prodMk (continuous_pi fun t => ?_) (continuous_pi fun T => ?_)
  · exact continuous_act_fam _ ((continuous_apply t).comp (continuous_fst.comp (continuous_fst.comp continuous_kspace_val)))
      ((continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp continuous_kspace_val)))
  · exact continuous_mulU _ ((continuous_apply T).comp (continuous_snd.comp (continuous_fst.comp continuous_kspace_val)))
      ((continuous_apply T).comp (continuous_snd.comp (continuous_snd.comp continuous_kspace_val)))

/-- **The arrow with given coordinates depends continuously on them.** -/
theorem continuous_fromMorSp : Continuous (fromMorSp (P := P) (I := I)) := by
  refine continuous_to_enrMor ?_
  change Continuous fun x : MorSp P I => (enrSrc (fromMorSp x), enrTgt (fromMorSp x),
    (show FwdMor P I from fromMorSp x).compLabel)
  simp only [enrSrc_fromMorSp, enrTgt_fromMorSp]
  refine (continuous_fromSp.comp continuous_projObSp).prodMk ((continuous_fromSp.comp continuous_actObSp).prodMk
    (continuous_pi fun T => ?_))
  have hform : Continuous fun x : MorSp P I =>
      LF (show ObCoordT P I × LabCoordT P I from x).1 T * (mcast (mu_ordList T).symm
        (Gt (show ObCoordT P I × LabCoordT P I from x).2.1 (ordList T)) *
          HF (actSp (show ObCoordT P I × LabCoordT P I from x).1 (show ObCoordT P I × LabCoordT P I from x).2) T) :=
    continuous_mul_fam _ ((continuous_LF T).comp continuous_projObSp) (continuous_mul_fam _
      ((continuous_mcast _).comp (continuous_Gt (fun t => (continuous_apply t).comp (continuous_fst.comp
        (continuous_snd.comp continuous_kspace_val))) _)) ((continuous_HF T).comp continuous_actObSp))
  exact hform.congr fun x => (compLabel_fromMorSp x T).symm

/-- **The coordinates of arrows are continuous.** -/
theorem continuous_toMorSp : Continuous (toMorSp (P := P) (I := I)) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (EnrMor P I) (ObCoordT P I × LabCoordT P I) _).1 ?_
  have hs : Continuous fun f : EnrMor P I => (show ObCoordT P I from toSp (enrSrc f)) :=
    continuous_kspace_val.comp (continuous_toSp.comp continuous_enrSrc)
  have ht : Continuous fun f : EnrMor P I => (show ObCoordT P I from toSp (enrTgt f)) :=
    continuous_kspace_val.comp (continuous_toSp.comp continuous_enrTgt)
  refine hs.prodMk (Continuous.prodMk (continuous_pi fun t => ?_) (continuous_pi fun T => ?_))
  · refine ((continuous_mcast (mu_single' (I := I) t)).comp (continuous_enrCompLabel (single t))).congr fun f => ?_
    exact (labelAt_mcast _ ((show FwdMor P I from f).comp_grade (single t)) (mu_single' t) _).symm
  · exact continuous_mulU _ ((continuous_inv_unitsP (M := P.M (mu I T.1))).comp ((continuous_apply T).comp (continuous_snd.comp hs)))
      ((continuous_apply T).comp (continuous_snd.comp ht))

variable (P I) in
/-- **The coordinate homeomorphism on total arrows**: `Mor 𝓜_I^±(A) ≅ (V_I × H_I^±) × (M^I × H_I^±)`. -/
noncomputable def morHomeomorph : EnrMor P I ≃ₜ MorSp P I where
  toFun := toMorSp
  invFun := fromMorSp
  left_inv := fromMorSp_toMorSp
  right_inv := toMorSp_fromMorSp
  continuous_toFun := continuous_toMorSp
  continuous_invFun := continuous_fromMorSp

/-! ### The coordinate action category -/

lemma actSp_one (c : ObCoordT P I) : actSp c ((fun _ => 1, fun _ => 1) : LabCoordT P I) = c :=
  Prod.ext (funext fun t => P.act_one _ _) (funext fun T => mul_one _)

lemma actSp_mul (c : ObCoordT P I) (x y : LabCoordT P I) :
    actSp c ((fun t => x.1 t * y.1 t, fun T => x.2 T * y.2 T) : LabCoordT P I) = actSp (actSp c x) y :=
  Prod.ext (funext fun t => P.act_mul _ _ _ _) (funext fun T => (mul_assoc _ _ _).symm)

variable (P I) in
/-- **The internal action category `(V_I × H_I^±) ⋊ (M^I × H_I^±)`**: arrows `((v, h), (g, k))` from
`(v, h)` to `(v g, h k)`, composed by multiplying labels. -/
noncomputable def coordK : KArrowCat.{u} where
  Ob := ObSp P I
  Mor := MorSp P I
  src x := show ObSp P I from (show ObCoordT P I × LabCoordT P I from x).1
  tgt x := show ObSp P I from actSp (show ObCoordT P I × LabCoordT P I from x).1 (show ObCoordT P I × LabCoordT P I from x).2
  ident c := show MorSp P I from ((show ObCoordT P I from c), ((fun _ => 1, fun _ => 1) : LabCoordT P I))
  comp x y _ := show MorSp P I from ((show ObCoordT P I × LabCoordT P I from x).1,
    ((fun t => (show ObCoordT P I × LabCoordT P I from x).2.1 t * (show ObCoordT P I × LabCoordT P I from y).2.1 t,
      fun T => (show ObCoordT P I × LabCoordT P I from x).2.2 T * (show ObCoordT P I × LabCoordT P I from y).2.2 T) :
        LabCoordT P I))
  src_ident _ := rfl
  tgt_ident c := actSp_one _
  src_comp _ _ _ := rfl
  tgt_comp x y h := by
    change actSp _ _ = actSp _ _
    rw [actSp_mul]
    exact congrArg (fun z => actSp z _) h
  ident_comp y := by
    change ((_, _) : ObCoordT P I × LabCoordT P I) = (show ObCoordT P I × LabCoordT P I from y)
    exact Prod.ext rfl (Prod.ext (funext fun t => one_mul _) (funext fun T => one_mul _))
  comp_ident x := by
    change ((_, _) : ObCoordT P I × LabCoordT P I) = (show ObCoordT P I × LabCoordT P I from x)
    exact Prod.ext rfl (Prod.ext (funext fun t => mul_one _) (funext fun T => mul_one _))
  assoc x y z _ _ := by
    change ((_, _) : ObCoordT P I × LabCoordT P I) = ((_, _) : ObCoordT P I × LabCoordT P I)
    exact Prod.ext rfl (Prod.ext (funext fun t => mul_assoc _ _ _) (funext fun T => mul_assoc _ _ _))
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := continuous_projObSp
  continuous_tgt := continuous_actObSp
  continuous_ident := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (ObSp P I) (ObCoordT P I × LabCoordT P I) _).1 ?_
    exact continuous_kspace_val.prodMk continuous_const
  continuous_comp := by
    let D := {p : MorSp P I × MorSp P I // (show ObSp P I from actSp (show ObCoordT P I × LabCoordT P I from p.1).1
      (show ObCoordT P I × LabCoordT P I from p.1).2) = (show ObSp P I from (show ObCoordT P I × LabCoordT P I from p.2).1)}
    change Continuous fun q : KSpace D => (show MorSp P I from ((show ObCoordT P I × LabCoordT P I from (show D from q).1.1).1,
      ((fun t => (show ObCoordT P I × LabCoordT P I from (show D from q).1.1).2.1 t *
          (show ObCoordT P I × LabCoordT P I from (show D from q).1.2).2.1 t,
        fun T => (show ObCoordT P I × LabCoordT P I from (show D from q).1.1).2.2 T *
          (show ObCoordT P I × LabCoordT P I from (show D from q).1.2).2.2 T) : LabCoordT P I)))
    have h₁ : Continuous fun q : KSpace D => (show ObCoordT P I × LabCoordT P I from (show D from q).1.1) :=
      continuous_kspace_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_kspace_val))
    have h₂ : Continuous fun q : KSpace D => (show ObCoordT P I × LabCoordT P I from (show D from q).1.2) :=
      continuous_kspace_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_kspace_val))
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) (ObCoordT P I × LabCoordT P I) _).1 ?_
    refine (continuous_fst.comp h₁).prodMk (Continuous.prodMk (continuous_pi fun t => ?_) (continuous_pi fun T => ?_))
    · exact continuous_mul_fam _ ((continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp h₁)))
        ((continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp h₂)))
    · exact continuous_mulU _ ((continuous_apply T).comp (continuous_snd.comp (continuous_snd.comp h₁)))
        ((continuous_apply T).comp (continuous_snd.comp (continuous_snd.comp h₂)))

/-! ### Identities and composition in coordinates -/

lemma outCoord_ident (a : FwdOb P I) : outCoord ((fwdCat P I).ident a) = (fun _ => 1, fun _ => 1) := by
  refine Prod.ext (funext fun t => P.labelAt_ident _ _) (funext fun T => ?_)
  change (hcoord a T)⁻¹ * hcoord a T = 1
  exact inv_mul_cancel _

lemma outCoord_comp (f g : FwdMor P I) (h : (fwdCat P I).tgt f = (fwdCat P I).src g) :
    outCoord ((fwdCat P I).comp f g h) =
      (fun t => (outCoord f).1 t * (outCoord g).1 t, fun T => (outCoord f).2 T * (outCoord g).2 T) := by
  refine Prod.ext (funext fun t => ?_) (funext fun T => ?_)
  · have hfg : f.1.tgt = g.1.src := congrArg Subtype.val h
    have hc := MayArr.cv_comp f.1 g.1 hfg (single t)
    have e' : P.morGrade (P.comp (f.1.cv (single t)) (g.1.cv (single t))
        (by rw [MayArr.tgt_cv, MayArr.src_cv, hfg])) = I t := (P.morGrade_comp _ _ _).trans (f.single_grade t)
    exact (P.labelAt_congr hc _ e').trans (P.labelAt_comp _ _ _ e' (f.single_grade t) (g.single_grade t))
  · change (hcoord f.srcOb T)⁻¹ * hcoord g.tgtOb T =
      ((hcoord f.srcOb T)⁻¹ * hcoord f.tgtOb T) * ((hcoord g.srcOb T)⁻¹ * hcoord g.tgtOb T)
    have hst : f.tgtOb = g.srcOb := h
    rw [hst, mul_assoc, mul_inv_cancel_left]

variable (P I) in
/-- **The coordinate functor** `𝓜_I^±(A) → (V_I × H_I^±) ⋊ (M^I × H_I^±)`. -/
noncomputable def coordFunctor : KArrowFunctor (enrK P I) (coordK P I) where
  obMap := toSp
  morMap := toMorSp
  continuous_obMap := continuous_toSp
  continuous_morMap := continuous_toMorSp
  src_morMap _ := rfl
  tgt_morMap f := (toSp_enrTgt f).symm
  morMap_ident a := by
    change (show MorSp P I from ((show ObCoordT P I from toSp a), ((outCoord ((fwdCat P I).ident
      (show FwdOb P I from a))).1, fun T => show UnitsP _ from (outCoord ((fwdCat P I).ident (show FwdOb P I from a))).2 T))) = _
    rw [outCoord_ident]
    rfl
  morMap_comp f g h := by
    have e := outCoord_comp (show FwdMor P I from f) (show FwdMor P I from g) h
    exact congrArg (fun z : LabCoord P I => (show MorSp P I from ((show ObCoordT P I from toSp (enrSrc f)),
      (z.1, fun T => (show UnitsP _ from z.2 T))))) e

lemma coordK_comp_congr {x x' y y' : (coordK P I).Mor} (hx : x = x') (hy : y = y')
    (h : (coordK P I).tgt x = (coordK P I).src y) (h' : (coordK P I).tgt x' = (coordK P I).src y') :
    (coordK P I).comp x y h = (coordK P I).comp x' y' h' := by
  subst hx hy; rfl

variable (P I) in
/-- **The inverse coordinate functor.** -/
noncomputable def coordInvFunctor : KArrowFunctor (coordK P I) (enrK P I) where
  obMap := fromSp
  morMap := fromMorSp
  continuous_obMap := continuous_fromSp
  continuous_morMap := continuous_fromMorSp
  src_morMap x := enrSrc_fromMorSp x
  tgt_morMap x := enrTgt_fromMorSp x
  morMap_ident c := by
    apply (morHomeomorph P I).injective
    refine (toMorSp_fromMorSp ((coordK P I).ident c)).trans ?_
    refine Eq.trans ?_ ((coordFunctor P I).morMap_ident (fromSp c)).symm
    exact congrArg (coordK P I).ident (toSp_fromSp c).symm
  morMap_comp x y h := by
    apply (morHomeomorph P I).injective
    refine (toMorSp_fromMorSp ((coordK P I).comp x y h)).trans ?_
    refine Eq.trans ?_ ((coordFunctor P I).morMap_comp _ _ _).symm
    exact coordK_comp_congr (toMorSp_fromMorSp x).symm (toMorSp_fromMorSp y).symm _ _

/-! ### Rigid sections in coordinates -/

open Classical in
/-- The reset in coordinates: omitted singleton coordinates become basepoints; `h` is kept. -/
noncomputable def resetSp (S : RigidSubset A a₀) (c : ObCoordT P I) : ObCoordT P I :=
  (fun t => if (t : A) ∈ S.carrier then c.1 t else P.pt (I t), c.2)

omit [LinearOrder A] in
lemma Lab_congr {b b' : FwdOb P I} (h : ∀ p, cmpLabel b p = cmpLabel b' p) :
    ∀ (l : List {s : A // s ≠ a₀}) (hl : l.Nodup), Lab b l hl = Lab b' l hl
  | [], _ => rfl
  | s :: l, hl => by
    simp only [Lab]
    rw [h, Lab_congr h l]

lemma hcoord_congr {b b' : FwdOb P I} (h : ∀ p, cmpLabel b p = cmpLabel b' p) : hcoord b = hcoord b' := by
  funext T
  apply inv_injective
  apply Units.ext
  rw [hcoord_inv_val, hcoord_inv_val, LabT, LabT, Lab_congr h]

lemma vcoord_resetFwd (S : RigidSubset A a₀) (b : FwdOb P I) (t : {t : A // t ≠ a₀}) :
    vcoord (resetFwd S b) t = (resetSp S (show ObCoordT P I from toSp (show EnrOb P I from b))).1 t := by
  classical
  have hst : ∀ (x : P.Ob) (e : P.grade x = I t), x = P.ptOb (mu I (single t)) → P.ptAt x e = P.pt (I t) := by
    intro x e hx
    subst hx
    exact InversePair.ptAt_of_obEquiv ((P.obEquiv_ptOb _).trans (by rw [mu_single'])) e
  change P.ptAt (resetOb S b (single t)) _ = if (t : A) ∈ S.carrier then vcoord b t else P.pt (I t)
  by_cases hS : (t : A) ∈ S.carrier
  · rw [ite_eq_left hS]
    have hne : ¬ eps I S (single t) := by
      rintro ⟨x, hx, hxS, hpos⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [I.base] at hpos; exact lt_irrefl 0 hpos
      · rw [Finset.mem_singleton.1 hx] at hxS; exact hxS hS
    exact ptAt_congr (resetOb_neg b hne) _ _
  · rw [ite_eq_right hS]
    by_cases hI : I t = 0
    · have : Subsingleton (P.V (I t)) := by rw [hI]; exact P.subsingleton_V_zero
      exact Subsingleton.elim _ _
    · have he : eps I S (single t) := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hS,
        Nat.pos_of_ne_zero hI⟩
      exact hst _ _ (resetOb_pos b he)

/-- **The reset in coordinates**: `r_S` inserts basepoints at the omitted singletons and keeps `h`. -/
theorem toSp_resetEnr (S : RigidSubset A a₀) (a : EnrOb P I) :
    (show ObCoordT P I from toSp (resetEnr S a)) = resetSp S (show ObCoordT P I from toSp a) :=
  Prod.ext (funext fun t => vcoord_resetFwd S (show FwdOb P I from a) t)
    (funext fun T => congrFun (hcoord_congr (cmpLabel_resetFwd S (show FwdOb P I from a))) T)

/-- **The reset keeps the label coordinates `g, k` of arrows.** -/
theorem outCoord_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) : outCoord (resetMor S f) = outCoord f := by
  refine Prod.ext (funext fun t => ?_) (funext fun T => ?_)
  · have h := congrFun (compLabel_resetMor S f) (single t)
    change P.labelAt _ _ = P.labelAt _ _
    rw [labelAt_mcast _ ((resetMor S f).comp_grade (single t)) (mu_single' t),
      labelAt_mcast _ (f.comp_grade (single t)) (mu_single' t)]
    exact congrArg (mcast _) h
  · change (hcoord (resetMor S f).srcOb T)⁻¹ * hcoord (resetMor S f).tgtOb T = (hcoord f.srcOb T)⁻¹ * hcoord f.tgtOb T
    rw [srcOb_resetMor, tgtOb_resetMor, hcoord_congr (cmpLabel_resetFwd S f.srcOb),
      hcoord_congr (cmpLabel_resetFwd S f.tgtOb)]

/-- **The fixed-record subcategory in coordinates**: `𝓜_I^{±,S}(A)` is the locus of coordinates with
basepoints at the omitted singletons. -/
theorem fixed_iff_coords (S : RigidSubset A a₀) (a : EnrOb P I) :
    resetEnr S a = a ↔ resetSp S (show ObCoordT P I from toSp a) = (show ObCoordT P I from toSp a) := by
  constructor
  · intro h
    rw [← toSp_resetEnr, h]
  · intro h
    exact toSp_inj ((toSp_resetEnr S a).trans h)

variable (P I) in
/-- **The coordinate homeomorphism restricted to a rigid section**:
`Ob 𝓜_I^{±,S}(A) ≅ {(v, h) | v_t = ∗ for t ∉ S} = V_I(S) × H_I^±`. -/
noncomputable def fixObHomeomorph (S : RigidSubset A a₀) :
    {a : EnrOb P I // resetEnr S a = a} ≃ₜ {c : ObSp P I // resetSp S (show ObCoordT P I from c) = (show ObCoordT P I from c)} :=
  (obHomeomorph P I).subtype fun a => fixed_iff_coords S a

/-! ### Pointed maps in coordinates -/

lemma CmpF_congr {c c' : ObCoordT P I} (h : c.2 = c'.2) (p : DisjPair A a₀) : CmpF c p = CmpF c' p := by
  simp only [CmpF, LF, HF, h]

/-- **The comparison labels depend only on the higher coordinates** (not on the singleton points). -/
theorem cmpLabel_of_hcoord {b b' : FwdOb P I} (h : hcoord b = hcoord b') (p : DisjPair A a₀) :
    cmpLabel b p = cmpLabel b' p := by
  rw [cmpLabel_eq_CmpF, cmpLabel_eq_CmpF]
  exact CmpF_congr (funext fun T => congrFun h T) p

section Reindex

variable [Fintype A] {B : Type} [DecidableEq B] [LinearOrder B] (d : A → B) {b₀ : B} {J : NatGrade B b₀}

/-- **Singleton coordinates of a pointed inverse image**: the block tensor followed by the block
higher coordinate, `v'_s = (⊗_{t ∈ d⁻¹ s} v_t) h_{d^*{0,s}}`. -/
theorem vcoord_reindex (h : NatGrade.push d b₀ I = J) (b : FwdOb P I) (s : {s : B // s ≠ b₀}) :
    vcoord (reindexOb' d b₀ h b) s = ((mu_pb d b₀ h (single s)).trans (mu_single' s)) ▸
      PtF (show ObCoordT P I from toSp (show EnrOb P I from b)) (pullback d b₀ (single s)) := by
  rw [← fwdRec_fst_eq]
  exact InversePair.ptAt_trans _ (b.2 _) _ _

/-- **The higher coordinates of a pointed inverse image are independent of the singleton points.** -/
theorem hcoord_reindex_indep (h : NatGrade.push d b₀ I = J) {b b' : FwdOb P I} (hb : hcoord b = hcoord b') :
    hcoord (reindexOb' d b₀ h b) = hcoord (reindexOb' d b₀ h b') :=
  hcoord_congr fun p => by
    rw [cmpLabel_reindexOb', cmpLabel_reindexOb', cmpLabel_of_hcoord hb]

/-- **The arrow labels of a pointed inverse image are independent of the singleton points**: they
depend only on the source higher coordinates and the label coordinates. -/
theorem outCoord_reindex_indep (h : NatGrade.push d b₀ I = J) {f f' : FwdMor P I}
    (hs : hcoord f.srcOb = hcoord f'.srcOb) (hl : outCoord f = outCoord f') :
    outCoord (reindexMor' d b₀ h f) = outCoord (reindexMor' d b₀ h f') := by
  have ht : hcoord f.tgtOb = hcoord f'.tgtOb := funext fun T => by
    rw [hcoord_tgt, hcoord_tgt, hs, show (outCoord f).2 T = (outCoord f').2 T from congrFun (congrArg Prod.snd hl) T]
  have hsrc := hcoord_reindex_indep d h hs
  have htgt := hcoord_reindex_indep d h ht
  refine Prod.ext (funext fun t => ?_) (funext fun T => ?_)
  · change P.labelAt _ _ = P.labelAt _ _
    rw [labelAt_mcast _ ((reindexMor' d b₀ h f).comp_grade (single t)) (mu_single' t),
      labelAt_mcast _ ((reindexMor' d b₀ h f').comp_grade (single t)) (mu_single' t)]
    refine congrArg (mcast _) ?_
    change (reindexMor' d b₀ h f).compLabel (single t) = (reindexMor' d b₀ h f').compLabel (single t)
    rw [compLabel_reindexMor', compLabel_reindexMor', compLabel_eq, compLabel_eq, LabT_eq_LF, LabT_eq_LF,
      InvLabT_eq_HF, InvLabT_eq_HF]
    have e1 : (show ObCoordT P I from toSp (show EnrOb P I from f.srcOb)).2 =
        (show ObCoordT P I from toSp (show EnrOb P I from f'.srcOb)).2 := funext fun T => congrFun hs T
    have e2 : (show ObCoordT P I from toSp (show EnrOb P I from f.tgtOb)).2 =
        (show ObCoordT P I from toSp (show EnrOb P I from f'.tgtOb)).2 := funext fun T => congrFun ht T
    simp only [LF, HF, e1, e2, show (outCoord f).1 = (outCoord f').1 from congrArg Prod.fst hl]
  · change (hcoord (reindexMor' d b₀ h f).srcOb T)⁻¹ * hcoord (reindexMor' d b₀ h f).tgtOb T =
      (hcoord (reindexMor' d b₀ h f').srcOb T)⁻¹ * hcoord (reindexMor' d b₀ h f').tgtOb T
    exact congrArg₂ (fun x y => x⁻¹ * y) (congrFun hsrc T) (congrFun htgt T)

end Reindex

end InversePair

end StableAdams.SectionedFibrationClassification
