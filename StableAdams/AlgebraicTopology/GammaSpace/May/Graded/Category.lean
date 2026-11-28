module

public import StableAdams.CategoryTheory.Monoidal.Permutative.GradedTopological
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Coordinates
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.MorphismMonoid
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Tensor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The forward May category of a graded topological permutative category

For a graded topological permutative category `𝒜`, an invertible arrow into a fixed object of
grade `k` is the same as a unit of `G_k`; an arrow between fixed objects is a label carrying
one to the other. Combined with the coordinates of May's category, this gives the canonical
setwise description `Ob 𝒜_I(𝐧) ≅ X^I × G_I^+`, `Mor 𝒜_I(𝐧) ≅ X_I × G_I`, with higher object
coordinate `h_T = γ_T⁻¹`.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

namespace GradedTPC

variable (P : GradedTPC.{u})

/-- The label of an arrow, read in a grade known to be its own. -/
def labelAt (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) : P.G k := e ▸ P.label m

lemma labelAt_eq (m : P.Mor) {k : ℕ} {x : P.X k} {a : P.G k}
    (hm : P.morEquiv m = ⟨k, show KSpace (P.X k × P.G k) from (x, a)⟩) (e : P.morGrade m = k) :
    P.labelAt m e = a := by
  unfold labelAt label morGrade at *
  revert e
  rw [hm]
  intro e
  rfl

/-- **Invertible arrows are exactly the arrows with unit labels.** -/
theorem isInvVal_iff_isUnit (m : P.Mor) {i : ℕ} {x : P.X i} {a : P.G i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.X i × P.G i) from (x, a)⟩) :
    IsInvVal (P := P.toPermCat) m ↔ IsUnit a := by
  constructor
  · rintro ⟨m', h₁, h₂, e₁, e₂⟩
    obtain ⟨i', x', a', hm'⟩ := P.exists_coords m'
    have hst : (⟨i, P.act i x a⟩ : Σ j, P.X j) = ⟨i', x'⟩ := by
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
  · rintro ⟨u, rfl⟩
    let m' := P.mkMor i (P.act i x u) (↑u⁻¹ : P.G i)
    have hm' := P.morEquiv_mkMor i (P.act i x u) (↑u⁻¹ : P.G i)
    have h₁ : P.tgt m = P.src m' :=
      P.obEquiv.injective ((P.obEquiv_tgt' m hm).trans (P.obEquiv_src' m' hm').symm)
    have h₂ : P.tgt m' = P.src m := P.obEquiv.injective ((P.obEquiv_tgt' m' hm').trans (by
      rw [P.obEquiv_src' m hm, ← P.act_mul, Units.mul_inv, P.act_one]))
    refine ⟨m', h₁, h₂, P.morEquiv.injective ?_, P.morEquiv.injective ?_⟩
    · rw [P.morEquiv_comp' m m' h₁ hm hm', P.morEquiv_ident' _ (P.obEquiv_src' m hm),
        Units.mul_inv]
    · rw [P.morEquiv_comp' m' m h₂ hm' hm, P.morEquiv_ident' _ (P.obEquiv_tgt' m hm),
        Units.inv_mul]

lemma morGrade_eq_of_tgt {m : P.Mor} {k : ℕ} {w : P.X k} (h : P.obEquiv (P.tgt m) = ⟨k, w⟩) :
    P.morGrade m = k := (P.grade_tgt m).symm.trans (congrArg Sigma.fst h)

lemma isUnit_labelAt {m : P.Mor} {k : ℕ} {w : P.X k}
    (h : P.obEquiv (P.tgt m) = ⟨k, w⟩) (hm : IsInvVal (P := P.toPermCat) m) :
    IsUnit (P.labelAt m (P.morGrade_eq_of_tgt h)) := by
  obtain ⟨i, x, a, hc⟩ := P.exists_coords m
  have h' := (P.obEquiv_tgt' m hc).symm.trans h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h'
  rw [P.labelAt_eq m hc]
  exact (P.isInvVal_iff_isUnit m hc).1 hm

/-- The invertible arrow `(w h, h⁻¹) : w h → w` of a unit `h`. -/
def invFunAux (k : ℕ) (w : P.X k) (u : (P.G k)ˣ) :
    {m : P.Mor // P.obEquiv (P.tgt m) = ⟨k, w⟩ ∧ IsInvVal (P := P.toPermCat) m} :=
  ⟨P.mkMor k (P.act k w u) (↑u⁻¹ : P.G k),
    by rw [P.obEquiv_tgt' _ (P.morEquiv_mkMor _ _ _), ← P.act_mul, Units.mul_inv, P.act_one],
    (P.isInvVal_iff_isUnit _ (P.morEquiv_mkMor _ _ _)).2 (Units.isUnit _)⟩

/-- **Invertible arrows into a fixed object of grade `k` are the units of `G_k`**, via the
inverse `h = g⁻¹` of the label; the arrow is then `(w h, h⁻¹) : w h → w`. -/
noncomputable def invArrowsEquiv (k : ℕ) (w : P.X k) :
    {m : P.Mor // P.obEquiv (P.tgt m) = ⟨k, w⟩ ∧ IsInvVal (P := P.toPermCat) m} ≃ (P.G k)ˣ where
  toFun m := (P.isUnit_labelAt m.2.1 m.2.2).unit⁻¹
  invFun u := P.invFunAux k w u
  left_inv m := by
    obtain ⟨m, h, hm⟩ := m
    obtain ⟨i, x, a, hc⟩ := P.exists_coords m
    have h' := (P.obEquiv_tgt' m hc).symm.trans h
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 h'
    obtain rfl := eq_of_heq hx
    have hu : ((P.isUnit_labelAt h hm).unit : P.G i) = a := by
      rw [IsUnit.unit_spec, P.labelAt_eq m hc]
    refine Subtype.ext (P.morEquiv.injective ?_)
    change P.morEquiv (P.mkMor i (P.act i (P.act i x a) ↑(P.isUnit_labelAt h hm).unit⁻¹)
      ↑(P.isUnit_labelAt h hm).unit⁻¹⁻¹) = _
    generalize (P.isUnit_labelAt h hm).unit = u at hu ⊢
    subst hu
    rw [P.morEquiv_mkMor, hc, inv_inv, ← P.act_mul, Units.mul_inv, P.act_one]
  right_inv u := by
    have hv : ((P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit : P.G k) =
        ↑u⁻¹ := by
      rw [IsUnit.unit_spec]; exact P.labelAt_eq _ (P.morEquiv_mkMor _ _ _) _
    change (P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit⁻¹ = u
    rw [show (P.isUnit_labelAt (P.invFunAux k w u).2.1 (P.invFunAux k w u).2.2).unit = u⁻¹ from
      Units.ext hv, inv_inv]

lemma grade_tensorFam {ι : Type*} (x : ι → P.Obj) :
    ∀ l : List ι, P.grade (Shuffle.tensorFam x l) = (l.map fun t => P.grade (x t)).sum
  | [] => P.grade_unit
  | k :: l => by
    change P.grade (P.tensorOb (x k) (Shuffle.tensorFam x l)) = _
    rw [P.grade_tensorOb, grade_tensorFam x l, List.map_cons, List.sum_cons]

/-- Invertible arrows into `w` are the units of `G_{|w|}`. -/
noncomputable def invArrowsToEquiv (w : P.Ob) :
    {m : P.Mor // P.tgt m = w ∧ IsInvVal (P := P.toPermCat) m} ≃ (P.G (P.grade w))ˣ :=
  (Equiv.subtypeEquivRight fun _ => and_congr_left' P.obEquiv.injective.eq_iff.symm).trans
    (P.invArrowsEquiv (P.grade w) (P.obEquiv w).2)

end GradedTPC

/-! ### Ranks -/

variable {n : ℕ}

/-- The grade `I` on `{0, …, n}` extending a tuple of ranks by `I 0 = 0`. -/
def extGrade (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) : NatGrade (Fin (n + 1)) 0 :=
  ⟨fun t => if h : t = 0 then 0 else f ⟨t, h⟩, by simp⟩

lemma extGrade_coe (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (t : {t : Fin (n + 1) // t ≠ 0}) :
    extGrade f t = f t := by
  simp [extGrade, t.2]

/-- The rank sum over a pointed subset is the sum over its increasing list of non-basepoints. -/
lemma gradeSum_extGrade (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : RigidSubset (Fin (n + 1)) 0) :
    gradeSum (extGrade f) T = ((ordList T).map f).sum := by
  rw [← List.sum_toFinset _ (ordList_nodup T), ordList, Finset.sort_toFinset]
  rw [show (∑ t ∈ T.carrier.subtype (· ≠ 0), f t) =
      ∑ t ∈ T.carrier.subtype (· ≠ 0), extGrade f (t : Fin (n + 1)) from
    Finset.sum_congr rfl fun t _ => (extGrade_coe f t).symm]
  rw [Finset.sum_subtype_eq_sum_filter, gradeSum]
  refine (Finset.sum_filter_of_ne (f := fun t => extGrade f t) (p := fun t : Fin (n + 1) => t ≠ 0)
    fun t _ ht h0 => ht ?_).symm
  rw [h0]; exact (extGrade f).2

namespace GradedTPC

variable (P : GradedTPC.{u})

/-- The grade of an ordered tensor is the rank sum. -/
lemma grade_sectionObj (x : {t : Fin (n + 1) // t ≠ 0} → P.Obj) (T : RigidSubset (Fin (n + 1)) 0) :
    P.grade ((sectionObj (P := P.toPermCat) x).ob T) = gradeSum (extGrade fun t => P.grade (x t)) T := by
  rw [gradeSum_extGrade]
  exact P.grade_tensorFam x (ordList T)

variable (n)

/-- Setwise coordinates `∐_I X^I × G_I^+` of the objects of the forward May category. -/
def GradedObCoord : Type u :=
  Σ f : ({t : Fin (n + 1) // t ≠ 0} → ℕ),
    (∀ t, P.X (f t)) × (∀ T : HigherSubsets n, (P.G (gradeSum (extGrade f) T.1))ˣ)

/-- Reorganization: a family of graded points is its tuple of ranks and points. -/
def sigmaFamEquiv (F : ({t : Fin (n + 1) // t ≠ 0} → ℕ) → Type u) :
    (Σ y : {t : Fin (n + 1) // t ≠ 0} → Σ i, P.X i, F fun t => (y t).1) ≃
      Σ f : ({t : Fin (n + 1) // t ≠ 0} → ℕ), (∀ t, P.X (f t)) × F f where
  toFun p := ⟨fun t => (p.1 t).1, fun t => (p.1 t).2, p.2⟩
  invFun q := ⟨fun t => ⟨q.1 t, q.2.1 t⟩, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting the coordinate data of May objects into the singleton family and the higher
invertible arrows. -/
def mayCoordSplit :
    MayCoord P.toPermCat (Fin (n + 1)) 0 ≃
      Σ x : {t : Fin (n + 1) // t ≠ 0} → P.Ob, ∀ T : {T : RigidSubset (Fin (n + 1)) 0 // 2 ≤ T.deg},
        {m : P.Mor // P.tgt m = (sectionObj (P := P.toPermCat) x).ob T.1 ∧
          IsInvVal (P := P.toPermCat) m} where
  toFun c := ⟨c.1.1, fun T => ⟨c.1.2 T, c.2 T⟩⟩
  invFun p := ⟨(p.1, fun T => (p.2 T).1), fun T => (p.2 T).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The canonical setwise description of the objects of the forward May category**:
`Ob 𝒜(𝐧) ≅ ∐_I X^I × G_I^+`. The rank tuple is `I_t = |a_{{0,t}}|`, the singleton coordinate is
`x_t = a_{{0,t}}`, and the higher coordinate is `h_T = γ_T⁻¹`, the inverse label of the ordered
forward comparison `γ_T : a_T → ⊗_{t ∈ T∖0} x_t`. -/
noncomputable def gradedMayObjEquiv : MayObj P.toPermCat (Fin (n + 1)) 0 ≃ P.GradedObCoord n :=
  mayObjCoordEquiv.trans <| (P.mayCoordSplit n).trans <|
    (Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => P.invArrowsToEquiv _).trans <|
      (Equiv.sigmaCongr (Equiv.arrowCongr (Equiv.refl _) P.obEquiv.toEquiv) fun x =>
        Equiv.piCongrRight fun T : HigherSubsets n => Equiv.cast
          (congrArg (fun i => (P.G i)ˣ) (P.grade_sectionObj x T.1))).trans <|
        P.sigmaFamEquiv n fun f => ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade f) T.1))ˣ

lemma gradedMayObjEquiv_rank (a : MayObj P.toPermCat (Fin (n + 1)) 0) (t : {t : Fin (n + 1) // t ≠ 0}) :
    (P.gradedMayObjEquiv n a).1 t = P.grade (a.ob (single t)) := rfl

lemma gradedMayObjEquiv_point (a : MayObj P.toPermCat (Fin (n + 1)) 0) (t : {t : Fin (n + 1) // t ≠ 0}) :
    (P.gradedMayObjEquiv n a).2.1 t = (P.obEquiv (a.ob (single t))).2 := rfl

end GradedTPC

namespace GradedTPC

variable (P : GradedTPC.{u})

/-! ### Arrows out of a May object -/

/-- Transport of units along an equality of grades. -/
def ucast {i j : ℕ} (e : i = j) (v : (P.G i)ˣ) : (P.G j)ˣ := e ▸ v

lemma ucast_trans {i j k : ℕ} (e₁ : i = j) (e₂ : j = k) (v : (P.G i)ˣ) :
    P.ucast e₂ (P.ucast e₁ v) = P.ucast (e₁.trans e₂) v := by subst e₁ e₂; rfl

@[simp] lemma ucast_rfl {i : ℕ} (e : i = i) (v : (P.G i)ˣ) : P.ucast e v = v := rfl

lemma ucast_mul {i j : ℕ} (e : i = j) (v w : (P.G i)ˣ) :
    P.ucast e (v * w) = P.ucast e v * P.ucast e w := by subst e; rfl

/-- Two arrows with the same source and the same label are equal. -/
lemma eq_of_src_labelAt {m m' : P.Mor} (hs : P.src m = P.src m') {k : ℕ} (e : P.morGrade m = k)
    (e' : P.morGrade m' = k) (hl : P.labelAt m e = P.labelAt m' e') : m = m' := by
  obtain ⟨i, x, a, hc⟩ := P.exists_coords m
  obtain ⟨i', x', a', hc'⟩ := P.exists_coords m'
  have h := (P.obEquiv_src' m hc).symm.trans ((congrArg P.obEquiv hs).trans (P.obEquiv_src' m' hc'))
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hx
  have hi : i = k := (congrArg Sigma.fst hc).symm.trans e
  subst hi
  rw [P.labelAt_eq m hc, P.labelAt_eq m' hc'] at hl
  subst hl
  exact P.morEquiv.injective (hc.trans hc'.symm)

/-- Coordinates of invertible arrows into equal objects agree up to the grade transport. -/
lemma invArrowsToEquiv_congr {w w' : P.Ob} (hw : w = w')
    (m : {m : P.Mor // P.tgt m = w ∧ IsInvVal (P := P.toPermCat) m})
    (m' : {m : P.Mor // P.tgt m = w' ∧ IsInvVal (P := P.toPermCat) m}) :
    m.1 = m'.1 ↔ P.ucast (congrArg P.grade hw) (P.invArrowsToEquiv w m) = P.invArrowsToEquiv w' m' := by
  subst hw
  exact ⟨fun h => by rw [Subtype.ext h]; rfl, fun h => congrArg Subtype.val ((P.invArrowsToEquiv w).injective h)⟩

variable {n : ℕ}

/-- The grades `|(J(P a))_T|` of a May object. -/
noncomputable def ρ (a : MayObj P.toPermCat (Fin (n + 1)) 0) (T : RigidSubset (Fin (n + 1)) 0) : ℕ :=
  P.grade ((sectionObj ((restriction P.toPermCat (Fin (n + 1)) 0).obj a)).ob T)

/-- The higher coordinate `h_T = γ_T⁻¹` of a May object. -/
noncomputable def hcoord (a : MayObj P.toPermCat (Fin (n + 1)) 0) (T : HigherSubsets n) :
    (P.G (P.ρ a T.1))ˣ :=
  P.invArrowsToEquiv _ ⟨((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
    ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
    @isInvVal_of_isIso _ _ _ _ (isIso_gammaApp a T.1)⟩

/-- Total arrows of May's category with a given source. -/
def MayOut (a : MayObj P.toPermCat (Fin (n + 1)) 0) : Type u :=
  {f : MayArr P.toPermCat (Fin (n + 1)) 0 // f.src = a}

variable {P}

lemma morGrade_cv {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a)
    (t : {t : Fin (n + 1) // t ≠ 0}) : P.morGrade (f.1.cv (single t)) = P.grade (a.ob (single t)) :=
  (P.grade_src _).symm.trans (by rw [MayArr.src_cv, f.2])

lemma grade_tgt_single {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a)
    (t : {t : Fin (n + 1) // t ≠ 0}) :
    P.grade (f.1.tgt.ob (single t)) = P.grade (a.ob (single t)) := by
  rw [← MayArr.tgt_cv, P.grade_tgt]; exact morGrade_cv f t

lemma ρ_tgt {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a) (T : RigidSubset (Fin (n + 1)) 0) :
    P.ρ f.1.tgt T = P.ρ a T := by
  unfold ρ
  rw [P.grade_sectionObj, P.grade_sectionObj]
  exact congrArg (fun I => gradeSum (extGrade I) T) (funext fun t => grade_tgt_single f t)

variable (P)

/-- The coordinates `(g, k)` of a total arrow out of `a`: the singleton labels and the higher
increments `k_T = h_T⁻¹ h'_T`. -/
noncomputable def outCoord {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a) :
    (∀ t : {t : Fin (n + 1) // t ≠ 0}, P.G (P.grade (a.ob (single t)))) ×
      (∀ T : HigherSubsets n, (P.G (P.ρ a T.1))ˣ) :=
  (fun t => P.labelAt (f.1.cv (single t)) (morGrade_cv f t),
    fun T => (P.hcoord a T)⁻¹ * P.ucast (ρ_tgt f T.1) (P.hcoord f.1.tgt T))

/-- A total arrow out of `a` is determined by its singleton labels and higher increments. -/
theorem outCoord_injective (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    Function.Injective (P.outCoord (a := a)) := by
  rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
  have hg := congrArg Prod.fst h
  have hk := congrArg Prod.snd h
  have hm : ∀ t, f.cv (single t) = f'.cv (single t) := fun t =>
    P.eq_of_src_labelAt (by rw [MayArr.src_cv, MayArr.src_cv, hf, hf']) _ _ (congrFun hg t)
  have hPb : (restriction P.toPermCat (Fin (n + 1)) 0).obj f.tgt =
      (restriction P.toPermCat (Fin (n + 1)) 0).obj f'.tgt := funext fun t => by
    change f.tgt.ob (single t) = f'.tgt.ob (single t)
    rw [← MayArr.tgt_cv, ← MayArr.tgt_cv, hm t]
  have htgt : f.tgt = f'.tgt := by
    refine mayObjCoordEquiv.injective (Subtype.ext (Prod.ext hPb (funext fun T => ?_)))
    have hT := mul_left_cancel (congrFun hk T)
    have hw : (sectionObj ((restriction P.toPermCat (Fin (n + 1)) 0).obj f.tgt)).ob T.1 =
        (sectionObj ((restriction P.toPermCat (Fin (n + 1)) 0).obj f'.tgt)).ob T.1 :=
      congrArg (fun x => (sectionObj x).ob T.1) hPb
    refine (P.invArrowsToEquiv_congr hw ⟨_, ((gammaApp f.tgt T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
      @isInvVal_of_isIso _ _ _ _ (isIso_gammaApp f.tgt T.1)⟩
      ⟨_, ((gammaApp f'.tgt T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
      @isInvVal_of_isIso _ _ _ _ (isIso_gammaApp f'.tgt T.1)⟩).2 ?_
    have := congrArg (P.ucast (ρ_tgt ⟨f', hf'⟩ T.1).symm) hT
    rw [P.ucast_trans, P.ucast_trans] at this
    exact this
  obtain ⟨s, t, α⟩ := f
  obtain ⟨s', t', α'⟩ := f'
  dsimp only at hf hf' htgt
  subst hf hf' htgt
  exact Subtype.ext (congrArg (MayArr.mk _ _)
    ((mayEquivalence P.toPermCat (Fin (n + 1)) 0).fullyFaithfulFunctor.map_injective
      (funext fun x => ArrowCat.hom_ext (hm x))))

/-- Every singleton label family and higher increment family occurs, with target
coordinates `(x g, h k)`. -/
theorem outCoord_surjective (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    Function.Surjective (P.outCoord (a := a)) := by
  rintro ⟨g, k⟩
  let m : ∀ t : {t : Fin (n + 1) // t ≠ 0}, P.Mor := fun t =>
    P.mkMor (P.grade (a.ob (single t))) (P.obEquiv (a.ob (single t))).2 (g t)
  have hm : ∀ t, P.morEquiv (m t) = ⟨P.grade (a.ob (single t)), show KSpace (P.X _ × P.G _) from
      ((P.obEquiv (a.ob (single t))).2, g t)⟩ := fun t => P.morEquiv_mkMor _ _ _
  have hsrc : ∀ t, P.src (m t) = a.ob (single t) := fun t =>
    P.obEquiv.injective (P.obEquiv_src' _ (hm t))
  let x' : {t : Fin (n + 1) // t ≠ 0} → P.Ob := fun t => P.tgt (m t)
  have hgx : ∀ t, P.grade (x' t) = P.grade (a.ob (single t)) := fun t =>
    (P.grade_tgt _).trans (congrArg Sigma.fst (hm t))
  have eρ : ∀ T, P.ρ a T = P.grade ((sectionObj (P := P.toPermCat) x').ob T) := fun T => by
    unfold ρ
    rw [P.grade_sectionObj, P.grade_sectionObj]
    exact congrArg (fun I => gradeSum (extGrade I) T) (funext fun t => (hgx t).symm)
  let γ' : ∀ T : HigherSubsets n, {m : P.Mor // P.tgt m = (sectionObj (P := P.toPermCat) x').ob T.1 ∧
      IsInvVal (P := P.toPermCat) m} := fun T =>
    (P.invArrowsToEquiv _).symm (P.ucast (eρ T.1) (P.hcoord a T * k T))
  let c' : MayCoord P.toPermCat (Fin (n + 1)) 0 := ⟨(x', fun T => (γ' T).1), fun T => (γ' T).2⟩
  let b := mayObjCoordEquiv.symm c'
  have hb : mayObjCoordEquiv b = c' := mayObjCoordEquiv.apply_symm_apply c'
  have hbx : ∀ t, b.ob (single t) = x' t := fun t => congrFun (congrArg (fun c => c.1.1) hb) t
  have hbγ : ∀ T : HigherSubsets n, ((gammaApp b T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val = (γ' T).1 :=
    fun T => congrFun (congrArg (fun c => c.1.2) hb) T
  let φ : (restriction P.toPermCat (Fin (n + 1)) 0).obj a ⟶ (restriction P.toPermCat (Fin (n + 1)) 0).obj b :=
    fun t => ⟨m t, hsrc t, (hbx t).symm⟩
  let α := (mayEquivalence P.toPermCat (Fin (n + 1)) 0).fullyFaithfulFunctor.preimage φ
  have hα : (restriction P.toPermCat (Fin (n + 1)) 0).map α = φ :=
    (mayEquivalence P.toPermCat (Fin (n + 1)) 0).fullyFaithfulFunctor.map_preimage φ
  refine ⟨⟨⟨a, b, α⟩, rfl⟩, Prod.ext (funext fun t => ?_) (funext fun T => ?_)⟩
  · have hv : P.morEquiv (((α : MayObj.Hom a b).app (single t) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
        ⟨P.grade (a.ob (single t)), show KSpace (P.X _ × P.G _) from
          ((P.obEquiv (a.ob (single t))).2, g t)⟩ := by
      rw [show (((α : MayObj.Hom a b).app (single t) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = m t from
        congrArg (fun ψ => ((ψ t : _ ⟶ _) : ArrowCat.Hom _ _ _).val) hα, hm t]
    exact P.labelAt_eq _ hv _
  · have hw : (sectionObj ((restriction P.toPermCat (Fin (n + 1)) 0).obj b)).ob T.1 =
        (sectionObj (P := P.toPermCat) x').ob T.1 :=
      congrArg (fun x => (sectionObj x).ob T.1) (funext hbx)
    have h₁ := (P.invArrowsToEquiv_congr hw ⟨_, ((gammaApp b T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
      @isInvVal_of_isIso _ _ _ _ (isIso_gammaApp b T.1)⟩ (γ' T)).1 (hbγ T)
    rw [Equiv.apply_symm_apply] at h₁
    have h₂ : P.ucast (ρ_tgt (P := P) ⟨⟨a, b, α⟩, rfl⟩ T.1) (P.hcoord b T) = P.hcoord a T * k T := by
      have := congrArg (P.ucast (eρ T.1).symm) h₁
      rw [P.ucast_trans, P.ucast_trans] at this
      exact this
    change (P.hcoord a T)⁻¹ * P.ucast _ (P.hcoord b T) = k T
    rw [h₂, inv_mul_cancel_left]

/-- **Total arrows out of a May object are its singleton labels and higher increments**:
`{f | src f = a} ≅ G^I × G_I^+` (as sets), the target having coordinates `(x g, h k)`. -/
noncomputable def mayOutEquiv (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    P.MayOut a ≃ (∀ t : {t : Fin (n + 1) // t ≠ 0}, P.G (P.grade (a.ob (single t)))) ×
      (∀ T : HigherSubsets n, (P.G (P.ρ a T.1))ˣ) :=
  Equiv.ofBijective _ ⟨P.outCoord_injective a, P.outCoord_surjective a⟩

/-- The target of an arrow is the source point acted on by the label. -/
lemma obEquiv_tgt_of_src (m : P.Mor) {k : ℕ} {z : P.X k} (hs : P.obEquiv (P.src m) = ⟨k, z⟩)
    (e : P.morGrade m = k) : P.obEquiv (P.tgt m) = ⟨k, P.act k z (P.labelAt m e)⟩ := by
  obtain ⟨i, x, l, hc⟩ := P.exists_coords m
  have h := (P.obEquiv_src' m hc).symm.trans hs
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hx
  rw [P.labelAt_eq m hc, P.obEquiv_tgt' m hc]

/-- **Singleton labels act on the singleton coordinates**: `y_t = x_t g_t`. -/
theorem outCoord_tgt_point {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a)
    (t : {t : Fin (n + 1) // t ≠ 0}) :
    P.obEquiv (f.1.tgt.ob (single t)) =
      ⟨P.grade (a.ob (single t)), P.act _ (P.obEquiv (a.ob (single t))).2 ((P.outCoord f).1 t)⟩ := by
  rw [← MayArr.tgt_cv]
  exact P.obEquiv_tgt_of_src _ (by rw [MayArr.src_cv, f.2]; rfl) _

variable (n)

/-- Setwise coordinates `∐_I X_I × G_I` of total arrows, with `X_I = X^I × G_I^+` and
`G_I = G^I × G_I^+`. -/
def GradedMorCoord : Type u :=
  Σ f : ({t : Fin (n + 1) // t ≠ 0} → ℕ),
    ((∀ t, P.X (f t)) × (∀ T : HigherSubsets n, (P.G (gradeSum (extGrade f) T.1))ˣ)) ×
      ((∀ t, P.G (f t)) × (∀ T : HigherSubsets n, (P.G (gradeSum (extGrade f) T.1))ˣ))

lemma ρ_eq (a : MayObj P.toPermCat (Fin (n + 1)) 0) (T : RigidSubset (Fin (n + 1)) 0) :
    P.ρ a T = gradeSum (extGrade (P.gradedMayObjEquiv n a).1) T :=
  P.grade_sectionObj _ T

/-- **The canonical setwise description of total arrows**: `Mor 𝒜(𝐧) ≅ ∐_I X_I × G_I`. An arrow
is its source `(x, h)` with singleton labels `g` and higher increments `k`; its target is
`(x g, h k)` (`outCoord_tgt_point` for the singleton coordinates). -/
noncomputable def gradedMayMorEquiv : MayArr P.toPermCat (Fin (n + 1)) 0 ≃ P.GradedMorCoord n :=
  (Equiv.sigmaFiberEquiv (MayArr.src (P := P.toPermCat) (A := Fin (n + 1)) (a₀ := 0))).symm.trans <|
    (Equiv.sigmaCongrRight fun a => (P.mayOutEquiv a).trans <|
      Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun T => Equiv.cast
        (congrArg (fun i => (P.G i)ˣ) (P.ρ_eq n a T.1)))).trans <|
      (Equiv.sigmaCongrLeft (β := fun c : P.GradedObCoord n =>
        (∀ t, P.G (c.1 t)) × (∀ T : HigherSubsets n, (P.G (gradeSum (extGrade c.1) T.1))ˣ))
        (P.gradedMayObjEquiv n)).trans
      { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-! ### Identities and composition in coordinates -/

variable {n}

/-- Transport of labels along an equality of grades. -/
def gcast {i j : ℕ} (e : i = j) (g : P.G i) : P.G j := e ▸ g

lemma labelAt_trans (m : P.Mor) {k k' : ℕ} (e : P.morGrade m = k) (h : k = k') :
    P.labelAt m (e.trans h) = P.gcast h (P.labelAt m e) := by subst h; rfl

lemma labelAt_congr {m m' : P.Mor} (hm : m = m') {k : ℕ} (e : P.morGrade m = k)
    (e' : P.morGrade m' = k) : P.labelAt m e = P.labelAt m' e' := by subst hm; rfl

lemma labelAt_ident (b : P.Ob) (e : P.morGrade (P.ident b) = P.grade b) :
    P.labelAt (P.ident b) e = 1 :=
  P.labelAt_eq _ (P.morEquiv_ident' b rfl) e

lemma labelAt_comp (m m' : P.Mor) (h : P.tgt m = P.src m') {k : ℕ} (e : P.morGrade m = k)
    (e' : P.morGrade m' = k) (e'' : P.morGrade (P.comp m m' h) = k) :
    P.labelAt (P.comp m m' h) e'' = P.labelAt m e * P.labelAt m' e' := by
  obtain ⟨i, x, l, hc⟩ := P.exists_coords m
  obtain ⟨i', y, l', hc'⟩ := P.exists_coords m'
  have hst := (P.obEquiv_tgt' m hc).symm.trans ((congrArg P.obEquiv h).trans (P.obEquiv_src' m' hc'))
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hst
  obtain rfl := eq_of_heq hy
  have hi : i = k := (congrArg Sigma.fst hc).symm.trans e
  subst hi
  rw [P.labelAt_eq _ (P.morEquiv_comp' m m' h hc hc'), P.labelAt_eq m hc, P.labelAt_eq m' hc']

/-- **Identities have trivial coordinates.** -/
theorem outCoord_ident (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    P.outCoord (⟨MayArr.ident a, rfl⟩ : P.MayOut a) = (fun _ => 1, fun _ => 1) := by
  refine Prod.ext (funext fun t => P.labelAt_ident _ _) (funext fun T => ?_)
  change (P.hcoord a T)⁻¹ * P.ucast _ (P.hcoord a T) = 1
  rw [P.ucast_rfl, inv_mul_cancel]

/-- **Composition multiplies coordinates**: singleton labels multiply and higher increments
multiply (`(g, k)(g', k') = (g g', k k')`). -/
theorem outCoord_comp {a : MayObj P.toPermCat (Fin (n + 1)) 0} (f : P.MayOut a) (f' : P.MayOut f.1.tgt) :
    P.outCoord (⟨MayArr.comp f.1 f'.1 f'.2.symm, f.2⟩ : P.MayOut a) =
      (fun t => (P.outCoord f).1 t * P.gcast (grade_tgt_single f t) ((P.outCoord f').1 t),
        fun T => (P.outCoord f).2 T * P.ucast (ρ_tgt f T.1) ((P.outCoord f').2 T)) := by
  refine Prod.ext (funext fun t => ?_) (funext fun T => ?_)
  · change P.labelAt ((MayArr.comp f.1 f'.1 f'.2.symm).cv (single t)) _ = _
    have e₁ := morGrade_cv f t
    have e₂ : P.morGrade (f'.1.cv (single t)) = P.grade (a.ob (single t)) :=
      (morGrade_cv f' t).trans (grade_tgt_single f t)
    refine (P.labelAt_congr (MayArr.cv_comp f.1 f'.1 f'.2.symm (single t)) _
      ((P.grade_src _).symm.trans (by rw [P.src_comp, MayArr.src_cv, f.2]))).trans ?_
    rw [P.labelAt_comp _ _ _ e₁ e₂]
    change _ = P.labelAt _ e₁ * P.gcast _ (P.labelAt _ (morGrade_cv f' t))
    rw [← P.labelAt_trans]
  · change (P.hcoord a T)⁻¹ * P.ucast _ (P.hcoord f'.1.tgt T) =
      ((P.hcoord a T)⁻¹ * P.ucast (ρ_tgt f T.1) (P.hcoord f.1.tgt T)) *
        P.ucast (ρ_tgt f T.1) ((P.hcoord f.1.tgt T)⁻¹ * P.ucast (ρ_tgt f' T.1) (P.hcoord f'.1.tgt T))
    rw [P.ucast_mul, P.ucast_trans, mul_assoc, ← mul_assoc (P.ucast _ _)]
    have hinv : P.ucast (ρ_tgt f T.1) (P.hcoord f.1.tgt T) * P.ucast (ρ_tgt f T.1) (P.hcoord f.1.tgt T)⁻¹ = 1 := by
      rw [← P.ucast_mul, mul_inv_cancel]; generalize ρ_tgt f T.1 = e; revert e
      rw [P.ρ_tgt f T.1]; intro e; rfl
    rw [hinv, one_mul]

end GradedTPC

end StableAdams.SectionedFibrationClassification
