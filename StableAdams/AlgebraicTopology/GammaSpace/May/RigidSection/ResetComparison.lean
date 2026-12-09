module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.ToFixedSmashData
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLiftRetraction
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward reset versus the coordinate reset `resetMayF`

For a graded topological permutative category `P` with constant symmetry labels and pointed labels,
`toFixedSmash hC hpt` has the same underlying permutative category, so the forward reset
`InversePair.resetFwd R` (subset object reset to the grade basepoint exactly when the subset
contains a positive-grade singleton outside `R`; every comparison label kept) acts on the same
coherent May records as the coordinate reset `resetMayF` (singleton
coordinates outside `R` set to the basepoint, higher coordinates kept), which additionally uses the
value-unit inversion condition `hV` to have a coordinate homeomorphism.

* `sameLabel_itVal_resetFwd`, `sameLabel_gamma_resetFwd`: the forward reset keeps the labels of all
  iterated forward comparisons `γ_T`.
* `resetRigid R a`: the forward reset of an `S`-rigid object of rank `I`, an `R`-rigid object.
* **`obC_resetRigid`**: its coordinates are the coordinate retraction of those of `a`.
* **`resetMayF_obMap`**: on rigid sections, wherever both are defined (constant symmetry, pointed
  labels, value-unit inversion), `resetMayF S R` on objects *is* the forward reset `r_R`.

The forward reset itself is used without any of these
extra hypotheses; they enter only this comparison.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  CategoryTheory StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P)

section Labels

variable {A : Type} [DecidableEq A] {a₀ : A} {J : NatGrade A a₀}

/-- **The forward reset keeps the labels of every iterated forward comparison.** -/
theorem sameLabel_itVal_resetFwd (R : RigidSubset A a₀) (b : FwdOb (toFixedSmash hC hpt) J) :
    ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
      (toFixedSmash hC hpt).SameLabel (itVal (resetFwd R b).1 l h) (itVal b.1 l h)
  | [], h => by
    rw [itVal_nil, itVal_nil]
    exact FixedSmashData.sameLabel_ident (grade_resetOb R b _)
  | s :: l, h => by
    rw [itVal_cons, itVal_cons]
    exact FixedSmashData.sameLabel_comp _ _ (sameLabel_newCmp b.1 (resetOb R b) (grade_resetOb R b) _ _ _).symm
      (FixedSmashData.sameLabel_tensorMor (FixedSmashData.sameLabel_ident (grade_resetOb R b _))
        (sameLabel_itVal_resetFwd R b l _))

theorem sameLabel_gamma_resetFwd [LinearOrder A] (R : RigidSubset A a₀)
    (b : FwdOb (toFixedSmash hC hpt) J) (T : RigidSubset A a₀) :
    (toFixedSmash hC hpt).SameLabel ((gammaApp (resetFwd R b).1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val
      ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  rw [gammaApp_val, gammaApp_val]
  exact sameLabel_itVal_resetFwd hC hpt R b _ _

/-- Same labels in the fixed-smash model are equal graded labels in `P`. -/
theorem sigma_of_sameLabel {m m' : P.Mor} (h : (toFixedSmash hC hpt).SameLabel m m') :
    (⟨P.morGrade m, P.label m⟩ : Σ i, P.G i) = ⟨P.morGrade m', P.label m'⟩ :=
  (congrArg (Sigma.mk (P.morGrade m)) (h.2 _ rfl h.1.symm :)).trans (P.sigma_labelAt m' _)

end Labels

section Rigid

variable {n : ℕ} (I : JJ n → ℕ)

/-- An `S`-rigid object of rank `I` as an object of the forward category. -/
def fwdOf {S : RigidSubset (Fin (n + 1)) 0} (a : rigidSet P n I S) :
    FwdOb (toFixedSmash hC hpt) (extGrade I) :=
  ⟨a.1, gradeI_of_rank hC hpt I a.1 fun t => congrFun a.2.1 t⟩

theorem eps_single_iff (R : RigidSubset (Fin (n + 1)) 0) (t : JJ n) :
    eps (extGrade I) R (single t) ↔ t.1 ∉ R.carrier ∧ 0 < I t := by
  constructor
  · rintro ⟨s, hs, hsR, hpos⟩
    rcases Finset.mem_insert.1 hs with h0 | ht
    · exfalso; exact hsR (h0 ▸ R.base_mem)
    · have := Finset.mem_singleton.1 ht
      subst this
      exact ⟨hsR, by rwa [extGrade_coe] at hpos⟩
  · rintro ⟨htR, hpos⟩
    exact ⟨t.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), htR,
      by rwa [extGrade_coe]⟩

/-- Singleton objects of the forward reset. -/
theorem obEquiv_resetFwd_single {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) (t : JJ n) :
    P.obEquiv ((resetFwd R (fwdOf hC hpt I a)).1.ob (single t)) =
      if t.1 ∈ R.carrier then P.obEquiv ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a.1).ob (single t))
      else ⟨I t, P.pt (I t)⟩ := by
  change P.obEquiv (resetOb R (fwdOf hC hpt I a) (single t)) = _
  by_cases htR : t.1 ∈ R.carrier
  · rw [ite_eq_left htR, resetOb_neg _ (fun h => ((eps_single_iff I R t).1 h).1 htR)]
    rfl
  · rw [ite_eq_right htR]
    by_cases hpos : 0 < I t
    · rw [resetOb_pos _ ((eps_single_iff I R t).2 ⟨htR, hpos⟩)]
      change P.obEquiv (P.obEquiv.symm ⟨_, P.pt _⟩) = _
      rw [Homeomorph.apply_symm_apply, mu_single, extGrade_coe]
    · have h0 : I t = 0 := by omega
      rw [resetOb_neg _ (fun h => hpos ((eps_single_iff I R t).1 h).2)]
      change P.obEquiv ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a.1).ob (single t)) = _
      have hg : P.grade ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a.1).ob (single t)) = I t :=
        congrFun a.2.1 t
      generalize hx : P.obEquiv ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a.1).ob (single t)) = x
      obtain ⟨k, v⟩ := x
      have hk : k = I t := (congrArg Sigma.fst hx).symm.trans hg
      subst hk
      have key : ∀ (k : ℕ) (_ : k = 0) (v : P.X k), (⟨k, v⟩ : Σ i, P.X i) = ⟨k, P.pt k⟩ := by
        rintro k rfl v
        haveI := P.subsingleton_X_zero
        rw [Subsingleton.elim v (P.pt 0)]
      exact key _ h0 v

/-- **The forward reset of an `S`-rigid object is `R`-rigid.** -/
theorem rigid_resetFwd {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) : RigidOb P n I R (show MayTop P.toContPermCat (Fin (n + 1)) 0 from
      (resetFwd R (fwdOf hC hpt I a)).1) := by
  refine ⟨funext fun t => ?_, fun t ht => ?_⟩
  · change P.grade (resetOb R (fwdOf hC hpt I a) (single t)) = I t
    exact (grade_resetOb R (fwdOf hC hpt I a) (single t)).trans (congrFun a.2.1 t)
  · rw [obEquiv_resetFwd_single, ite_eq_right ht]

/-- The forward reset `r_R` of an `S`-rigid object, as an `R`-rigid object. -/
def resetRigid {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) : rigidSet P n I R :=
  ⟨(resetFwd R (fwdOf hC hpt I a)).1, rigid_resetFwd hC hpt I R a⟩

variable (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))

/-- **The coordinates of the forward reset are the coordinate retraction.** -/
theorem gradedObHomeomorph_resetRigid {S : RigidSubset (Fin (n + 1)) 0}
    (R : RigidSubset (Fin (n + 1)) 0) (a : rigidSet P n I S) :
    P.gradedObHomeomorph n hV (resetRigid hC hpt I R a).1 = ⟨I, resetX n I P R (obC hV a).1⟩ := by
  refine GradedTPC.gradedObCoord_ext (fun t => ?_) (fun T => ?_)
  · refine (oc_point hV _ t).trans ((obEquiv_resetFwd_single hC hpt I R a t).trans ?_)
    change _ = (⟨I t, if t.1 ∈ R.carrier then yx P n I (obC hV a).1 t else P.pt (I t)⟩ : Σ i, P.X i)
    by_cases htR : t.1 ∈ R.carrier
    · rw [ite_eq_left htR, ite_eq_left htR]
      exact (oc_point hV a.1 t).symm.trans
        (sigma_fib_point (P := P) (P.gradedObHomeomorph n hV a.1) (oc_rank hV a.1 a.2) t).symm
    · rw [ite_eq_right htR, ite_eq_right htR]
  · refine Eq.trans ?_ (sigma_fib_higherU (P := P) (P.gradedObHomeomorph n hV a.1)
      (oc_rank hV a.1 a.2) T).symm
    apply GradedTPC.sigma_units_of_inv
    refine (P.sigma_hcoord _ T).trans ((sigma_of_sameLabel hC hpt
      (sameLabel_gamma_resetFwd hC hpt R (fwdOf hC hpt I a) T.1)).trans (P.sigma_hcoord _ T).symm)

theorem obC_resetRigid {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) :
    obC hV (resetRigid hC hpt I R a) = ⟨resetX n I P R (obC hV a).1, rigidY_resetX n I P R _⟩ :=
  Subtype.ext ((fib_congr (gradedObHomeomorph_resetRigid hC hpt I hV R a) _ rfl).trans (fib_mk _ _))

variable (hWY : IsWeakHausdorff (YP P n I)) (hWM : IsWeakHausdorff (MP P n I))

/-- **On objects, `resetMayF` is the forward reset.** -/
theorem resetMayF_obMap {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) :
    (resetMayF P I hV hpt hWY hWM S R).obMap a = resetRigid hC hpt I R a := by
  change obInv hV (yRetr n I P S R (obC hV a)) = _
  have e : (show {y // RigidY P n I R y} from yRetr n I P S R (obC hV a)) =
      obC hV (resetRigid hC hpt I R a) := (obC_resetRigid hC hpt I hV R a).symm
  rw [show yRetr n I P S R (obC hV a) = obC hV (resetRigid hC hpt I R a) from e]
  exact obInv_obC hV _

theorem resetMayF_obMap_val {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (a : rigidSet P n I S) :
    ((resetMayF P I hV hpt hWY hWM S R).obMap a).1 = (resetFwd R (fwdOf hC hpt I a)).1 :=
  congrArg Subtype.val (resetMayF_obMap hC hpt I hV hWY hWM R a)

/-! ### Arrows -/

theorem sigma_hcoord_resetFwd {J : NatGrade (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (b : FwdOb (toFixedSmash hC hpt) J) (T : HigherSubsets n) :
    (⟨P.ρ (resetFwd R b).1 T.1, P.hcoord (resetFwd R b).1 T⟩ : Σ i, (P.G i)ˣ) =
      ⟨P.ρ b.1 T.1, P.hcoord b.1 T⟩ := by
  apply GradedTPC.sigma_units_of_inv
  have h1 : (⟨P.ρ (resetFwd R b).1 T.1, Units.val (P.hcoord (resetFwd R b).1 T)⁻¹⟩ : Σ i, P.G i) =
      ⟨P.morGrade ((gammaApp (resetFwd R b).1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
        P.label ((gammaApp (resetFwd R b).1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ :=
    P.sigma_invArrowsToEquiv _ _
  have h2 : (⟨P.ρ b.1 T.1, Units.val (P.hcoord b.1 T)⁻¹⟩ : Σ i, P.G i) =
      ⟨P.morGrade ((gammaApp b.1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
        P.label ((gammaApp b.1 T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ :=
    P.sigma_invArrowsToEquiv _ _
  exact h1.trans ((sigma_of_sameLabel hC hpt (sameLabel_gamma_resetFwd hC hpt R b T.1)).trans h2.symm)

/-- An arrow of the rigid section as an arrow of the forward category. -/
def fwdMorOf {S : RigidSubset (Fin (n + 1)) 0} (f : subMor (mayCat P n) (rigidSet P n I S)) :
    FwdMor (toFixedSmash hC hpt) (extGrade I) :=
  ⟨f.1, (fwdOf hC hpt I ⟨f.1.src, f.2.1⟩).2, (fwdOf hC hpt I ⟨f.1.tgt, f.2.2⟩).2⟩

/-- The forward reset `r_R` of an `S`-rigid arrow, as an `R`-rigid arrow. -/
def resetRigidMor {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) : subMor (mayCat P n) (rigidSet P n I R) :=
  ⟨(resetMor R (fwdMorOf hC hpt I f)).1, rigid_resetFwd hC hpt I R ⟨f.1.src, f.2.1⟩,
    rigid_resetFwd hC hpt I R ⟨f.1.tgt, f.2.2⟩⟩

theorem srcR_resetRigidMor {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) :
    srcR (resetRigidMor hC hpt I R f) = resetRigid hC hpt I R (srcR f) := rfl

/-- **The arrow coordinates of the forward reset**: source coordinates retracted, labels kept. -/
theorem gradedMorHomeomorph_resetRigidMor {S : RigidSubset (Fin (n + 1)) 0}
    (R : RigidSubset (Fin (n + 1)) 0) (f : subMor (mayCat P n) (rigidSet P n I S)) :
    P.gradedMorHomeomorph n hV (resetRigidMor hC hpt I R f).1 =
      ⟨I, show P.MorPiece I from (resetX n I P R (obC hV (srcR f)).1, labC hV f)⟩ := by
  have hsrc := gradedObHomeomorph_resetRigid hC hpt I hV R (srcR f)
  set p := P.gradedMorHomeomorph n hV f.1 with hp
  have hpr : p.1 = I := mc_rank hV f.1 f.2.1
  refine GradedContPermFunctor.gradedMorCoord_ext (Q := P) (fun t => ?_) (fun T => ?_) (fun t => ?_)
    (fun T => ?_)
  · exact congrArg (fun c : P.GradedObTop n => (⟨c.1 t,
      (show ∀ t, P.X (c.1 t) from (show _ × _ from c.2).1) t⟩ : Σ i, P.X i)) hsrc
  · exact congrArg (fun c : P.GradedObTop n => (⟨gradeSum (extGrade c.1) T.1,
      (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade c.1) T.1)) from
        (show _ × _ from c.2).2) T⟩ : Σ i, (P.G i)ˣ)) hsrc
  · refine (P.sigma_labelAt _ _).trans ?_
    refine (sigma_of_sameLabel hC hpt (sameLabel_newComp (fwdMorOf hC hpt I f).1.hom
      (resetRelabel R (fwdMorOf hC hpt I f).srcOb) (single t))).symm.trans ?_
    refine (P.sigma_labelAt (f.1.cv (single t))
      (morGrade_cv (P := P) (⟨f.1, rfl⟩ : P.MayOut f.1.src) t)).symm.trans ?_
    exact (morMap_fib_label (P := P) p hpr t).symm
  · refine (GradedTPC.sigma_cast_units' (P.ρ_eq n (resetRigidMor hC hpt I R f).1.src T.1) _).trans ?_
    refine Eq.trans ?_ (morMap_fib_incr (P := P) p hpr T).symm
    refine Eq.trans ?_ (GradedTPC.sigma_cast_units' (P.ρ_eq n f.1.src T.1) _).symm
    beta_reduce
    exact GradedContPermFunctor.sigma_inv_mul_ucast (Q := P) _ _
      (sigma_hcoord_resetFwd hC hpt R (fwdMorOf hC hpt I f).srcOb T)
      (sigma_hcoord_resetFwd hC hpt R (fwdMorOf hC hpt I f).tgtOb T)

theorem labC_resetRigidMor {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) :
    labC hV (resetRigidMor hC hpt I R f) = labC hV f := by
  have H := (fib_congr (gradedMorHomeomorph_resetRigidMor hC hpt I hV R f)
    (mc_rank hV _ (resetRigidMor hC hpt I R f).2.1) rfl).trans
    (fib_mk (Y := fun J => P.MorPiece J) (i := I)
      (show P.MorPiece I from (resetX n I P R (obC hV (srcR f)).1, labC hV f)) rfl)
  have H2 := congrArg (fun q : P.MorPiece I => (show _ × _ from q).2) H
  exact H2

theorem morC_resetRigidMor {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) :
    morC hV (resetRigidMor hC hpt I R f) =
      ((show YS P n I R from (⟨resetX n I P R (obC hV (srcR f)).1, rigidY_resetX n I P R _⟩ :
        {y // RigidY P n I R y})), labC hV f) :=
  Prod.ext (obC_resetRigid hC hpt I hV R (srcR f)) (labC_resetRigidMor hC hpt I hV R f)

/-- **On arrows, `resetMayF` is the forward reset.** -/
theorem resetMayF_morMap {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) :
    (resetMayF P I hV hpt hWY hWM S R).morMap f = resetRigidMor hC hpt I R f :=
  (congrArg (morInv hV hpt) (morC_resetRigidMor hC hpt I hV R f).symm).trans (morInv_morC hV hpt _)

theorem resetMayF_morMap_val {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)
    (f : subMor (mayCat P n) (rigidSet P n I S)) :
    ((resetMayF P I hV hpt hWY hWM S R).morMap f).1 = (resetMor R (fwdMorOf hC hpt I f)).1 :=
  congrArg Subtype.val (resetMayF_morMap hC hpt I hV hWY hWM R f)

end Rigid

end StableAdams.ConnectiveComplexKTheory.ForwardMay
