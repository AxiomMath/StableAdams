module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projection `π(X)` is the zero-section projection of definition `RigS`

* `zeroNat_eq_id`: an endomorphism of Γ-spaces with rigid sections which is the identity on every zero section is the
  identity on the zero-section Γ-space;
* `zeroProj_zeroIncl_of_emb`: if every zero-section embedding is an isomorphism, the composite
  `zeroProj ≫ zeroIncl` is the identity;
* record level: on records fixed by the zero reset every coordinate is a basepoint (`isPt_ob_of_fixed`), so a map of
  fixed-smash data with identity monoid components fixes them (`pushFwd_fix`, `pushMor_fix`); for data with trivial
  spaces every record is fixed (`resetFwd_of_subsingleton`);
* the basepoint section `selfEqSec X : G_X → G_X(X)`;
* **`zeroIsoX X : zeroGamma 𝔅G_X(X) ≅ 𝔅G_X`** with **`piX_eq_zeroProj`**:
  `π(X) = π_RigS ≫ zeroIsoX`.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-! ### Generic zero-section lemmas -/

section Generic

variable {G : GradedGamma.{u}} {X : RigS G}

theorem fix_of_inZero (h : RigSHom X X) (hφ : ∀ n I, h.φ n I (zeroRS n) = 𝟙 _) (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) (hx : X.inZero n K x) :
    ((h.base.f.hom.app (FinPt.of n)).app K).toFun x = x := by
  obtain ⟨I, y, rfl⟩ := hx
  have e := h.φ_emb n I (zeroRS n)
  rw [hφ, Category.id_comp] at e
  exact (congrArg (fun k => (k.app K y).1) e).symm

/-- **An endomorphism that is the identity on every zero section is the identity on the zero-section Γ-space.** -/
theorem zeroNat_eq_id (h : RigSHom X X) (hφ : ∀ n I, h.φ n I (zeroRS n) = 𝟙 _) : RigSHom.zeroNat h = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun W => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => Subtype.ext ?_)))
  exact fix_of_inZero h hφ W.n K x.1 x.2

theorem inZero_of_emb (he : ∀ n I, IsIso (X.emb n I (zeroRS n))) (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) : X.inZero n K x :=
  ⟨G.grade n K x, (inv (X.emb n _ (zeroRS n))).app K ⟨x, rfl⟩,
    congrArg (fun k : G.fiber n (G.grade n K x) ⟶ G.fiber n (G.grade n K x) =>
      (k.app K (⟨x, rfl⟩ : (G.fiber n (G.grade n K x)).obj K)).1) (IsIso.inv_hom_id (X.emb n _ (zeroRS n)))⟩

theorem zeroProj_zeroIncl_of_emb (he : ∀ n I, IsIso (X.emb n I (zeroRS n))) : X.zeroProj ≫ X.zeroIncl = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun W => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  exact X.zeroProjVal_of_inZero W.n K (inZero_of_emb he W.n K x)

/-- **Zero-section identification.** For `p : X → Y` and `s : Y → X` with `s p` the identity on zero sections and
`p s` the identity, and every zero section of `Y` everything, `p = π_RigS ≫ e` for the isomorphism
`e : zeroGamma X ≅ Y`. -/
def zeroIdent {G' : GradedGamma.{u}} {Y : RigS G'} (p : RigSHom X Y) (s : RigSHom Y X)
    (hsp : ∀ n I, (p.comp s).φ n I (zeroRS n) = 𝟙 _) (hps : s.comp p = RigSHom.id Y)
    (he : ∀ n I, IsIso (Y.emb n I (zeroRS n))) : X.zeroGamma ≅ G'.E where
  hom := RigSHom.zeroNat p ≫ Y.zeroIncl
  inv := Y.zeroProj ≫ RigSHom.zeroNat s
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc Y.zeroIncl, Y.zeroIncl_zeroProj, Category.id_comp,
      ← RigSHom.zeroNat_comp, zeroNat_eq_id _ hsp]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (RigSHom.zeroNat s), ← RigSHom.zeroNat_comp, hps, RigSHom.zeroNat_id,
      Category.id_comp]
    exact zeroProj_zeroIncl_of_emb he

theorem zeroIdent_proj {G' : GradedGamma.{u}} {Y : RigS G'} (p : RigSHom X Y) (s : RigSHom Y X)
    (hsp : ∀ n I, (p.comp s).φ n I (zeroRS n) = 𝟙 _) (hps : s.comp p = RigSHom.id Y)
    (he : ∀ n I, IsIso (Y.emb n I (zeroRS n))) : p.base.f = X.zeroProj ≫ (zeroIdent p s hsp hps he).hom := by
  change p.base.f = X.zeroProj ≫ RigSHom.zeroNat p ≫ Y.zeroIncl
  rw [← Category.assoc, ← RigSHom.zeroNat_proj, Category.assoc, zeroProj_zeroIncl_of_emb he, Category.comp_id]

end Generic

/-! ### Records fixed by the zero reset -/

section Records

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

lemma isPt_of_subsingleton (hV : ∀ i, Subsingleton (P.V i)) (x : P.Ob) : P.IsPt x := by
  rcases h : P.obEquiv x with ⟨k, v⟩
  exact ⟨k, h.trans (by rw [Subsingleton.elim v (P.pt k)])⟩

/-- **For data with trivial spaces every record is fixed by every reset.** -/
theorem resetFwd_of_subsingleton (hV : ∀ i, Subsingleton (P.V i)) (S : RigidSubset A a₀) (a : FwdOb P I) :
    resetFwd S a = a := by
  have hob : ∀ T, resetOb S a T = a.1.ob T := fun T =>
    P.eq_of_isPt (isPt_of_subsingleton hV _) (isPt_of_subsingleton hV _) (grade_resetOb S a T)
  refine Subtype.ext (InversePair.MayObj.ext_val hob fun R T h => ?_)
  change newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h = a.1.cmpVal R T h
  exact P.eq_of_sameLabel ((src_newCmp _ _ _ _ _ _).trans ((hob _).trans (MayObj.src_cmpVal (a := a.1) R T h).symm))
    (sameLabel_newCmp a.1 _ _ R T h).symm

/-- On a record fixed by the reset `r_S`, every coordinate supported on `S` up to grade zero is a basepoint. -/
lemma isPt_ob_of_fixed (S : RigidSubset A a₀) (hS : ∀ t ∈ S.carrier, I t = 0) (a : FwdOb P I) (ha : resetFwd S a = a)
    (T : RigidSubset A a₀) : P.IsPt (a.1.ob T) := by
  have e : a.1.ob T = resetOb S a T := (congrArg (fun b : FwdOb P I => b.1.ob T) ha).symm
  rw [e]
  by_cases h : eps I S T
  · rw [resetOb_pos a h]; exact P.isPt_ptOb _
  · rw [resetOb_neg a h]
    apply P.isPt_of_grade_zero
    rw [a.2 T]
    refine Finset.sum_eq_zero fun t ht => ?_
    by_cases hs : t ∈ S.carrier
    · exact hS t hs
    · exact Nat.eq_zero_of_not_pos fun hp => h ⟨t, ht, hs, hp⟩

variable (r : FixedSmashHom P P) (hM : ∀ i g, r.fM i g = g)

lemma obMap_fix {x : P.Ob} (hx : P.IsPt x) : r.obMap x = x := by
  obtain ⟨k, hk⟩ := hx
  exact P.obEquiv.injective ((r.obEquiv_obMap' x hk).trans (by rw [r.fV_pt]; exact hk.symm))

include hM in
lemma morMap_fix {m : P.Mor} (hm : P.IsPt (P.src m)) : r.morMap m = m :=
  P.eq_of_sameLabel ((r.toStrict.src_morMap m).trans (obMap_fix r hm))
    (P.sameLabel_of_labelAt (r.morGrade_morMap m) rfl ((r.labelAt_morMap m _ rfl).trans (hM _ _)))

include hM in
/-- **A map of fixed-smash data with identity monoid components fixes every zero-reset record.** -/
theorem pushFwd_fix (S : RigidSubset A a₀) (hS : ∀ t ∈ S.carrier, I t = 0) (a : FwdOb P I) (ha : resetFwd S a = a) :
    pushFwd r a = a :=
  Subtype.ext (InversePair.MayObj.ext_val (fun T => obMap_fix r (isPt_ob_of_fixed S hS a ha T)) fun R T h =>
    morMap_fix r hM (by rw [MayObj.src_cmpVal]; exact isPt_ob_of_fixed S hS a ha _))

include hM in
theorem pushMor_fix (S : RigidSubset A a₀) (hS : ∀ t ∈ S.carrier, I t = 0) (f : FwdMor P I)
    (hs : resetFwd S f.srcOb = f.srcOb) (ht : resetFwd S f.tgtOb = f.tgtOb) : pushMor r f = f :=
  FwdMor.ext' (congrArg Subtype.val (pushFwd_fix r hM S hS _ hs)) (congrArg Subtype.val (pushFwd_fix r hM S hS _ ht))
    fun T => morMap_fix r hM ((congrArg P.IsPt (MayArr.src_cv f.1 T)).mpr (isPt_ob_of_fixed S hS _ hs T))

end Records

/-! ### On the May Γ-spaces -/

section May

variable {P : FixedSmashData.{u}}

lemma zeroRS_grade {n : ℕ} (J : Vec n) : ∀ t ∈ (zeroRS n).carrier, (toNG J) t = 0 := fun t ht => by
  rw [Finset.mem_singleton.1 ht]; exact (toNG J).base

variable (r : FixedSmashHom P P) (hM : ∀ i g, r.fM i g = g)

include hM in
theorem pushRigidK_zero {n : ℕ} (J : Vec n) : pushRigidK r (toNG J) (zeroRS n) = idF _ :=
  kfext (fun a => Subtype.ext (pushFwd_fix r hM _ (zeroRS_grade J) a.1 a.2))
    fun f => Subtype.ext (pushMor_fix r hM _ (zeroRS_grade J) f.1 f.2.1 f.2.2)

include hM in
/-- **`rigHomK r` is the identity on every zero section.** -/
theorem rigHomK_φ_zero (n : ℕ) (J : Vec n) : (rigHomK r).φ n J (zeroRS n) = 𝟙 _ := by
  change sdiag.map (pushRigidK r (toNG J) (zeroRS n)).nerveMap = 𝟙 _
  rw [pushRigidK_zero r hM J, nerveMap_idF, sdiag.map_id]

/-- **For data with trivial spaces every zero-section embedding is an isomorphism.** -/
theorem isIso_mayEmb_zero (hV : ∀ i, Subsingleton (P.V i)) (n : ℕ) (J : Vec n) :
    IsIso ((mayRigSK P).emb n J (zeroRS n)) := by
  have h : IsIso (rigidEmb P (toNG J) (zeroRS n)) :=
    ⟨⟨rigidProj P (toNG J) (zeroRS n), rigidEmb_proj _, sdiag_comp_id _ _ (kfext (fun a => resetFwd_of_subsingleton hV _ a)
      fun f => resetMor_of_fixed _ f (resetFwd_of_subsingleton hV _ _) (resetFwd_of_subsingleton hV _ _))⟩⟩
  change IsIso (rigidEmb P (toNG J) (zeroRS n) ≫ (fiberIso P J).inv)
  infer_instance

end May

/-! ### Basepoint sections -/

lemma tV_pt_pt (D : GradedData.{u}) (i j : ℕ) : D.tV i j (D.pt i) (D.pt j) = D.pt (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h2 : (⟨0 + j, D.pt (0 + j)⟩ : Σ n, D.V n) = ⟨j, D.pt j⟩ := by rw [Nat.zero_add]
    exact eq_of_sig ((D.tV_unit_left j (D.pt j)).trans h2.symm)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact eq_of_sig (D.tV_unit_right i (D.pt i))
  · exact D.collapse_left i j _ hi hj

/-- **Identification through a section.** If `p ∘ s = 1` and `s ∘ p` has identity monoid components, `p` is the
zero-section projection of definition `RigS` followed by an isomorphism `zeroGamma ≅ target`. -/
def zeroIdentK {P Q : FixedSmashData.{u}} (p : FixedSmashHom P Q) (s : FixedSmashHom Q P)
    (hps : s.comp p = FixedSmashHom.id Q) (hM : ∀ i g, (p.comp s).fM i g = g) (hV : ∀ i, Subsingleton (Q.V i)) :
    (mayRigSK P).zeroGamma ≅ (mayGradedK Q).E :=
  zeroIdent (rigHomK p) (rigHomK s)
    (fun n J => by rw [← rigHomK_comp]; exact rigHomK_φ_zero _ hM n J)
    ((rigHomK_comp _ _).symm.trans ((congrArg rigHomK hps).trans (rigHomK_id _)))
    (isIso_mayEmb_zero hV)

theorem zeroIdentK_proj {P Q : FixedSmashData.{u}} (p : FixedSmashHom P Q) (s : FixedSmashHom Q P)
    (hps : s.comp p = FixedSmashHom.id Q) (hM : ∀ i g, (p.comp s).fM i g = g) (hV : ∀ i, Subsingleton (Q.V i)) :
    (rigHomK p).base.f = (mayRigSK P).zeroProj ≫ (zeroIdentK p s hps hM hV).hom :=
  zeroIdent_proj _ _ _ _ _

/-! ### Self-equivalences -/

variable (X : SmashPow.PtSSet.{u})

/-- **The basepoint section `G_X → G_X(X)`**: every label at the basepoint of `|X^i|`. -/
def selfEqSec : FixedSmashHom (selfEqDiscreteFixedSmash X) (selfEqFixedSmash X) where
  fV i _ := (selfEqData X).pt i
  fM _ := MonoidHom.id _
  continuous_fV _ := continuous_const
  continuous_fM _ := continuous_id
  fV_pt _ := rfl
  fV_act i _ g := ((selfEqData X).act_pt i g).symm
  fV_tV i j _ _ := (tV_pt_pt (selfEqData X) i j).symm
  fM_tM _ _ _ _ := rfl
  fM_s _ _ := rfl

theorem selfEqSec_proj : (selfEqSec X).comp (selfEqProj X) = FixedSmashHom.id _ :=
  FixedSmashHom.ext' (fun _ _ => rfl) fun _ => rfl

/-- **`zeroGamma 𝔅G_X(X) ≅ 𝔅G_X`.** -/
def zeroIsoX : (BGXX X).X.zeroGamma ≅ (BGX X).G.E :=
  zeroIdentK (selfEqProj X) (selfEqSec X) (selfEqSec_proj X) (fun _ _ => rfl) fun _ => inferInstanceAs (Subsingleton PUnit)

/-- **`π(X)` is the zero-section projection `π` of definition `RigS`**, followed by `zeroIsoX`. -/
theorem piX_eq_zeroProj : (piX X).base.f = (BGXX X).X.zeroProj ≫ (zeroIsoX X).hom :=
  zeroIdentK_proj _ _ _ _ _

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]

end StableAdams.ConnectiveComplexKTheory.MayGamma
