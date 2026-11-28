module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidReset
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pushforward of May records along strict permutative functors

A strict functor of permutative categories `F : P → Q` sends coherent May families to coherent
May families, `(a_S, i_{S,T}) ↦ (F a_S, F i_{S,T})`, and total arrows to total arrows. A map of
fixed-smash action data induces such a functor of action categories; it preserves grades,
basepoints and labels in the evident sense, hence commutes with every rigid reset. Applied to the
structure maps of a simplicial family, the resets commute with all simplicial operators.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset

/-- A strict functor of permutative categories. -/
structure StrictPermFunctor (P Q : PermCat.{u}) where
  obMap : P.Ob → Q.Ob
  morMap : P.Mor → Q.Mor
  src_morMap : ∀ f, Q.src (morMap f) = obMap (P.src f)
  tgt_morMap : ∀ f, Q.tgt (morMap f) = obMap (P.tgt f)
  morMap_ident : ∀ a, morMap (P.ident a) = Q.ident (obMap a)
  morMap_comp : ∀ f g h, morMap (P.comp f g h) =
    Q.comp (morMap f) (morMap g) (by rw [tgt_morMap, src_morMap, h])
  obMap_unit : obMap P.unit = Q.unit
  obMap_tensor : ∀ a b, obMap (P.tensorOb a b) = Q.tensorOb (obMap a) (obMap b)
  morMap_tensor : ∀ f g, morMap (P.tensorMor f g) = Q.tensorMor (morMap f) (morMap g)
  morMap_sym : ∀ a b, morMap (P.sym a b) = Q.sym (obMap a) (obMap b)

namespace StrictPermFunctor

variable {P Q : PermCat.{u}} (F : StrictPermFunctor P Q) {A : Type} [DecidableEq A] {a₀ : A}

/-- `F` on arrows of the underlying categories. -/
def map {X Y : P.Obj} (f : X ⟶ Y) : (F.obMap X : Q.Obj) ⟶ F.obMap Y :=
  ⟨F.morMap (f : ArrowCat.Hom _ X Y).val, by rw [F.src_morMap, ArrowCat.Hom.src_eq],
    by rw [F.tgt_morMap, ArrowCat.Hom.tgt_eq]⟩

lemma isInvVal_morMap {m : P.Mor} (hm : IsInvVal (P := P) m) : IsInvVal (P := Q) (F.morMap m) := by
  obtain ⟨m', h₁, h₂, e₁, e₂⟩ := hm
  refine ⟨F.morMap m', by rw [F.tgt_morMap, F.src_morMap, h₁], by rw [F.tgt_morMap, F.src_morMap, h₂], ?_, ?_⟩
  · rw [← F.morMap_comp m m' h₁, e₁, F.morMap_ident, F.src_morMap]
  · rw [← F.morMap_comp m' m h₂, e₂, F.morMap_ident, F.tgt_morMap]

lemma isIso_of_isInvVal {X Y : Q.Obj} (f : X ⟶ Y) (hm : IsInvVal (P := Q) (f : ArrowCat.Hom _ X Y).val) :
    IsIso f := by
  obtain ⟨m', h₁, h₂, c₁, c₂⟩ := hm
  have hs : Q.src m' = Y := h₁.symm.trans (f : ArrowCat.Hom _ X Y).tgt_eq
  have ht : Q.tgt m' = X := h₂.trans (f : ArrowCat.Hom _ X Y).src_eq
  refine ⟨⟨⟨m', hs, ht⟩, ArrowCat.hom_ext ?_, ArrowCat.hom_ext ?_⟩⟩
  · exact c₁.trans (congrArg Q.ident (f : ArrowCat.Hom _ X Y).src_eq)
  · exact c₂.trans (congrArg Q.ident (f : ArrowCat.Hom _ X Y).tgt_eq)

lemma cmpVal_bot_left (a : MayObj P A a₀) (T : RigidSubset A a₀) (h : Disj ⊥ T) :
    a.cmpVal ⊥ T h = P.ident (a.ob (⊥ ⊔ T)) :=
  (congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_bot_left T h)).trans (ArrowCat.eqToHom_val _)

lemma cmpVal_bot_right (a : MayObj P A a₀) (S : RigidSubset A a₀) (h : Disj S ⊥) :
    a.cmpVal S ⊥ h = P.ident (a.ob (S ⊔ ⊥)) :=
  (congrArg (fun f => (f : ArrowCat.Hom _ _ _).val) (a.cmp_bot_right S h)).trans (ArrowCat.eqToHom_val _)

/-- **Pushforward of a coherent May family.** -/
def pushObj (a : MayObj P A a₀) : MayObj Q A a₀ where
  ob S := F.obMap (a.ob S)
  ob_bot := by rw [a.ob_bot, F.obMap_unit]
  cmp S T h := ⟨F.morMap (a.cmpVal S T h), by rw [F.src_morMap, MayObj.src_cmpVal],
    by rw [F.tgt_morMap, MayObj.tgt_cmpVal, F.obMap_tensor]; rfl⟩
  isIso_cmp S T h := by
    have := a.isIso_cmp S T h
    exact isIso_of_isInvVal _ (F.isInvVal_morMap (isInvVal_of_isIso (a.cmp S T h)))
  cmp_bot_left T h := ArrowCat.hom_ext (by
    change F.morMap (a.cmpVal ⊥ T h) = _
    rw [ArrowCat.eqToHom_val, cmpVal_bot_left, F.morMap_ident])
  cmp_bot_right S h := ArrowCat.hom_ext (by
    change F.morMap (a.cmpVal S ⊥ h) = _
    rw [ArrowCat.eqToHom_val, cmpVal_bot_right, F.morMap_ident])
  cmp_assoc R S T hRS hST h₁ h₂ := ArrowCat.hom_ext (by
    have hA := congrArg (fun f => F.morMap (f : ArrowCat.Hom _ _ _).val) (a.cmp_assoc R S T hRS hST h₁ h₂)
    simp only [ArrowCat.comp_val, PermCat.whiskerRight_val, PermCat.whiskerLeft_val, ArrowCat.eqToHom_val,
      PermCat.associator_inv_val, F.morMap_comp, F.morMap_tensor, F.morMap_ident, F.obMap_tensor] at hA ⊢
    exact hA)
  cmp_sym S T h h' := ArrowCat.hom_ext (by
    have hA := congrArg (fun f => F.morMap (f : ArrowCat.Hom _ _ _).val) (a.cmp_sym S T h h')
    simp only [ArrowCat.comp_val, PermCat.braiding_hom_val, ArrowCat.eqToHom_val, F.morMap_comp,
      F.morMap_sym, F.morMap_ident] at hA ⊢
    exact hA)

lemma pushObj_cmpVal (a : MayObj P A a₀) (S T : RigidSubset A a₀) (h : Disj S T) :
    (F.pushObj a).cmpVal S T h = F.morMap (a.cmpVal S T h) := rfl

/-- **Pushforward of an arrow of May families.** -/
def pushHom {a b : MayObj P A a₀} (f : a ⟶ b) : F.pushObj a ⟶ F.pushObj b where
  app S := F.map ((f : MayObj.Hom a b).app S)
  app_bot := ArrowCat.hom_ext (by
    have hf := congrArg (fun g => (g : ArrowCat.Hom _ _ _).val) (f : MayObj.Hom a b).app_bot
    change F.morMap _ = _
    rw [ArrowCat.eqToHom_val]
    simp only [ArrowCat.eqToHom_val] at hf
    rw [hf, F.morMap_ident]
    rfl)
  naturality S T h := ArrowCat.hom_ext (by
    have hA := congrArg (fun g => F.morMap (g : ArrowCat.Hom _ _ _).val) ((f : MayObj.Hom a b).naturality S T h)
    simp only [ArrowCat.comp_val, PermCat.tensorHom_val, F.morMap_comp, F.morMap_tensor] at hA ⊢
    exact hA)

/-- Pushforward of total arrows. -/
def pushArr (f : MayArr P A a₀) : MayArr Q A a₀ := ⟨F.pushObj f.src, F.pushObj f.tgt, F.pushHom f.hom⟩

lemma cv_pushArr (f : MayArr P A a₀) (S : RigidSubset A a₀) : (F.pushArr f).cv S = F.morMap (f.cv S) := rfl

end StrictPermFunctor

namespace FixedSmashHom

open FixedSmashData KBar

variable {P Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q)

/-- `φ` on object coordinates. -/
def smap (p : Σ i, P.V i) : Σ i, Q.V i := ⟨p.1, φ.fV p.1 p.2⟩

/-- `φ` on arrow coordinates. -/
def mmap (p : Σ i, KSpace (P.V i × P.M i)) : Σ i, KSpace (Q.V i × Q.M i) :=
  ⟨p.1, show KSpace (Q.V _ × Q.M _) from
    (φ.fV p.1 (show P.V _ × P.M _ from p.2).1, φ.fM p.1 (show P.V _ × P.M _ from p.2).2)⟩

/-- `φ` on objects of the action category. -/
def obMap (x : P.Ob) : Q.Ob := Q.obEquiv.symm (φ.smap (P.obEquiv x))

/-- `φ` on arrows of the action category. -/
def morMap (m : P.Mor) : Q.Mor := Q.morEquiv.symm (φ.mmap (P.morEquiv m))

lemma obEquiv_obMap (x : P.Ob) : Q.obEquiv (φ.obMap x) = φ.smap (P.obEquiv x) := Q.obEquiv.apply_symm_apply _

lemma morEquiv_morMap (m : P.Mor) : Q.morEquiv (φ.morMap m) = φ.mmap (P.morEquiv m) :=
  Q.morEquiv.apply_symm_apply _

lemma morEquiv_morMap' (m : P.Mor) {i : ℕ} {x : P.V i} {a : P.M i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.V i × P.M i) from (x, a)⟩) :
    Q.morEquiv (φ.morMap m) = ⟨i, show KSpace (Q.V i × Q.M i) from (φ.fV i x, φ.fM i a)⟩ := by
  rw [morEquiv_morMap, hm]; rfl

lemma obEquiv_obMap' (a : P.Ob) {i : ℕ} {x : P.V i} (h : P.obEquiv a = ⟨i, x⟩) :
    Q.obEquiv (φ.obMap a) = ⟨i, φ.fV i x⟩ := by
  rw [obEquiv_obMap, h]; rfl

/-- **A map of fixed-smash action data induces a strict functor of action categories.** -/
def toStrict : StrictPermFunctor P.toPermCat Q.toPermCat where
  obMap := φ.obMap
  morMap := φ.morMap
  src_morMap f := by
    obtain ⟨i, x, a, hf⟩ := P.exists_coords f
    apply Q.obEquiv.injective
    rw [Q.src_eq, φ.morEquiv_morMap' f hf, φ.obEquiv_obMap' _ (P.obEquiv_src' f hf)]
  tgt_morMap f := by
    obtain ⟨i, x, a, hf⟩ := P.exists_coords f
    apply Q.obEquiv.injective
    have ht : P.obEquiv (P.tgt f) = ⟨i, P.act i x a⟩ := by rw [P.tgt_eq, hf]
    rw [Q.tgt_eq, φ.morEquiv_morMap' f hf, φ.obEquiv_obMap' _ ht]
    change (⟨i, Q.act i (φ.fV i x) (φ.fM i a)⟩ : Σ j, Q.V j) = _
    rw [φ.fV_act]
  morMap_ident a := by
    rcases ha : P.obEquiv a with ⟨i, x⟩
    apply Q.morEquiv.injective
    rw [φ.morEquiv_morMap' _ (P.morEquiv_ident' a ha), Q.morEquiv_ident' _ (φ.obEquiv_obMap' a ha), map_one]
  morMap_comp f g h := by
    obtain ⟨i, x, a, hf⟩ := P.exists_coords f
    obtain ⟨j, y, b, hg⟩ := P.exists_coords g
    have hj : j = i := (congrArg Sigma.fst hg).symm.trans ((P.morGrade_comp' f g h).trans (congrArg Sigma.fst hf))
    subst hj
    apply Q.morEquiv.injective
    rw [φ.morEquiv_morMap' _ (P.morEquiv_comp' f g h hf hg),
      Q.morEquiv_comp' _ _ _ (φ.morEquiv_morMap' f hf) (φ.morEquiv_morMap' g hg), map_mul]
  obMap_unit := by
    apply Q.obEquiv.injective
    rw [φ.obEquiv_obMap' _ P.unit_eq, Q.unit_eq, φ.fV_pt]
  obMap_tensor a b := by
    rcases ha : P.obEquiv a with ⟨i, x⟩
    rcases hb : P.obEquiv b with ⟨j, y⟩
    have hab : P.obEquiv (P.tensorOb a b) = ⟨i + j, P.tV i j x y⟩ := by rw [P.tensorOb_eq, ha, hb]
    apply Q.obEquiv.injective
    rw [φ.obEquiv_obMap' _ hab, Q.tensorOb_eq, φ.obEquiv_obMap' a ha, φ.obEquiv_obMap' b hb, φ.fV_tV]
  morMap_tensor f g := by
    obtain ⟨i, x, a, hf⟩ := P.exists_coords f
    obtain ⟨j, y, b, hg⟩ := P.exists_coords g
    have hfg : P.morEquiv (P.tensorMor f g) =
        ⟨i + j, show KSpace (P.V (i + j) × P.M (i + j)) from (P.tV i j x y, P.tM i j a b)⟩ := by
      rw [P.tensorMor_eq, hf, hg]
    apply Q.morEquiv.injective
    rw [φ.morEquiv_morMap' _ hfg, Q.tensorMor_eq, φ.morEquiv_morMap' f hf, φ.morEquiv_morMap' g hg,
      φ.fV_tV, φ.fM_tM]
  morMap_sym a b := by
    rcases ha : P.obEquiv a with ⟨i, x⟩
    rcases hb : P.obEquiv b with ⟨j, y⟩
    have hs : P.morEquiv (P.sym a b) =
        ⟨i + j, show KSpace (P.V (i + j) × P.M (i + j)) from (P.tV i j x y, (P.s i j : P.M (i + j)))⟩ := by
      rw [P.sym_eq, ha, hb]
    apply Q.morEquiv.injective
    rw [φ.morEquiv_morMap' _ hs, Q.sym_eq, φ.obEquiv_obMap' a ha, φ.obEquiv_obMap' b hb, φ.fV_tV, φ.fM_s]

lemma grade_obMap (x : P.Ob) : Q.grade (φ.obMap x) = P.grade x := congrArg Sigma.fst (φ.obEquiv_obMap x)

lemma morGrade_morMap (m : P.Mor) : Q.morGrade (φ.morMap m) = P.morGrade m :=
  congrArg Sigma.fst (φ.morEquiv_morMap m)

lemma labelAt_morMap (m : P.Mor) {k : ℕ} (e : Q.morGrade (φ.morMap m) = k) (e' : P.morGrade m = k) :
    Q.labelAt (φ.morMap m) e = φ.fM k (P.labelAt m e') := by
  obtain ⟨i, x, a, hm⟩ := P.exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e'
  subst hi
  rw [P.labelAt_eq m hm]
  exact Q.labelAt_eq _ (φ.morEquiv_morMap' m hm) e

lemma sameLabel_morMap {m m' : P.Mor} (h : P.SameLabel m m') : Q.SameLabel (φ.morMap m) (φ.morMap m') :=
  ⟨(φ.morGrade_morMap m).trans (h.1.trans (φ.morGrade_morMap m').symm), fun K e e' => by
    rw [φ.labelAt_morMap m e ((φ.morGrade_morMap m).symm.trans e),
      φ.labelAt_morMap m' e' ((φ.morGrade_morMap m').symm.trans e'), h.2]⟩

lemma obMap_ptOb (k : ℕ) : φ.obMap (P.ptOb k) = Q.ptOb k :=
  Q.obEquiv.injective ((φ.obEquiv_obMap' _ (P.obEquiv_ptOb k)).trans (by rw [φ.fV_pt, Q.obEquiv_ptOb]))

end FixedSmashHom

namespace InversePair

open FixedSmashData

variable {P Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q) {A : Type} [DecidableEq A] {a₀ : A}
  {I : NatGrade A a₀}

/-- **A map of fixed-smash data on `𝓜_I(A)`** (objects). -/
def pushFwd (a : FwdOb P I) : FwdOb Q I :=
  ⟨φ.toStrict.pushObj a.1, fun T => (φ.grade_obMap _).trans (a.2 T)⟩

/-- **A map of fixed-smash data on `𝓜_I(A)`** (total arrows). -/
def pushMor (f : FwdMor P I) : FwdMor Q I :=
  ⟨φ.toStrict.pushArr f.1, fun T => (φ.grade_obMap _).trans (f.2.1 T), fun T => (φ.grade_obMap _).trans (f.2.2 T)⟩

lemma resetOb_pushFwd (S : RigidSubset A a₀) (a : FwdOb P I) (T : RigidSubset A a₀) :
    φ.obMap (resetOb S a T) = resetOb S (pushFwd φ a) T := by
  by_cases h : eps I S T
  · rw [resetOb_pos _ h, resetOb_pos _ h, φ.obMap_ptOb]
  · rw [resetOb_neg _ h, resetOb_neg _ h]
    rfl

/-- **The resets commute with maps of fixed-smash data** on objects. -/
theorem pushFwd_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) :
    pushFwd φ (resetFwd S a) = resetFwd S (pushFwd φ a) :=
  Subtype.ext (MayObj.ext_val (resetOb_pushFwd φ S a) fun R T h => by
    change φ.morMap (newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h) =
      newCmp (pushFwd φ a).1 (resetOb S (pushFwd φ a)) (grade_resetOb S (pushFwd φ a)) R T h
    refine Q.eq_of_sameLabel ((φ.toStrict.src_morMap _).trans ((congrArg φ.obMap (src_newCmp _ _ _ _ _ _)).trans
      ((resetOb_pushFwd φ S a _).trans (src_newCmp (pushFwd φ a).1 (resetOb S (pushFwd φ a))
        (grade_resetOb S (pushFwd φ a)) R T h).symm))) ?_
    exact (φ.sameLabel_morMap (sameLabel_newCmp a.1 (resetOb S a) (grade_resetOb S a) R T h).symm).trans
      (sameLabel_newCmp (pushFwd φ a).1 (resetOb S (pushFwd φ a)) (grade_resetOb S (pushFwd φ a)) R T h))

/-- **The resets commute with maps of fixed-smash data** on total arrows. -/
theorem pushMor_resetMor (S : RigidSubset A a₀) (f : FwdMor P I) :
    pushMor φ (resetMor S f) = resetMor S (pushMor φ f) :=
  FwdMor.ext' (congrArg Subtype.val (pushFwd_resetFwd φ S f.srcOb))
    (congrArg Subtype.val (pushFwd_resetFwd φ S f.tgtOb)) fun T => by
    change φ.morMap (newComp f.1.hom (resetRelabel S f.srcOb) T) =
      newComp (pushMor φ f).1.hom (resetRelabel S (pushMor φ f).srcOb) T
    refine Q.eq_of_sameLabel ((φ.toStrict.src_morMap _).trans ((congrArg φ.obMap (src_newComp _ _ _)).trans
      ((resetOb_pushFwd φ S f.srcOb _).trans
        (src_newComp (pushMor φ f).1.hom (resetRelabel S (pushMor φ f).srcOb) T).symm))) ?_
    exact (φ.sameLabel_morMap (sameLabel_newComp f.1.hom (resetRelabel S f.srcOb) T).symm).trans
      (sameLabel_newComp (pushMor φ f).1.hom (resetRelabel S (pushMor φ f).srcOb) T)

end InversePair

end StableAdams.SectionedFibrationClassification
