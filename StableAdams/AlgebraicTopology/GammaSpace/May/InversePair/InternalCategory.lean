module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Pushforward
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.InternalNerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The inverse-pair May categories as internal categories, and the forgetful functor

The enriched records form continuous internal categories `𝓜_I^±(A)` (source and target select the
two enriched endpoints; composition keeps the outside endpoints and multiplies component labels;
identities use the same object twice and unit labels), and so do the forward records `𝓜_I(A)`.
Pointed inverse images form a strict diagram over graded finite pointed sets; resets give rigid
sections; the forgetful `W : 𝓜_I^±(A) → 𝓜_I(A)` is a continuous internal functor commuting
strictly with all of these, and with simplicial operators. If inversion is continuous on every
forward unit space, `W` is a homeomorphism on objects and arrows.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset KBar

namespace InversePair

open FixedSmashData

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

/-! ### Labels of identities and composites -/

lemma compLabel_ident (a : FwdOb P I) (T : RigidSubset A a₀) :
    FwdMor.compLabel ((fwdCat P I).ident a) T = 1 :=
  P.labelAt_ident _ _

lemma compLabel_comp (f g : FwdMor P I) (h : (fwdCat P I).tgt f = (fwdCat P I).src g) (T : RigidSubset A a₀) :
    FwdMor.compLabel ((fwdCat P I).comp f g h) T = f.compLabel T * g.compLabel T := by
  have hfg : f.1.tgt = g.1.src := congrArg Subtype.val h
  have hc := MayArr.cv_comp f.1 g.1 hfg T
  have e' : P.morGrade (P.comp (f.1.cv T) (g.1.cv T) (by rw [MayArr.tgt_cv, MayArr.src_cv, hfg])) =
      mu I T := (P.morGrade_comp _ _ _).trans (f.comp_grade T)
  exact (P.labelAt_congr hc _ e').trans (P.labelAt_comp _ _ _ e' (f.comp_grade T) (g.comp_grade T))

lemma continuous_srcOb : Continuous fun f : FwdMor P I => f.srcOb := continuous_fst.comp continuous_arrRec

lemma continuous_tgtOb : Continuous fun f : FwdMor P I => f.tgtOb :=
  continuous_fst.comp (continuous_snd.comp continuous_arrRec)

lemma continuous_compLabel (T : RigidSubset A a₀) : Continuous fun f : FwdMor P I => f.compLabel T :=
  (continuous_apply T).comp (continuous_snd.comp (continuous_snd.comp continuous_arrRec))

/-- Continuity of the product of two label families out of a compactly generated space. -/
lemma continuous_mul_labels {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] (T : RigidSubset A a₀)
    {g₁ g₂ : X → P.M (mu I T)} (h₁ : Continuous g₁) (h₂ : Continuous g₂) : Continuous fun x => g₁ x * g₂ x := by
  have hp : Continuous fun x => (show KSpace (P.M (mu I T) × P.M (mu I T)) from (g₁ x, g₂ x)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (P.M (mu I T) × P.M (mu I T)) _).1 (h₁.prodMk h₂)
  exact Continuous.comp (P.continuous_mul (mu I T)) hp

variable (P I) in
/-- **The forward May category `𝓜_I(A)` is a continuous internal category.** -/
noncomputable def fwdK : KArrowCat.{u} where
  Ob := FwdOb P I
  Mor := FwdMor P I
  src := FwdMor.srcOb
  tgt := FwdMor.tgtOb
  ident a := (⟨MayArr.ident a.1, a.2, a.2⟩ : FwdMor P I)
  comp f g h := (⟨MayArr.comp f.1 g.1 (congrArg Subtype.val h), f.2.1, g.2.2⟩ : FwdMor P I)
  src_ident := (fwdCat P I).src_ident
  tgt_ident := (fwdCat P I).tgt_ident
  src_comp := (fwdCat P I).src_comp
  tgt_comp := (fwdCat P I).tgt_comp
  ident_comp := (fwdCat P I).ident_comp
  comp_ident := (fwdCat P I).comp_ident
  assoc := (fwdCat P I).assoc
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := continuous_srcOb
  continuous_tgt := continuous_tgtOb
  continuous_ident := by
    refine continuous_to_fwdMor ?_
    have : (fun a : FwdOb P I => arrRec (⟨MayArr.ident a.1, a.2, a.2⟩ : FwdMor P I)) = fun a => (a, a, fun _ => 1) :=
      funext fun a => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_ident a T))
    rw [this]
    exact continuous_id.prodMk (continuous_id.prodMk continuous_const)
  continuous_comp := by
    let D := {p : FwdMor P I × FwdMor P I // (fwdCat P I).tgt p.1 = (fwdCat P I).src p.2}
    change Continuous fun q : KSpace D => (⟨MayArr.comp (show D from q).1.1.1 (show D from q).1.2.1
      (congrArg Subtype.val (show D from q).2), (show D from q).1.1.2.1, (show D from q).1.2.2.2⟩ : FwdMor P I)
    have h₁ : Continuous fun q : KSpace D => (show D from q).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_kspace_val)
    have h₂ : Continuous fun q : KSpace D => (show D from q).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_kspace_val)
    refine continuous_to_fwdMor ?_
    have : (fun q : KSpace D => arrRec (⟨MayArr.comp (show D from q).1.1.1 (show D from q).1.2.1
      (congrArg Subtype.val (show D from q).2), (show D from q).1.1.2.1, (show D from q).1.2.2.2⟩ : FwdMor P I)) =
        fun q => ((show D from q).1.1.srcOb, (show D from q).1.2.tgtOb,
          fun T => (show D from q).1.1.compLabel T * (show D from q).1.2.compLabel T) :=
      funext fun q => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_comp _ _ (show D from q).2 T))
    rw [this]
    exact (continuous_srcOb.comp h₁).prodMk ((continuous_tgtOb.comp h₂).prodMk (continuous_pi fun T =>
      continuous_mul_labels T ((continuous_compLabel T).comp h₁) ((continuous_compLabel T).comp h₂)))

/-! ### The enriched internal category -/

lemma continuous_enrRec : Continuous (enrRec (P := P) (I := I)) :=
  @Continuous.comp (EnrOb P I) (EnrOb P I) _ _ (induced enrRec inferInstance) _ _ _ continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (EnrOb P I) (induced enrRec inferInstance))

lemma continuous_to_enrOb {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {g : X → EnrOb P I}
    (h : Continuous (fun x => enrRec (g x))) : Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (EnrOb P I) _ (induced enrRec inferInstance) _ g).1
    (continuous_induced_rng.2 h)

lemma continuous_enrArrRec : Continuous (enrArrRec (P := P) (I := I)) :=
  @Continuous.comp (EnrMor P I) (EnrMor P I) _ _ (induced enrArrRec inferInstance) _ _ _ continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (EnrMor P I) (induced enrArrRec inferInstance))

lemma continuous_to_enrMor {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {g : X → EnrMor P I}
    (h : Continuous (fun x => enrArrRec (g x))) : Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (EnrMor P I) _ (induced enrArrRec inferInstance) _ g).1
    (continuous_induced_rng.2 h)

/-- The enriched source. -/
def enrSrc (f : EnrMor P I) : EnrOb P I := (show FwdMor P I from f).srcOb

/-- The enriched target. -/
def enrTgt (f : EnrMor P I) : EnrOb P I := (show FwdMor P I from f).tgtOb

lemma continuous_enrSrc : Continuous (enrSrc (P := P) (I := I)) := continuous_fst.comp continuous_enrArrRec

lemma continuous_enrTgt : Continuous (enrTgt (P := P) (I := I)) :=
  continuous_fst.comp (continuous_snd.comp continuous_enrArrRec)

lemma continuous_enrCompLabel (T : RigidSubset A a₀) :
    Continuous fun f : EnrMor P I => (show FwdMor P I from f).compLabel T :=
  (continuous_apply T).comp (continuous_snd.comp (continuous_snd.comp continuous_enrArrRec))

variable (P I) in
/-- **The enriched records form a continuous internal category `𝓜_I^±(A)`.** -/
noncomputable def enrK : KArrowCat.{u} where
  Ob := EnrOb P I
  Mor := EnrMor P I
  src := enrSrc
  tgt := enrTgt
  ident a := show EnrMor P I from (⟨MayArr.ident (show FwdOb P I from a).1, (show FwdOb P I from a).2,
    (show FwdOb P I from a).2⟩ : FwdMor P I)
  comp f g h := show EnrMor P I from (⟨MayArr.comp (show FwdMor P I from f).1 (show FwdMor P I from g).1
    (congrArg Subtype.val h), (show FwdMor P I from f).2.1, (show FwdMor P I from g).2.2⟩ : FwdMor P I)
  src_ident := (fwdCat P I).src_ident
  tgt_ident := (fwdCat P I).tgt_ident
  src_comp := (fwdCat P I).src_comp
  tgt_comp := (fwdCat P I).tgt_comp
  ident_comp := (fwdCat P I).ident_comp
  comp_ident := (fwdCat P I).comp_ident
  assoc := (fwdCat P I).assoc
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := continuous_enrSrc
  continuous_tgt := continuous_enrTgt
  continuous_ident := by
    refine continuous_to_enrMor ?_
    have : (fun a : EnrOb P I => enrArrRec (show EnrMor P I from (⟨MayArr.ident (show FwdOb P I from a).1,
        (show FwdOb P I from a).2, (show FwdOb P I from a).2⟩ : FwdMor P I))) = fun a => (a, a, fun _ => 1) :=
      funext fun a => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_ident (show FwdOb P I from a) T))
    rw [this]
    exact continuous_id.prodMk (continuous_id.prodMk continuous_const)
  continuous_comp := by
    let D := {p : EnrMor P I × EnrMor P I // enrTgt p.1 = enrSrc p.2}
    change Continuous fun q : KSpace D => show EnrMor P I from (⟨MayArr.comp (show FwdMor P I from (show D from q).1.1).1
      (show FwdMor P I from (show D from q).1.2).1 (congrArg Subtype.val (show D from q).2),
        (show FwdMor P I from (show D from q).1.1).2.1, (show FwdMor P I from (show D from q).1.2).2.2⟩ : FwdMor P I)
    have h₁ : Continuous fun q : KSpace D => (show D from q).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_kspace_val)
    have h₂ : Continuous fun q : KSpace D => (show D from q).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_kspace_val)
    refine continuous_to_enrMor ?_
    have : (fun q : KSpace D => enrArrRec (show EnrMor P I from (⟨MayArr.comp (show FwdMor P I from (show D from q).1.1).1
      (show FwdMor P I from (show D from q).1.2).1 (congrArg Subtype.val (show D from q).2),
        (show FwdMor P I from (show D from q).1.1).2.1, (show FwdMor P I from (show D from q).1.2).2.2⟩ : FwdMor P I))) =
        fun q => (enrSrc (show D from q).1.1, enrTgt (show D from q).1.2,
          fun T => (show FwdMor P I from (show D from q).1.1).compLabel T *
            (show FwdMor P I from (show D from q).1.2).compLabel T) :=
      funext fun q => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_comp (show FwdMor P I from (show D from q).1.1)
        (show FwdMor P I from (show D from q).1.2) (show D from q).2 T))
    rw [this]
    exact (continuous_enrSrc.comp h₁).prodMk ((continuous_enrTgt.comp h₂).prodMk (continuous_pi fun T =>
      continuous_mul_labels T ((continuous_enrCompLabel T).comp h₁) ((continuous_enrCompLabel T).comp h₂)))

/-- `W` on total arrows is continuous. -/
theorem continuous_WMor : Continuous (WMor (P := P) (I := I)) := by
  refine continuous_to_fwdMor ?_
  change Continuous fun f : EnrMor P I => (W (enrSrc f), W (enrTgt f), (show FwdMor P I from f).compLabel)
  exact (continuous_W.comp continuous_enrSrc).prodMk ((continuous_W.comp continuous_enrTgt).prodMk
    (continuous_pi fun T => continuous_enrCompLabel T))

variable (P I) in
/-- **The forgetful `W : 𝓜_I^±(A) → 𝓜_I(A)` is a continuous internal functor.** -/
noncomputable def WFunctor : KArrowFunctor (enrK P I) (fwdK P I) where
  obMap := W
  morMap := WMor
  continuous_obMap := continuous_W
  continuous_morMap := continuous_WMor
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-! ### Enriched resets -/

lemma pairUnit_ext {a b : FwdOb P I} {p : DisjPair A a₀} (h : cmpLabel a p = cmpLabel b p) :
    pairUnit a p = pairUnit b p :=
  Units.ext h

lemma pairUnit_resetFwd (S : RigidSubset A a₀) (a : FwdOb P I) : pairUnit (resetFwd S a) = pairUnit a :=
  funext fun p => pairUnit_ext (cmpLabel_resetFwd S a p)

/-- The reset on enriched records (it keeps both members of every inverse pair). -/
noncomputable def resetEnr (S : RigidSubset A a₀) (a : EnrOb P I) : EnrOb P I := resetFwd S (show FwdOb P I from a)

/-- The reset on enriched total arrows. -/
noncomputable def resetEnrMor (S : RigidSubset A a₀) (f : EnrMor P I) : EnrMor P I :=
  resetMor S (show FwdMor P I from f)

lemma enrRec_resetEnr (S : RigidSubset A a₀) (a : EnrOb P I) :
    enrRec (resetEnr S a) = (resetRec S (enrRec a).1, (enrRec a).2) :=
  Prod.ext (fwdRec_resetFwd S _) (pairUnit_resetFwd S _)

/-- **The enriched resets are continuous.** -/
theorem continuous_resetEnr (S : RigidSubset A a₀) : Continuous (resetEnr (P := P) (I := I) S) :=
  continuous_to_enrOb (by
    simp only [enrRec_resetEnr]
    exact ((continuous_resetRec S).comp (continuous_fst.comp continuous_enrRec)).prodMk
      (continuous_snd.comp continuous_enrRec))

theorem continuous_resetEnrMor (S : RigidSubset A a₀) : Continuous (resetEnrMor (P := P) (I := I) S) := by
  refine continuous_to_enrMor ?_
  change Continuous fun f : EnrMor P I => (resetEnr S (enrSrc f), resetEnr S (enrTgt f),
    (resetMor S (show FwdMor P I from f)).compLabel)
  exact ((continuous_resetEnr S).comp continuous_enrSrc).prodMk (((continuous_resetEnr S).comp continuous_enrTgt).prodMk
    (continuous_pi fun T => (continuous_enrCompLabel T).congr fun f =>
      (congrFun (compLabel_resetMor S (show FwdMor P I from f)) T).symm))

/-! ### `W` commutes strictly with every operation -/

lemma W_resetEnr (S : RigidSubset A a₀) (a : EnrOb P I) : W (resetEnr S a) = resetFwd S (W a) := rfl

lemma WMor_resetEnrMor (S : RigidSubset A a₀) (f : EnrMor P I) : WMor (resetEnrMor S f) = resetMor S (WMor f) := rfl

/-- Maps of fixed-smash data (simplicial operators) on enriched records. -/
def pushEnr {Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q) (a : EnrOb P I) : EnrOb Q I :=
  pushFwd φ (show FwdOb P I from a)

lemma W_pushEnr {Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q) (a : EnrOb P I) :
    W (pushEnr φ a) = pushFwd φ (W a) := rfl

/-! ### The conditional homeomorphism -/

lemma continuous_cmpLabel (p : DisjPair A a₀) : Continuous fun a : FwdOb P I => cmpLabel a p :=
  (continuous_apply p).comp (continuous_snd.comp continuous_fwdRec)

end InversePair

/-! ### Graded finite pointed sets -/

/-- A graded finite pointed set `(𝐧, I)`. -/
structure GrPt where
  /-- `𝐧 = {0, …, n}` -/
  n : ℕ
  /-- the grade -/
  I : NatGrade (Fin (n + 1)) 0

namespace GrPt

/-- Maps of graded finite pointed sets: pointed maps `d` with `d_* I = J`. -/
def Hom (X Y : GrPt) : Type := {d : Fin (X.n + 1) → Fin (Y.n + 1) // d 0 = 0 ∧ NatGrade.push d 0 X.I = Y.I}

instance : Category GrPt where
  Hom := Hom
  id X := ⟨id, rfl, NatGrade.push_id X.I⟩
  comp f g := ⟨g.1 ∘ f.1, by simp only [Function.comp_apply, f.2.1, g.2.1], by
    rw [NatGrade.push_comp f.1 g.1 g.2.1, f.2.2, g.2.2]⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

lemma id_val (X : GrPt) : (𝟙 X : Hom X X).1 = id := rfl

lemma comp_val {X Y Z : GrPt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g : X ⟶ Z) : Hom X Z).1 = (g : Hom Y Z).1 ∘ (f : Hom X Y).1 := rfl

end GrPt

namespace InversePair

open FixedSmashData

variable {P : FixedSmashData.{u}}

section Transport

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] {a₀ : A} (d : A → B) {b₀ : B}
  {I : NatGrade A a₀} {J : NatGrade B b₀}

/-- Pointed inverse image into a prescribed target grade `J = d_* I`. -/
def reindexOb' (b₀ : B) {J : NatGrade B b₀} (h : NatGrade.push d b₀ I = J) (a : FwdOb P I) : FwdOb P J :=
  ⟨MayObj.reindexObj d b₀ a.1, fun S => (a.2 _).trans ((mu_pullback d b₀ I S).trans (congrArg (fun K => mu K S) h))⟩

/-- Pointed inverse image of total arrows into a prescribed target grade. -/
def reindexMor' (b₀ : B) {J : NatGrade B b₀} (h : NatGrade.push d b₀ I = J) (f : FwdMor P I) : FwdMor P J :=
  ⟨MayArr.reindex d b₀ f.1, fun S => (f.2.1 _).trans ((mu_pullback d b₀ I S).trans (congrArg (fun K => mu K S) h)),
    fun S => (f.2.2 _).trans ((mu_pullback d b₀ I S).trans (congrArg (fun K => mu K S) h))⟩

lemma ptAt_trans (x : P.Ob) {k k' : ℕ} (e : P.grade x = k) (h : k = k') (e' : P.grade x = k') :
    P.ptAt x e' = h ▸ P.ptAt x e := by subst h; rfl

lemma labelAt_trans (m : P.Mor) {k k' : ℕ} (e : P.morGrade m = k) (h : k = k') (e' : P.morGrade m = k') :
    P.labelAt m e' = h ▸ P.labelAt m e := by subst h; rfl

lemma continuous_castV {k k' : ℕ} (h : k = k') : Continuous fun v : P.V k => (h ▸ v : P.V k') := by
  subst h; exact continuous_id

lemma continuous_castM {k k' : ℕ} (h : k = k') : Continuous fun v : P.M k => (h ▸ v : P.M k') := by
  subst h; exact continuous_id

lemma continuous_castU {k k' : ℕ} (h : k = k') :
    Continuous fun v : UnitsP (P.M k) => (h ▸ v : UnitsP (P.M k')) := by
  subst h; exact continuous_id

lemma castU_val {k k' : ℕ} (h : k = k') (v : UnitsP (P.M k)) :
    Units.val (show (P.M k')ˣ from (h ▸ v : UnitsP (P.M k'))) = h ▸ Units.val (show (P.M k)ˣ from v) := by
  subst h; rfl

variable (b₀) in
/-- The pulled-back disjoint pair. -/
def pbPair (p : DisjPair B b₀) : DisjPair A a₀ :=
  ⟨(pullback d b₀ p.1.1, pullback d b₀ p.1.2), pullback_disj p.2⟩

variable (b₀) in
lemma mu_pb (h : NatGrade.push d b₀ I = J) (Q : RigidSubset B b₀) : mu I (pullback (a₀ := a₀) d b₀ Q) = mu J Q :=
  (mu_pullback d b₀ I Q).trans (congrArg (fun K => mu K Q) h)

variable (b₀) in
lemma mu_pbPair (h : NatGrade.push d b₀ I = J) (p : DisjPair B b₀) :
    mu I ((pbPair (a₀ := a₀) d b₀ p).1.1 ⊔ (pbPair d b₀ p).1.2) = mu J (p.1.1 ⊔ p.1.2) := by
  rw [← mu_pb d b₀ h (p.1.1 ⊔ p.1.2), pullback_sup]
  rfl

variable (b₀) in
/-- The coordinate formula of a pointed inverse image. -/
def reindexRec (h : NatGrade.push d b₀ I = J) (r : FwdRec P I) : FwdRec P J :=
  (fun Q => mu_pb d b₀ h Q ▸ r.1 (pullback d b₀ Q), fun p => mu_pbPair d b₀ h p ▸ r.2 (pbPair d b₀ p))

variable (b₀) in
lemma cmpLabel_reindexOb' (h : NatGrade.push d b₀ I = J) (a : FwdOb P I) (p : DisjPair B b₀) :
    cmpLabel (reindexOb' d b₀ h a) p = mu_pbPair d b₀ h p ▸ cmpLabel a (pbPair d b₀ p) := by
  have hv := reindexObj_cmpVal d b₀ a.1 p.1.1 p.1.2 p.2
  have e' : P.morGrade (P.comp (P.ident (a.1.ob (pullback (a₀ := a₀) d b₀ (p.1.1 ⊔ p.1.2))))
      (a.1.cmpVal (pullback d b₀ p.1.1) (pullback d b₀ p.1.2) (pullback_disj p.2))
      ((P.tgt_ident _).trans (by rw [MayObj.src_cmpVal, pullback_sup]))) = mu J (p.1.1 ⊔ p.1.2) :=
    (P.morGrade_comp _ _ _).trans ((P.morGrade_ident _).trans ((a.2 _).trans (mu_pb d b₀ h _)))
  change P.labelAt _ _ = _
  refine (P.labelAt_congr hv _ e').trans ?_
  rw [P.labelAt_comp _ _ _ e' ((P.morGrade_ident _).trans ((a.2 _).trans (mu_pb d b₀ h _)))
    ((cmp_grade a (pbPair d b₀ p)).trans (mu_pbPair d b₀ h p)), P.labelAt_ident, one_mul]
  exact labelAt_trans _ (cmp_grade a (pbPair d b₀ p)) _ _

variable (b₀) in
lemma fwdRec_reindexOb' (h : NatGrade.push d b₀ I = J) (a : FwdOb P I) :
    fwdRec (reindexOb' d b₀ h a) = reindexRec d b₀ h (fwdRec a) :=
  Prod.ext (funext fun Q => ptAt_trans _ (a.2 _) (mu_pb d b₀ h Q) _)
    (funext fun p => cmpLabel_reindexOb' d b₀ h a p)

variable (b₀) in
lemma continuous_reindexRec (h : NatGrade.push d b₀ I = J) : Continuous (reindexRec (P := P) d b₀ h) := by
  refine Continuous.prodMk (continuous_pi fun Q => ?_) (continuous_pi fun p => ?_)
  · exact (continuous_castV (mu_pb d b₀ h Q)).comp ((continuous_apply (pullback d b₀ Q)).comp continuous_fst)
  · exact (continuous_castM (mu_pbPair d b₀ h p)).comp ((continuous_apply (pbPair d b₀ p)).comp continuous_snd)

variable (b₀) in
/-- **Pointed inverse images are continuous on objects of `𝓜_I(A)`.** -/
theorem continuous_reindexOb' (h : NatGrade.push d b₀ I = J) : Continuous (reindexOb' (P := P) d b₀ h) :=
  continuous_to_fwdOb (by
    simp only [fwdRec_reindexOb']
    exact (continuous_reindexRec d b₀ h).comp continuous_fwdRec)

variable (b₀) in
lemma pairUnit_reindexOb' (h : NatGrade.push d b₀ I = J) (a : FwdOb P I) (p : DisjPair B b₀) :
    pairUnit (reindexOb' d b₀ h a) p = mu_pbPair d b₀ h p ▸ pairUnit a (pbPair d b₀ p) :=
  Units.ext ((cmpLabel_reindexOb' d b₀ h a p).trans (castU_val (mu_pbPair d b₀ h p) (pairUnit a (pbPair d b₀ p))).symm)

variable (b₀) in
/-- **Pointed inverse images are continuous on enriched objects** (they select the stored inverses). -/
theorem continuous_reindexOb'_enr (h : NatGrade.push d b₀ I = J) :
    Continuous fun a : EnrOb P I => (show EnrOb P J from reindexOb' d b₀ h (show FwdOb P I from a)) := by
  refine continuous_to_enrOb ?_
  change Continuous fun a : EnrOb P I => (fwdRec (reindexOb' d b₀ h (show FwdOb P I from a)),
    pairUnit (reindexOb' d b₀ h (show FwdOb P I from a)))
  refine Continuous.prodMk ?_ (continuous_pi fun p => ?_)
  · exact ((continuous_reindexRec d b₀ h).comp (continuous_fst.comp continuous_enrRec)).congr
      fun a => (fwdRec_reindexOb' d b₀ h _).symm
  · exact ((continuous_castU (mu_pbPair d b₀ h p)).comp ((continuous_apply (pbPair d b₀ p)).comp
      (continuous_snd.comp continuous_enrRec))).congr fun a => (pairUnit_reindexOb' d b₀ h _ p).symm

variable (b₀) in
lemma compLabel_reindexMor' (h : NatGrade.push d b₀ I = J) (f : FwdMor P I) (Q : RigidSubset B b₀) :
    (reindexMor' d b₀ h f).compLabel Q = mu_pb d b₀ h Q ▸ f.compLabel (pullback d b₀ Q) :=
  labelAt_trans _ (f.comp_grade _) _ _

variable (b₀) in
lemma continuous_reindexLabels (h : NatGrade.push d b₀ I = J) {X : Type u} [TopologicalSpace X]
    {g : X → FwdMor P I} (hg : ∀ T, Continuous fun x => (g x).compLabel T) (Q : RigidSubset B b₀) :
    Continuous fun x => (reindexMor' d b₀ h (g x)).compLabel Q :=
  ((continuous_castM (mu_pb d b₀ h Q)).comp (hg (pullback d b₀ Q))).congr fun x =>
    (compLabel_reindexMor' d b₀ h (g x) Q).symm

variable (b₀) in
theorem continuous_reindexMor' (h : NatGrade.push d b₀ I = J) : Continuous (reindexMor' (P := P) d b₀ h) := by
  refine continuous_to_fwdMor ?_
  change Continuous fun f : FwdMor P I => (reindexOb' d b₀ h f.srcOb, reindexOb' d b₀ h f.tgtOb,
    (reindexMor' d b₀ h f).compLabel)
  exact ((continuous_reindexOb' d b₀ h).comp continuous_srcOb).prodMk
    (((continuous_reindexOb' d b₀ h).comp continuous_tgtOb).prodMk
      (continuous_pi fun Q => continuous_reindexLabels d b₀ h (fun T => continuous_compLabel T) Q))

variable (b₀) in
theorem continuous_reindexMor'_enr (h : NatGrade.push d b₀ I = J) :
    Continuous fun f : EnrMor P I => (show EnrMor P J from reindexMor' d b₀ h (show FwdMor P I from f)) := by
  refine continuous_to_enrMor ?_
  change Continuous fun f : EnrMor P I => ((show EnrOb P J from reindexOb' d b₀ h (enrSrc f)),
    (show EnrOb P J from reindexOb' d b₀ h (enrTgt f)), (reindexMor' d b₀ h (show FwdMor P I from f)).compLabel)
  exact ((continuous_reindexOb'_enr d b₀ h).comp continuous_enrSrc).prodMk
    (((continuous_reindexOb'_enr d b₀ h).comp continuous_enrTgt).prodMk
      (continuous_pi fun Q => continuous_reindexLabels d b₀ h (fun T => continuous_enrCompLabel T) Q))

variable (b₀) in
/-- **Pointed inverse images are continuous internal functors of `𝓜_I(A)`.** -/
noncomputable def reindexK (h : NatGrade.push d b₀ I = J) : KArrowFunctor (fwdK P I) (fwdK P J) where
  obMap := reindexOb' d b₀ h
  morMap := reindexMor' d b₀ h
  continuous_obMap := continuous_reindexOb' d b₀ h
  continuous_morMap := continuous_reindexMor' d b₀ h
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp f g hfg := Subtype.ext (MayArr.ext_cv rfl rfl fun S =>
    (MayArr.cv_comp f.1 g.1 (congrArg Subtype.val hfg) _).trans
      (MayArr.cv_comp (MayArr.reindex d b₀ f.1) (MayArr.reindex d b₀ g.1)
        (congrArg (MayObj.reindexObj d b₀) (congrArg Subtype.val hfg)) S).symm)

variable (b₀) in
/-- **Pointed inverse images are continuous internal functors of `𝓜_I^±(A)`.** -/
noncomputable def reindexEnrK (h : NatGrade.push d b₀ I = J) : KArrowFunctor (enrK P I) (enrK P J) where
  obMap a := show EnrOb P J from reindexOb' d b₀ h (show FwdOb P I from a)
  morMap f := show EnrMor P J from reindexMor' d b₀ h (show FwdMor P I from f)
  continuous_obMap := continuous_reindexOb'_enr d b₀ h
  continuous_morMap := continuous_reindexMor'_enr d b₀ h
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp f g hfg := (reindexK (P := P) d b₀ h).morMap_comp f g hfg

end Transport

variable (P) in
/-- **The pointed inverse images form a strict Γ-diagram** (objects). -/
noncomputable def gammaOb : GrPt ⥤ Type u where
  obj X := FwdOb P X.I
  map {X Y} f := ↾(reindexOb' (P := P) f.1 0 f.2.2)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (congrArg (fun F : MayObj P.toPermCat (Fin (X.n + 1)) 0 ⥤ _ => F.obj a.1)
      (MayObj.reindex_id (P := P.toPermCat) (a₀ := (0 : Fin (X.n + 1)))))
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (congrArg (fun F : MayObj P.toPermCat (Fin (X.n + 1)) 0 ⥤ _ => F.obj a.1)
      (MayObj.reindex_comp (P := P.toPermCat) (a₀ := (0 : Fin (X.n + 1))) f.1 0 g.1 0 g.2.1))

variable (P) in
/-- **The pointed inverse images form a strict Γ-diagram** (total arrows). -/
noncomputable def gammaMor : GrPt ⥤ Type u where
  obj X := FwdMor P X.I
  map {X Y} f := ↾(reindexMor' (P := P) f.1 0 f.2.2)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro g
    have hob := congrArg (fun F : MayObj P.toPermCat (Fin (X.n + 1)) 0 ⥤ _ => F.obj)
      (MayObj.reindex_id (P := P.toPermCat) (a₀ := (0 : Fin (X.n + 1))))
    refine Subtype.ext (MayArr.ext_cv (congrFun hob _) (congrFun hob _) fun S => ?_)
    change g.1.cv (pullback id 0 S) = g.1.cv S
    rw [pullback_id]
  map_comp {X Y Z} f h := by
    apply ConcreteCategory.hom_ext
    intro g
    have hob := congrArg (fun F : MayObj P.toPermCat (Fin (X.n + 1)) 0 ⥤ _ => F.obj)
      (MayObj.reindex_comp (P := P.toPermCat) (a₀ := (0 : Fin (X.n + 1))) f.1 0 h.1 0 h.2.1)
    refine Subtype.ext (MayArr.ext_cv (congrFun hob _) (congrFun hob _) fun S => ?_)
    change g.1.cv (pullback (h.1 ∘ f.1) 0 S) = g.1.cv (pullback f.1 0 (pullback h.1 0 S))
    rw [pullback_comp h.1 h.2.1]

end InversePair

end StableAdams.SectionedFibrationClassification
