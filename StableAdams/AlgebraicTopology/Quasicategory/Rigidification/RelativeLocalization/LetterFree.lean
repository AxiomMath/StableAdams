module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.FreeSimplicialCategory
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizedCubeFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.SelfLocalization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Letter-free morphisms of `S(𝔖K, 𝔖L)` and the free groupoid on the `L`-beads

For a monomorphism `i : L ⟶ K` surjective on vertices:

* `φQ`, `ψQ`: the quiver maps between the `L`-bead generators of `𝔖L_q` and of `𝔖K_q` (push and
  pull along `i`), `Wl`, `Rl` the induced functors of free groupoids, `Wl_Rl`, `Rl_Wl`: mutually
  inverse;
* `ΛK = Lf ⋙ Th'`, `ΛL`: the free groupoids as the letter-free morphisms; `ΛL` is surjective,
  `ΛK` faithful with image the letter-free morphisms;
* `si = S(𝔖 i) : S(𝔖L, 𝔖L) ⥤ S(𝔖K, 𝔖L)`, and `siq` its degree-`q` functor of localizations;
  **`C1`**: `ΛL ⋙ siq = Wl ⋙ ΛK` in every degree `q`.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

variable {K L : SSet.{u}} (i : L ⟶ K) [Mono i]
  (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0)))) (q : ℕ)

lemma i_inj (n : ℕ) : Function.Injective (i.app (op (SimplexCategory.mk n))) :=
  (mono_iff_injective _).1 (inferInstance : Mono (i.app (op (SimplexCategory.mk n))))

/-! ### The generators -/

variable {i q}

/-- Push an `L`-generator. -/
def pushM {a b : KV L} (m : Mx (𝟙 L) q a b) : Mx i q (i.app _ a) (i.app _ b) :=
  ⟨nbPush i m.1, (nbPush_normal_iff i m.1).2 m.2.1, inL_push i m.1,
    (nbPush_src i _).trans (congrArg _ m.2.2.2.1), (nbPush_tgt i _).trans (congrArg _ m.2.2.2.2)⟩

/-- Pull back a bead lying in `L`. -/
def pullB (b : NB K q) (h : InL i b) : NB L q := ⟨b.m, Classical.choose h, b.F⟩

omit [Mono i] in
lemma push_pullB (b : NB K q) (h : InL i b) : nbPush i (pullB b h) = b := by
  obtain ⟨m, τ, F⟩ := b
  change (⟨m, i.app _ (Classical.choose h), F⟩ : NB K q) = ⟨m, τ, F⟩
  rw [Classical.choose_spec h]

lemma pullB_push (b : NB L q) (h : InL i (nbPush i b)) : pullB (nbPush i b) h = b := by
  obtain ⟨m, τ, F⟩ := b
  have hτ : (Classical.choose h : L.obj (op (SimplexCategory.mk (m + 1)))) = τ :=
    i_inj i _ (Classical.choose_spec h)
  exact congrArg (fun τ' => (⟨m, τ', F⟩ : NB L q)) hτ

variable (i) in
/-- The vertex bijection. -/
abbrev eV : KV L ≃ KV K := vtxEquiv i hs

lemma eV_symm_src {x : KV K} (b : NB K q) (h : InL i b) (hb : b.src = x) :
    (pullB b h).src = (eV i hs).symm x := by
  rw [Equiv.eq_symm_apply]
  change i.app _ (pullB b h).src = x
  rw [← nbPush_src, push_pullB, hb]

lemma eV_symm_tgt {y : KV K} (b : NB K q) (h : InL i b) (hb : b.tgt = y) :
    (pullB b h).tgt = (eV i hs).symm y := by
  rw [Equiv.eq_symm_apply]
  change i.app _ (pullB b h).tgt = y
  rw [← nbPush_tgt, push_pullB, hb]

/-- Pull back a `K`-generator lying in `L`. -/
def pullM {x y : KV K} (m : Mx i q x y) :
    Mx (𝟙 L) q ((eV i hs).symm x) ((eV i hs).symm y) :=
  ⟨pullB m.1 m.2.2.1, (nbPush_normal_iff i _).1 ((push_pullB m.1 m.2.2.1).symm ▸ m.2.1),
    ⟨_, rfl⟩, eV_symm_src hs m.1 m.2.2.1 m.2.2.2.1, eV_symm_tgt hs m.1 m.2.2.1 m.2.2.2.2⟩

variable (i q) in
/-- **Push** on generator quivers. -/
def φQ : MQ (Mx (𝟙 L) q) ⥤q MQ (Mx i q) where
  obj a := i.app _ (show KV L from a)
  map m := pushM m

variable (i q) in
/-- **Pull** on generator quivers. -/
def ψQ : MQ (Mx i q) ⥤q MQ (Mx (𝟙 L) q) where
  obj x := (eV i hs).symm (show KV K from x)
  map m := pullM hs m

lemma mx_heq {M : KV L → KV L → Type u} {a b a' b' : KV L} {m : M a b} {m' : M a' b'}
    (ha : a = a') (hb : b = b') (h : HEq m m') :
    HEq (@Quiver.Hom.toPath (MQ M) _ a b m) (@Quiver.Hom.toPath (MQ M) _ a' b' m') := by
  subst ha hb; rw [eq_of_heq h]

lemma mxK_heq {M : KV K → KV K → Type u} {a b a' b' : KV K} {m : M a b} {m' : M a' b'}
    (ha : a = a') (hb : b = b') (h : HEq m m') :
    HEq (@Quiver.Hom.toPath (MQ M) _ a b m) (@Quiver.Hom.toPath (MQ M) _ a' b' m') := by
  subst ha hb; rw [eq_of_heq h]

lemma sub_heq {X : Type u} {V : Type u} {P : V → V → X → Prop} {a b a' b' : V}
    {m : {x // P a b x}} {m' : {x // P a' b' x}} (ha : a = a') (hb : b = b') (h : m.1 = m'.1) :
    HEq m m' := by
  subst ha hb; exact heq_of_eq (Subtype.ext h)

variable (i q) in
/-- Paths functor of the push. -/
abbrev PW : Wf (Mx (𝟙 L) q) ⥤ Wf (Mx i q) := Paths.lift (φQ i q ⋙q Paths.of _)

variable (i q) in
/-- Paths functor of the pull. -/
abbrev PR : Wf (Mx i q) ⥤ Wf (Mx (𝟙 L) q) := Paths.lift (ψQ i hs q ⋙q Paths.of _)

lemma PW_PR : PW i q ⋙ PR i hs q = 𝟭 _ := by
  refine pext (fun a => (eV i hs).symm_apply_apply a) fun a b m => ?_
  have e1 : (PW i q).map m.toPath = @Quiver.Hom.toPath (MQ (Mx i q)) _ _ _ (pushM m) :=
    Paths.lift_toPath _ _
  have e2 : (PR i hs q).map (@Quiver.Hom.toPath (MQ (Mx i q)) _ _ _ (pushM m)) =
      @Quiver.Hom.toPath (MQ (Mx (𝟙 L) q)) _ _ _ (pullM hs (pushM m)) :=
    Paths.lift_toPath _ _
  refine (heq_of_eq ((congrArg (PR i hs q).map e1).trans e2)).trans ?_
  refine mx_heq ((eV i hs).symm_apply_apply a) ((eV i hs).symm_apply_apply b) ?_
  refine sub_heq (P := fun a b x => x.Normal ∧ InL (𝟙 L) x ∧ x.src = a ∧ x.tgt = b)
    ((eV i hs).symm_apply_apply a) ((eV i hs).symm_apply_apply b) ?_
  exact pullB_push m.1 _

lemma PR_PW : PR i hs q ⋙ PW i q = 𝟭 _ := by
  refine pext (fun x => (eV i hs).apply_symm_apply x) fun x y m => ?_
  have e1 : (PR i hs q).map m.toPath = @Quiver.Hom.toPath (MQ (Mx (𝟙 L) q)) _ _ _ (pullM hs m) :=
    Paths.lift_toPath _ _
  have e2 : (PW i q).map (@Quiver.Hom.toPath (MQ (Mx (𝟙 L) q)) _ _ _ (pullM hs m)) =
      @Quiver.Hom.toPath (MQ (Mx i q)) _ _ _ (pushM (pullM hs m)) :=
    Paths.lift_toPath _ _
  refine (heq_of_eq ((congrArg (PW i q).map e1).trans e2)).trans ?_
  refine mxK_heq ((eV i hs).apply_symm_apply x) ((eV i hs).apply_symm_apply y) ?_
  refine sub_heq (P := fun a b x => x.Normal ∧ InL i x ∧ x.src = a ∧ x.tgt = b)
    ((eV i hs).apply_symm_apply x) ((eV i hs).apply_symm_apply y) ?_
  exact push_pullB m.1 _

variable (i q) in
lemma Wl_inv : (⊤ : MorphismProperty (Wf (Mx (𝟙 L) q))).IsInvertedBy
    (PW i q ⋙ (⊤ : MorphismProperty (Wf (Mx i q))).Q) :=
  fun _ _ _ _ => MorphismProperty.Q_inverts _ _ trivial

variable (i q) in
lemma Rl_inv : (⊤ : MorphismProperty (Wf (Mx i q))).IsInvertedBy
    (PR i hs q ⋙ (⊤ : MorphismProperty (Wf (Mx (𝟙 L) q))).Q) :=
  fun _ _ _ _ => MorphismProperty.Q_inverts _ _ trivial

variable (i q) in
/-- **The free-groupoid functor of the push.** -/
def Wl : LW (Mx (𝟙 L) q) ⥤ LW (Mx i q) := Localization.Construction.lift _ (Wl_inv i q)

variable (i q) in
/-- **The free-groupoid functor of the pull.** -/
def Rl : LW (Mx i q) ⥤ LW (Mx (𝟙 L) q) := Localization.Construction.lift _ (Rl_inv i hs q)

lemma Wl_Rl : Wl i q ⋙ Rl i hs q = 𝟭 _ := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Wl, Localization.Construction.fac, Functor.assoc, Rl,
    Localization.Construction.fac, ← Functor.assoc, PW_PR, Functor.id_comp, Functor.comp_id]

lemma Rl_Wl : Rl i hs q ⋙ Wl i q = 𝟭 _ := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Rl, Localization.Construction.fac, Functor.assoc, Wl,
    Localization.Construction.fac, ← Functor.assoc, PR_PW, Functor.id_comp, Functor.comp_id]

/-! ### Letter-free morphisms are the free groupoid -/

variable (i q) in
/-- `ΛK : W[W⁻¹] ⥤ 𝔖K_q[markLq⁻¹]`. -/
abbrev ΛK : LW (Mx i q) ⥤ (markLq i q).Localization := Lf (Mx i q) (Ex i q) ⋙ Th' i q

variable (L q) in
/-- `ΛL : W[W⁻¹] ⥤ 𝔖L_q[𝔖L_q⁻¹]`. -/
abbrev ΛL : LW (Mx (𝟙 L) q) ⥤ (markLq (𝟙 L) q).Localization :=
  Lf (Mx (𝟙 L) q) (Ex (𝟙 L) q) ⋙ Th' (𝟙 L) q

lemma map_eq_of_comp_id {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⋙ G = 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    G.map (F.map f) = eqToHom (Functor.congr_obj h X) ≫ f ≫ eqToHom (Functor.congr_obj h Y).symm := by
  have := Functor.congr_hom h f
  simpa using this

omit [Mono i] in
lemma Th_Th'_map {X Y : (markLq i q).Localization} (g : X ⟶ Y) :
    (Th' i q).map ((Th i q).map g) = g := by
  have := Functor.congr_hom (Th_Th' i q) g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

omit [Mono i] in
lemma Th'_Th_map {X Y : LC (Mx i q) (Ex i q)} (g : X ⟶ Y) :
    (Th i q).map ((Th' i q).map g) = g := by
  have := Functor.congr_hom (Th'_Th i q) g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

omit [Mono i] in
lemma Psi_Ev_map {X Y : LC (Mx i q) (Ex i q)} (g : X ⟶ Y) :
    (Ev _ _).map ((Psi _ _).map g) = g := by
  have := Functor.congr_hom (Psi_Ev (M := Mx i q) (E := Ex i q)) g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

omit [Mono i] in
/-- **Letter-free morphisms are in the image of `ΛK`.** -/
lemma ΛK_surj {x y : KV K} (h : (markLq i q).Q.obj (toDeg q (rob x)) ⟶
    (markLq i q).Q.obj (toDeg q (rob y))) (hh : lets h = []) :
    ∃ t : lw (Mx i q) x ⟶ lw (Mx i q) y, (ΛK i q).map t = h := by
  generalize ht : (Psi (Mx i q) (Ex i q)).map ((Th i q).map h) = st
  obtain ⟨σ, t⟩ := st
  have hσ : σ = [] := by
    have : lets h = σ := by
      unfold lets strF
      rw [Functor.comp_map, ht]
    rw [← this, hh]
  subst hσ
  refine ⟨t, ?_⟩
  have e3 := congrArg (fun z => (Th' i q).map ((Ev _ _).map z)) ht
  simp only [Psi_Ev_map] at e3
  exact e3.symm.trans (Th_Th'_map h)

omit [Mono i] in
/-- `ΛK` lands in the letter-free morphisms. -/
lemma ΛK_lets {x y : KV K} (t : lw (Mx i q) x ⟶ lw (Mx i q) y) : lets ((ΛK i q).map t) = [] := by
  unfold lets strF
  rw [Functor.comp_map]
  change ((Psi _ _).map ((Th i q).map ((Th' i q).map ((Lf _ _).map t)))).1 = []
  rw [Th'_Th_map]
  exact congrArg Sigma.fst (Psi_Lf_map (M := Mx i q) (E := Ex i q) t)

omit [Mono i] in
/-- **`ΛK` is faithful.** -/
lemma ΛK_inj {x y : KV K} {t t' : lw (Mx i q) x ⟶ lw (Mx i q) y}
    (h : (ΛK i q).map t = (ΛK i q).map t') : t = t' := by
  have h1 := congrArg (fun g => (Psi _ _).map ((Th i q).map g)) h
  have e : ∀ s : lw (Mx i q) x ⟶ lw (Mx i q) y,
      (Psi _ _).map ((Th i q).map ((ΛK i q).map s)) = str [] s := fun s =>
    (congrArg (Psi _ _).map (Th'_Th_map ((Lf _ _).map s))).trans
      (Psi_Lf_map (M := Mx i q) (E := Ex i q) s)
  have h2 := (e t).symm.trans (h1.trans (e t'))
  exact eq_of_heq (Sigma.mk.inj h2).2

lemma ltrL_empty (l : Ltr (Ex (𝟙 L) q)) : False := l.2.2.2.2.1 ⟨_, rfl⟩

/-- **`ΛL` is surjective.** -/
lemma ΛL_surj {a b : KV L} (g : (markLq (𝟙 L) q).Q.obj (toDeg q (rob a)) ⟶
    (markLq (𝟙 L) q).Q.obj (toDeg q (rob b))) :
    ∃ t : lw (Mx (𝟙 L) q) a ⟶ lw (Mx (𝟙 L) q) b, (ΛL L q).map t = g := by
  generalize ht : (Psi (Mx (𝟙 L) q) (Ex (𝟙 L) q)).map ((Th (𝟙 L) q).map g) = st
  obtain ⟨σ, t⟩ := st
  have hσ : σ = [] := by
    cases σ with
    | nil => rfl
    | cons l _ => exact (ltrL_empty l).elim
  subst hσ
  refine ⟨t, ?_⟩
  have e3 := congrArg (fun z => (Th' (𝟙 L) q).map ((Ev _ _).map z)) ht
  simp only [Psi_Ev_map] at e3
  exact e3.symm.trans (Th_Th'_map g)

/-! ### `S(𝔖 i)` -/

variable (i) in
lemma markF_all : MarkF (allMark L) (markL i hs) (rigS i) := by
  intro n x y f _
  obtain ⟨x0⟩ := x
  obtain ⟨y0⟩ := y
  exact markLq_rigMap (i := i) (q := n) x0 y0 f

variable (i) in
/-- **`S(𝔖 i) : S(𝔖L, 𝔖L) ⥤ S(𝔖K, 𝔖L)`.** -/
def si : EnrichedFunctor SSet.{u} (SCatM (allMark L)) (SCatM (markL i hs)) :=
  SMap (rigS i) (markF_all i hs)

variable (i q) in
/-- `S(𝔖 i)` in degree `q`, as a functor of localizations. -/
abbrev siq : (markLq (𝟙 L) q).Localization ⥤ (markLq i q).Localization :=
  Ln ((rigS i).comp SSet.{u} (lFun (markL i hs))) (inverts_Fl (rigS i) (markF_all i hs)) q ⋙
    FreeCategoryGroupoidCompletion.iotaS (markL i hs) q

lemma siq_Q {X Y : Deg (RigS L) q} (f : X ⟶ Y) :
    (siq i hs q).map ((markLq (𝟙 L) q).Q.map f) =
      (markLq i q).Q.map ((degFun (rigS i) q).map f) :=
  Ln_map_Q _ _ _ f

omit [Mono i] in
lemma Th'_Q {X Y : Cf (Mx i q) (Ex i q)} (p : X ⟶ Y) :
    (Th' i q).map ((WM _ _).Q.map p) = (markLq i q).Q.map ((phiF (i := i) (q := q)).map p) :=
  lift_map_Q _ _ p

lemma Wl_Q {a b : Wf (Mx (𝟙 L) q)} (p : a ⟶ b) :
    (Wl i q).map ((⊤ : MorphismProperty (Wf (Mx (𝟙 L) q))).Q.map p) =
      (⊤ : MorphismProperty (Wf (Mx i q))).Q.map ((PW i q).map p) :=
  lift_map_Q _ _ p

/-- **`ΛL ⋙ S(𝔖 i) = Wl ⋙ ΛK`.** -/
theorem C1 : ΛL L q ⋙ siq i hs q = Wl i q ⋙ ΛK i q := by
  refine Localization.Construction.uniq _ _ (pext (fun _ => rfl) fun a b m => heq_of_eq ?_)
  change (siq i hs q).map ((Th' (𝟙 L) q).map ((Lf _ _).map
      ((⊤ : MorphismProperty (Wf (Mx (𝟙 L) q))).Q.map m.toPath))) =
    (Th' i q).map ((Lf _ _).map ((Wl i q).map
      ((⊤ : MorphismProperty (Wf (Mx (𝟙 L) q))).Q.map m.toPath)))
  erw [Wl_Q, Lf_map_Q, Lf_map_Q, Th'_Q, Th'_Q, siq_Q]

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
