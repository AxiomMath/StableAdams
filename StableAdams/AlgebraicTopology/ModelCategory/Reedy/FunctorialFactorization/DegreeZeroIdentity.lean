module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Functoriality
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Reedy factorizations with the identity in degree zero

A variant of the degree-by-degree Reedy factorization
(`StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy.Factorization`): for `f : F → G` the degree-zero stage is the
*identity* factorization `F₀ → G₀ → G₀` (so `H_x = G_x` and `p_x = 𝟙` for `deg x = 0`), and every
higher degree uses the chosen base factorization of the canonical map `a_x`. The glued middle
diagram, the two maps, their relative latching / matching maps and functoriality on arrow squares
are re-derived for this tower (`zHinf`, `ziInf`, `zpInf`, `zθInf`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.ReedyZero

open ReedyFunctorialFactorization Reedy Factorization

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}
variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {F G : R ⥤ C} (f : F ⟶ G)

variable (r) in
/-- The degree-zero stage: the identity factorization `F₀ → G₀ → G₀` (`side = true`, so the middle
object is `G₀`) or `F₀ → F₀ → G₀` (`side = false`, so the middle object is `F₀`). -/
def stage1 : Bool → Stage r f 1
  | true =>
    { H := restr r G 1
      i := Functor.whiskerLeft (lt r 1).ι f
      p := 𝟙 _
      fac := Category.comp_id _ }
  | false =>
    { H := restr r F 1
      i := 𝟙 _
      p := Functor.whiskerLeft (lt r 1).ι f
      fac := Category.id_comp _ }

variable (side : Bool) (L Q : MorphismProperty C) (fd : FactorizationData L Q)

/-- All stages: empty, then the identity in degree zero, then the chosen factorizations. -/
noncomputable def zstages : ∀ n, Stage r f n
  | 0 => stage0 f
  | 1 => stage1 r f side
  | n + 2 => step (zstages (n + 1)) L Q fd

lemma zcompat : ∀ n, ObjectProperty.ιOfLE (lt_mono r (Nat.le_succ n)) ⋙ (zstages f side L Q fd (n + 1)).H =
    (zstages f side L Q fd n).H
  | 0 => CategoryTheory.Functor.ext (fun x => absurd x.property (Nat.not_lt_zero _))
      (fun x _ _ => absurd x.property (Nat.not_lt_zero _))
  | n + 1 => step_compat (zstages f side L Q fd (n + 1)) L Q fd

/-- The tower of stages. -/
noncomputable abbrev ztower : Tower (C := C) r where
  H n := (zstages f side L Q fd n).H
  compat n := zcompat f side L Q fd n

variable {f}

lemma zstep_i_app (N : ℕ) (y : R) (hy : r.deg y < N) :
    (zstages f side L Q fd (N + 1)).i.app ⟨y, Nat.lt_succ_of_lt hy⟩ = (zstages f side L Q fd N).i.app ⟨y, hy⟩ ≫
      eqToHom (Functor.congr_obj (zcompat f side L Q fd N) ⟨y, hy⟩).symm := by
  match N, hy with
  | 0, hy => exact absurd hy (Nat.not_lt_zero _)
  | N + 1, hy => exact step_i_app (zstages f side L Q fd (N + 1)) L Q fd y hy

lemma zstep_p_app (N : ℕ) (y : R) (hy : r.deg y < N) :
    (zstages f side L Q fd (N + 1)).p.app ⟨y, Nat.lt_succ_of_lt hy⟩ =
      eqToHom (Functor.congr_obj (zcompat f side L Q fd N) ⟨y, hy⟩) ≫ (zstages f side L Q fd N).p.app ⟨y, hy⟩ := by
  match N, hy with
  | 0, hy => exact absurd hy (Nat.not_lt_zero _)
  | N + 1, hy => exact step_p_app (zstages f side L Q fd (N + 1)) L Q fd y hy

lemma zstages_i_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (zstages f side L Q fd N).i.app ⟨y, lt_of_lt_of_le hy h⟩ =
      (zstages f side L Q fd m).i.app ⟨y, hy⟩ ≫ eqToHom ((ztower f side L Q fd).objEq h y hy).symm := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [zstep_i_app side L Q fd N y (lt_of_lt_of_le hy hmN), ih]
    simp only [Category.assoc, eqToHom_trans]

lemma zstages_p_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (zstages f side L Q fd N).p.app ⟨y, lt_of_lt_of_le hy h⟩ =
      eqToHom ((ztower f side L Q fd).objEq h y hy) ≫ (zstages f side L Q fd m).p.app ⟨y, hy⟩ := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [zstep_p_app side L Q fd N y (lt_of_lt_of_le hy hmN), ih]
    simp only [eqToHom_trans_assoc]

variable (r f) in
/-- The glued middle object. -/
noncomputable abbrev zHinf : R ⥤ C := (ztower (r := r) f side L Q fd).glue

lemma zstage_i_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (zstages f side L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩ =
      (zstages f side L Q fd N).i.app ⟨x, hx⟩ ≫ eqToHom ((ztower f side L Q fd).objEq' x hx) := by
  rw [zstages_i_app (f := f) side L Q fd (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma zstage_p_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (zstages f side L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩ =
      eqToHom ((ztower f side L Q fd).objEq' x hx).symm ≫ (zstages f side L Q fd N).p.app ⟨x, hx⟩ := by
  rw [zstages_p_app (f := f) side L Q fd (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma zi_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    F.map g ≫ (zstages f side L Q fd (r.deg y + 1)).i.app ⟨y, Nat.lt_succ_self _⟩ =
      (zstages f side L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩ ≫
        (ztower f side L Q fd).mapAt N hx hy g := by
  rw [Tower.mapAt, zstage_i_top side L Q fd x hx, zstage_i_top side L Q fd y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  exact (zstages f side L Q fd N).i.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (ObjectProperty.homMk g) =≫ _

lemma zp_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    (ztower f side L Q fd).mapAt N hx hy g ≫ (zstages f side L Q fd (r.deg y + 1)).p.app ⟨y, Nat.lt_succ_self _⟩ =
      (zstages f side L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩ ≫ G.map g := by
  rw [Tower.mapAt, zstage_p_top side L Q fd x hx, zstage_p_top side L Q fd y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact (zstages f side L Q fd N).p.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (ObjectProperty.homMk g)

variable (r f) in
/-- The glued left map `F → H`. -/
noncomputable def ziInf : F ⟶ zHinf r f side L Q fd where
  app x := (zstages f side L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := zi_natural_aux side L Q fd g _ _

variable (r f) in
/-- The glued right map `H → G`. -/
noncomputable def zpInf : zHinf r f side L Q fd ⟶ G where
  app x := (zstages f side L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := zp_natural_aux side L Q fd g _ _

/-! ### Degree zero: the middle object and maps are those of the identity stage -/

lemma zHinf_obj_zero (x : R) (hx : r.deg x = 0) :
    (zHinf r f side L Q fd).obj x = (stage1 r f side).H.obj ⟨x, by omega⟩ :=
  ((ztower f side L Q fd).objEq' x (N := 1) (by omega)).symm

lemma zpInf_app_zero (x : R) (hx : r.deg x = 0) :
    (zpInf r f side L Q fd).app x =
      eqToHom (zHinf_obj_zero side L Q fd x hx) ≫ (stage1 r f side).p.app ⟨x, by omega⟩ := by
  change (zstages f side L Q fd (r.deg x + 1)).p.app ⟨x, Nat.lt_succ_self _⟩ = _
  rw [zstage_p_top side L Q fd x (N := 1) (by omega)]
  rfl

lemma ziInf_app_zero (x : R) (hx : r.deg x = 0) :
    (ziInf r f side L Q fd).app x =
      (stage1 r f side).i.app ⟨x, by omega⟩ ≫ eqToHom (zHinf_obj_zero side L Q fd x hx).symm := by
  change (zstages f side L Q fd (r.deg x + 1)).i.app ⟨x, Nat.lt_succ_self _⟩ = _
  rw [zstage_i_top side L Q fd x (N := 1) (by omega)]
  rfl

/-! ### Positive degrees: the relative maps are the chosen factors -/

lemma zhR (m : ℕ) : (lt r m).ι ⋙ zHinf r f side L Q fd = (zstages f side L Q fd m).H :=
  (ztower f side L Q fd).glue_restrict m

lemma zwhisker_iInf (m : ℕ) : Functor.whiskerLeft (lt r m).ι (ziInf r f side L Q fd) =
    (zstages f side L Q fd m).i ≫ eqToHom (zhR side L Q fd m).symm := by
  ext y
  change (zstages f side L Q fd (r.deg y.obj + 1)).i.app ⟨y.obj, _⟩ = _
  rw [zstage_i_top side L Q fd y.obj y.property]
  simp only [NatTrans.comp_app, eqToHom_app]
  rfl

lemma zwhisker_pInf (m : ℕ) : Functor.whiskerLeft (lt r m).ι (zpInf r f side L Q fd) =
    eqToHom (zhR side L Q fd m) ≫ (zstages f side L Q fd m).p := by
  ext y
  change (zstages f side L Q fd (r.deg y.obj + 1)).p.app ⟨y.obj, _⟩ = _
  rw [zstage_p_top side L Q fd y.obj y.property]
  simp only [NatTrans.comp_app, eqToHom_app]
  rfl

section Top

variable (n : ℕ) {x : R} (hx : r.deg x = n + 1)

lemma zhZ : (zHinf r f side L Q fd).obj x = (data (zstages f side L Q fd (n + 1)) L Q fd ⟨x, hx⟩).obj :=
  ((ztower f side L Q fd).objEq' x (N := n + 2) (by omega)).symm.trans (Glue.Xo_eq _ (by omega) hx)

lemma zHinf_map_dir (a : LatchObj W₂ x) :
    (zHinf r f side L Q fd).map a.hom =
      eqToHom (Functor.congr_obj (zhR side L Q fd (n + 1)) ⟨a.src, lt_of_lt_of_le a.deg_lt hx.le⟩) ≫
        latchι r (zstages f side L Q fd (n + 1)).H hx.le a ≫
          (data (zstages f side L Q fd (n + 1)) L Q fd ⟨x, hx⟩).ℓ ≫ eqToHom (zhZ side L Q fd n hx).symm := by
  have ha := a.deg_lt (r := r)
  rw [(ztower f side L Q fd).glue_map (n + 2) (by omega) (by omega), Tower.mapAt]
  change _ ≫ (Glue.extend r (data (zstages f side L Q fd (n + 1)) L Q fd)).map
    (ObjectProperty.homMk a.hom : (⟨a.src, by omega⟩ : (le r (n + 1)).FullSubcategory) ⟶
      ⟨x, hx.le⟩) ≫ _ = _
  rw [Glue.extend_map_dir _ _ a.dir, Glue.dirPart_eq _ _ _ _ hx (lt_of_lt_of_eq ha hx)]
  repeat erw [Category.assoc]
  erw [eqToHom_trans, eqToHom_trans_assoc]
  rfl

lemma zHinf_map_inv (b : MatchObj W₁ x) :
    (zHinf r f side L Q fd).map b.hom =
      eqToHom (zhZ side L Q fd n hx) ≫ (fd (a (zstages f side L Q fd (n + 1)) hx)).p ≫
        pullback.snd _ _ ≫ matchπ r (zstages f side L Q fd (n + 1)).H hx.le b ≫
          eqToHom (Functor.congr_obj (zhR side L Q fd (n + 1)) ⟨b.tgt, lt_of_lt_of_le b.deg_lt hx.le⟩).symm := by
  have hb := b.deg_lt (r := r)
  rw [(ztower f side L Q fd).glue_map (n + 2) (by omega) (by omega), Tower.mapAt]
  change _ ≫ (Glue.extend r (data (zstages f side L Q fd (n + 1)) L Q fd)).map
    (ObjectProperty.homMk b.hom : (⟨x, hx.le⟩ : (le r (n + 1)).FullSubcategory) ⟶
      ⟨b.tgt, by omega⟩) ≫ _ = _
  rw [Glue.extend_map_inv _ _ b.inv, Glue.invPart_eq _ _ _ _ hx (lt_of_lt_of_eq hb hx)]
  repeat erw [Category.assoc]
  erw [eqToHom_trans, eqToHom_trans_assoc]
  rfl

lemma zlatchMap_Hinf : latchMapAt r (zHinf r f side L Q fd) hx.le =
    eqToHom (congrArg (fun K => latching r K hx.le) (zhR side L Q fd (n + 1))) ≫
      (data (zstages f side L Q fd (n + 1)) L Q fd ⟨x, hx⟩).ℓ ≫ eqToHom (zhZ side L Q fd n hx).symm := by
  refine latching_hom_ext r _ hx.le fun a => ?_
  rw [latchι_latchMapAt, zHinf_map_dir side L Q fd n hx]
  conv_rhs => rw [← Category.assoc, latchι_eqToHom hx.le (zhR side L Q fd (n + 1)) a]
  simp only [Category.assoc]

lemma zmatchMap_Hinf : matchMapAt r (zHinf r f side L Q fd) hx.le =
    eqToHom (zhZ side L Q fd n hx) ≫ (fd (a (zstages f side L Q fd (n + 1)) hx)).p ≫
      pullback.snd _ _ ≫ eqToHom (congrArg (fun K => matching r K hx.le) (zhR side L Q fd (n + 1))).symm := by
  refine matching_hom_ext r _ hx.le fun b => ?_
  rw [matchMapAt_matchπ, zHinf_map_inv side L Q fd n hx]
  simp only [Category.assoc]
  rw [eqToHom_matchπ hx.le (zhR side L Q fd (n + 1)).symm b]

/-- **`λ_x(i)` is the chosen left factor in positive degree.** -/
noncomputable def zrelLatchIso :
    Arrow.mk (fd (a (zstages f side L Q fd (n + 1)) hx)).i ≅
      Arrow.mk (relLatchAt r (ziInf r f side L Q fd) hx.le) :=
  Arrow.isoMk (f := Arrow.mk (fd (a (zstages f side L Q fd (n + 1)) hx)).i)
    (g := Arrow.mk (relLatchAt r (ziInf r f side L Q fd) hx.le))
    (pushoutIso (Iso.refl _)
      (eqToIso (congrArg (fun K => latching r K hx.le) (zhR side L Q fd (n + 1))).symm)
      (Category.id_comp _) (by
        rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]
        rw [zwhisker_iInf, latchingMap_comp_eqToHom]))
    (eqToIso (zhZ side L Q fd n hx).symm) (by
      dsimp only [Arrow.mk_hom, eqToIso.hom]
      refine pushout.hom_ext ?_ ?_
      · rw [pushoutIso, pushout.inl_desc_assoc]
        erw [inl_relLatchAt]
        change (zstages f side L Q fd (r.deg x + 1)).i.app ⟨x, _⟩ = _
        rw [zstage_i_top side L Q fd x (N := n + 2) (by omega)]
        change iApp (zstages f side L Q fd (n + 1)) L Q fd ⟨x, hx.le⟩ ≫ _ = _
        rw [iApp_eq _ _ _ _ _ hx, φ]
        repeat erw [Category.assoc]
        erw [eqToHom_trans]
        rfl
      · rw [pushoutIso, pushout.inr_desc_assoc, Category.assoc]
        erw [inr_relLatchAt]
        rw [zlatchMap_Hinf side L Q fd n hx, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.assoc])

/-- **`μ_x(p)` is the chosen right factor in positive degree.** -/
noncomputable def zrelMatchIso :
    Arrow.mk (fd (a (zstages f side L Q fd (n + 1)) hx)).p ≅
      Arrow.mk (relMatchAt r (zpInf r f side L Q fd) hx.le) :=
  Arrow.isoMk (f := Arrow.mk (fd (a (zstages f side L Q fd (n + 1)) hx)).p)
    (g := Arrow.mk (relMatchAt r (zpInf r f side L Q fd) hx.le))
    (eqToIso (zhZ side L Q fd n hx).symm)
    (pullbackIso (Iso.refl _)
      (eqToIso (congrArg (fun K => matching r K hx.le) (zhR side L Q fd (n + 1))).symm)
      (Category.comp_id _) (by
        rw [Iso.refl_hom, Category.comp_id, eqToIso.hom]
        rw [zwhisker_pInf, matchingMap_eqToHom_comp, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]))
    (by
      dsimp only [Arrow.mk_hom, eqToIso.hom]
      refine pullback.hom_ext ?_ ?_
      · rw [pullbackIso, Category.assoc, Category.assoc, pullback.lift_fst]
        erw [relMatchAt_fst]
        change _ ≫ (zstages f side L Q fd (r.deg x + 1)).p.app ⟨x, _⟩ = _
        rw [zstage_p_top side L Q fd x (N := n + 2) (by omega)]
        change _ ≫ _ ≫ pApp (zstages f side L Q fd (n + 1)) L Q fd ⟨x, hx.le⟩ = _
        rw [pApp_eq _ _ _ _ _ hx, ψ]
        repeat erw [Category.assoc]
        erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
        erw [eqToHom_refl, Category.id_comp]
      · rw [pullbackIso, Category.assoc, Category.assoc, pullback.lift_snd]
        erw [relMatchAt_snd]
        rw [zmatchMap_Hinf side L Q fd n hx]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToIso.hom])

end Top

/-! ### Degree zero: the relative maps -/

section Zero

variable {x : R} (hx : r.deg x = 0)

include hx in
lemma isEmpty_latchObj_zero : IsEmpty (LatchObj W₂ x) :=
  ⟨fun a => by have := a.deg_lt (r := r); omega⟩

include hx in
lemma isEmpty_matchObj_zero : IsEmpty (MatchObj W₁ x) :=
  ⟨fun b => by have := b.deg_lt (r := r); omega⟩

include hx in
lemma isIso_latchingMap_zero {m : ℕ} (hm : r.deg x ≤ m) {K K' : (lt r m).FullSubcategory ⥤ C}
    (α : K ⟶ K') : IsIso (latchingMap r α hm) := by
  have := isEmpty_latchObj_zero hx
  refine ⟨colimit.desc (latchDiag r hm ⋙ K')
    ⟨_, { app := fun a => isEmptyElim a, naturality := fun a => isEmptyElim a }⟩, ?_, ?_⟩
  · exact latching_hom_ext r _ hm fun a => isEmptyElim a
  · exact latching_hom_ext r _ hm fun a => isEmptyElim a

include hx in
lemma isIso_matchingMap_zero {m : ℕ} (hm : r.deg x ≤ m) {K K' : (lt r m).FullSubcategory ⥤ C}
    (α : K ⟶ K') : IsIso (matchingMap r α hm) := by
  have := isEmpty_matchObj_zero hx
  refine ⟨limit.lift (matchDiag r hm ⋙ K)
    ⟨_, { app := fun b => isEmptyElim b, naturality := fun b => isEmptyElim b }⟩, ?_, ?_⟩
  · exact matching_hom_ext r _ hm fun b => isEmptyElim b
  · exact matching_hom_ext r _ hm fun b => isEmptyElim b

/-- In degree zero `λ_x(i)` is the left map of the identity stage. -/
noncomputable def zrelLatchIsoZero :
    Arrow.mk ((stage1 r f side).i.app ⟨x, by omega⟩) ≅
      Arrow.mk (relLatchAt r (ziInf r f side L Q fd) hx.le) := by
  have := isIso_latchingMap_zero hx hx.le
    (Functor.whiskerLeft (lt r 0).ι (ziInf r f side L Q fd))
  exact Arrow.isoMk (asIso (pushout.inl _ _)) (eqToIso (zHinf_obj_zero side L Q fd x hx).symm) (by
    dsimp only [Arrow.mk_hom, asIso_hom, eqToIso.hom]
    rw [inl_relLatchAt, ziInf_app_zero side L Q fd x hx])

/-- In degree zero `μ_x(p)` is the right map of the identity stage. -/
noncomputable def zrelMatchIsoZero :
    Arrow.mk ((stage1 r f side).p.app ⟨x, by omega⟩) ≅
      Arrow.mk (relMatchAt r (zpInf r f side L Q fd) hx.le) := by
  have := isIso_matchingMap_zero hx hx.le
    (Functor.whiskerLeft (lt r 0).ι (zpInf r f side L Q fd))
  exact Arrow.isoMk (eqToIso (zHinf_obj_zero side L Q fd x hx).symm) (asIso (pullback.fst _ _)).symm (by
    dsimp only [Arrow.mk_hom, Iso.symm_hom, asIso_inv, eqToIso.hom]
    rw [IsIso.eq_comp_inv, Category.assoc, relMatchAt_fst, zpInf_app_zero side L Q fd x hx,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

end Zero

/-! ### The factorization theorem -/

/-- **Reedy factorization with the identity in degree zero.** If the left map of the identity
stage lies in `L` in degree zero, the glued factorization has every relative latching map in `L`. -/
theorem zrelLatch_mem [L.RespectsIso]
    (h0 : ∀ x (hx : r.deg x = 0), L ((stage1 r f side).i.app ⟨x, by omega⟩)) (x : R) :
    L (relLatch r (ziInf r f side L Q fd) x) := by
  suffices ∀ n (hx : r.deg x = n), L (relLatchAt r (ziInf r f side L Q fd) hx.le) from this _ rfl
  intro n hx
  match n, hx with
  | 0, hx => exact (L.arrow_mk_iso_iff (zrelLatchIsoZero side L Q fd hx)).1 (h0 x hx)
  | n + 1, hx => exact (L.arrow_mk_iso_iff (zrelLatchIso side L Q fd n hx)).1 (fd _).hi

/-- If the right map of the identity stage lies in `Q` in degree zero, the glued factorization has
every relative matching map in `Q`. -/
theorem zrelMatch_mem [Q.RespectsIso]
    (h0 : ∀ x (hx : r.deg x = 0), Q ((stage1 r f side).p.app ⟨x, by omega⟩)) (x : R) :
    Q (relMatch r (zpInf r f side L Q fd) x) := by
  suffices ∀ n (hx : r.deg x = n), Q (relMatchAt r (zpInf r f side L Q fd) hx.le) from this _ rfl
  intro n hx
  match n, hx with
  | 0, hx => exact (Q.arrow_mk_iso_iff (zrelMatchIsoZero side L Q fd hx)).1 (h0 x hx)
  | n + 1, hx => exact (Q.arrow_mk_iso_iff (zrelMatchIso side L Q fd n hx)).1 (fd _).hp

/-! ### Functoriality on arrow squares -/

section Functorial

variable (ffd : FunctorialFactorizationData L Q)
variable {F' G' : R ⥤ C} {f' : F' ⟶ G'} {u : F ⟶ F'} {v : G ⟶ G'} (w : u ≫ f' = f ≫ v)

variable (r) in
/-- The map of identity stages over a square: `v` on middle objects `G₀` (`side = true`) or `u`
on middle objects `F₀` (`side = false`). -/
def stage1Map : ∀ side, StageMap u v (stage1 r f side) (stage1 r f' side)
  | true => ⟨Functor.whiskerLeft (lt r 1).ι v, by
      ext y
      exact (NatTrans.congr_app w y.obj).symm, by
      ext y
      change v.app y.obj ≫ 𝟙 _ = 𝟙 _ ≫ v.app y.obj
      simp⟩
  | false => ⟨Functor.whiskerLeft (lt r 1).ι u, by
      ext y
      change 𝟙 _ ≫ u.app y.obj = u.app y.obj ≫ 𝟙 _
      simp, by
      ext y
      exact NatTrans.congr_app w y.obj⟩

variable (r) in
/-- The stage maps over a square, at every level (the identity factorization's map in degree
zero is `v₀`). -/
noncomputable def zstageMaps : ∀ n, StageMap u v (zstages (r := r) f side L Q ffd.factorizationData n)
    (zstages (r := r) f' side L Q ffd.factorizationData n)
  | 0 => ⟨Functor.whiskerLeft (lt r 0).ι u, by
      ext y
      exact absurd y.property (Nat.not_lt_zero _), by
      ext y
      exact NatTrans.congr_app w y.obj⟩
  | 1 => stage1Map r w side
  | n + 2 => stepMap (zstageMaps (n + 1)) L Q ffd w

lemma zstageMaps_succ_app (N : ℕ) (y : R) (hy : r.deg y < N) :
    (zstageMaps r side L Q ffd w (N + 1)).θ.app ⟨y, Nat.lt_succ_of_lt hy⟩ =
      eqToHom (Functor.congr_obj (zcompat f side L Q ffd.factorizationData N) ⟨y, hy⟩) ≫
        (zstageMaps r side L Q ffd w N).θ.app ⟨y, hy⟩ ≫
          eqToHom (Functor.congr_obj (zcompat f' side L Q ffd.factorizationData N) ⟨y, hy⟩).symm := by
  match N, hy with
  | 0, hy => exact absurd hy (Nat.not_lt_zero _)
  | N + 1, hy => exact θApp_lt (zstageMaps r side L Q ffd w (N + 1)) L Q ffd w ⟨y, hy.le⟩ hy

lemma zstageMaps_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (zstageMaps r side L Q ffd w N).θ.app ⟨y, lt_of_lt_of_le hy h⟩ =
      eqToHom ((ztower f side L Q ffd.factorizationData).objEq h y hy) ≫
        (zstageMaps r side L Q ffd w m).θ.app ⟨y, hy⟩ ≫
          eqToHom ((ztower f' side L Q ffd.factorizationData).objEq h y hy).symm := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [zstageMaps_succ_app side L Q ffd w N y (lt_of_lt_of_le hy hmN), ih]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

lemma zstageMaps_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (zstageMaps r side L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩ =
      eqToHom ((ztower f side L Q ffd.factorizationData).objEq' x hx).symm ≫
        (zstageMaps r side L Q ffd w N).θ.app ⟨x, hx⟩ ≫
          eqToHom ((ztower f' side L Q ffd.factorizationData).objEq' x hx) := by
  rw [zstageMaps_app side L Q ffd w (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma zθ_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    (ztower f side L Q ffd.factorizationData).mapAt N hx hy g ≫
        (zstageMaps r side L Q ffd w (r.deg y + 1)).θ.app ⟨y, Nat.lt_succ_self _⟩ =
      (zstageMaps r side L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩ ≫
        (ztower f' side L Q ffd.factorizationData).mapAt N hx hy g := by
  rw [Tower.mapAt, Tower.mapAt, zstageMaps_top side L Q ffd w x hx, zstageMaps_top side L Q ffd w y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact (zstageMaps r side L Q ffd w N).θ.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩)
    (ObjectProperty.homMk g) =≫ _

/-- The glued map of middle objects over a square. -/
noncomputable def zθInf :
    zHinf r f side L Q ffd.factorizationData ⟶ zHinf r f' side L Q ffd.factorizationData where
  app x := (zstageMaps r side L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := zθ_natural_aux side L Q ffd w g _ _

lemma ziInf_zθInf : u ≫ ziInf r f' side L Q ffd.factorizationData =
    ziInf r f side L Q ffd.factorizationData ≫ zθInf side L Q ffd w :=
  NatTrans.ext (funext fun x =>
    (NatTrans.congr_app (zstageMaps r side L Q ffd w (r.deg x + 1)).wi ⟨x, Nat.lt_succ_self _⟩).symm)

lemma zθInf_zpInf : zθInf side L Q ffd w ≫ zpInf r f' side L Q ffd.factorizationData =
    zpInf r f side L Q ffd.factorizationData ≫ v :=
  NatTrans.ext (funext fun x =>
    NatTrans.congr_app (zstageMaps r side L Q ffd w (r.deg x + 1)).wp ⟨x, Nat.lt_succ_self _⟩)

end Functorial

section FunctorialLaws

variable (ffd : FunctorialFactorizationData L Q)

lemma zstageMaps_id {F G : R ⥤ C} {f : F ⟶ G} (w : 𝟙 F ≫ f = f ≫ 𝟙 G) :
    ∀ n, (zstageMaps r side L Q ffd w n).θ = 𝟙 _
  | 0 => by ext; rfl
  | 1 => by cases side <;> (ext; rfl)
  | n + 2 => by
    have ih := zstageMaps_id w (n + 1)
    ext y
    change θApp (zstageMaps r side L Q ffd w (n + 1)) L Q ffd w ⟨y.obj, _⟩ = 𝟙 _
    by_cases h : r.deg y.obj < n + 1
    · rw [θApp_lt _ _ _ _ _ _ h, ih]
      simp
    · have h' : r.deg y.obj = n + 1 := by
        have := y.property; change r.deg y.obj < n + 2 at this; omega
      rw [θApp_eq _ _ _ _ _ _ h']
      have hsq : aSquare (zstageMaps r side L Q ffd w (n + 1)) h' w = 𝟙 _ := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · refine pushout.hom_ext ?_ ?_
          · change pushout.inl _ _ ≫ Amap _ h' = pushout.inl _ _ ≫ 𝟙 _
            rw [inl_Amap]
            simp
          · change pushout.inr _ _ ≫ Amap _ h' = pushout.inr _ _ ≫ 𝟙 _
            rw [inr_Amap, ih, latchingMap_id]
            simp
        · refine pullback.hom_ext ?_ ?_
          · change Bmap _ h' ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
            rw [Bmap_fst]
            simp
          · change Bmap _ h' ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
            rw [Bmap_snd, ih, matchingMap_id]
            simp
      change _ ≫ ffd.mapZ (aSquare (zstageMaps r side L Q ffd w (n + 1)) h' w) ≫ _ = _
      rw [hsq, ffd.mapZ_id]
      simp

lemma zstageMaps_comp {F G F' G' F'' G'' : R ⥤ C} {f : F ⟶ G} {f' : F' ⟶ G'} {f'' : F'' ⟶ G''}
    {u : F ⟶ F'} {v : G ⟶ G'} {u' : F' ⟶ F''} {v' : G' ⟶ G''} (w : u ≫ f' = f ≫ v)
    (w' : u' ≫ f'' = f' ≫ v') (w'' : (u ≫ u') ≫ f'' = f ≫ (v ≫ v')) :
    ∀ n, (zstageMaps r side L Q ffd w'' n).θ =
      (zstageMaps r side L Q ffd w n).θ ≫ (zstageMaps r side L Q ffd w' n).θ
  | 0 => by ext; rfl
  | 1 => by cases side <;> (ext; rfl)
  | n + 2 => by
    have ih := zstageMaps_comp w w' w'' (n + 1)
    ext y
    change θApp (zstageMaps r side L Q ffd w'' (n + 1)) L Q ffd w'' ⟨y.obj, _⟩ =
      θApp (zstageMaps r side L Q ffd w (n + 1)) L Q ffd w ⟨y.obj, _⟩ ≫
        θApp (zstageMaps r side L Q ffd w' (n + 1)) L Q ffd w' ⟨y.obj, _⟩
    by_cases h : r.deg y.obj < n + 1
    · rw [θApp_lt _ _ _ _ _ _ h, θApp_lt _ _ _ _ _ _ h, θApp_lt _ _ _ _ _ _ h, ih]
      simp
    · have h' : r.deg y.obj = n + 1 := by
        have := y.property; change r.deg y.obj < n + 2 at this; omega
      rw [θApp_eq _ _ _ _ _ _ h', θApp_eq _ _ _ _ _ _ h', θApp_eq _ _ _ _ _ _ h']
      have hsq : aSquare (zstageMaps r side L Q ffd w'' (n + 1)) h' w'' =
          aSquare (zstageMaps r side L Q ffd w (n + 1)) h' w ≫
            aSquare (zstageMaps r side L Q ffd w' (n + 1)) h' w' := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · refine pushout.hom_ext ?_ ?_
          · change pushout.inl _ _ ≫ Amap _ h' = pushout.inl _ _ ≫ Amap _ h' ≫ Amap _ h'
            rw [inl_Amap, inl_Amap_assoc, inl_Amap]
            simp
          · change pushout.inr _ _ ≫ Amap _ h' = pushout.inr _ _ ≫ Amap _ h' ≫ Amap _ h'
            rw [inr_Amap, inr_Amap_assoc, inr_Amap, ih, latchingMap_comp_assoc]
        · refine pullback.hom_ext ?_ ?_
          · change Bmap _ h' ≫ pullback.fst _ _ = (Bmap _ h' ≫ Bmap _ h') ≫ pullback.fst _ _
            rw [Bmap_fst, Category.assoc, Bmap_fst, Bmap_fst_assoc]
            simp
          · change Bmap _ h' ≫ pullback.snd _ _ = (Bmap _ h' ≫ Bmap _ h') ≫ pullback.snd _ _
            rw [Bmap_snd, Category.assoc, Bmap_snd, Bmap_snd_assoc, ih, matchingMap_comp]
      change _ ≫ ffd.mapZ (aSquare (zstageMaps r side L Q ffd w'' (n + 1)) h' w'') ≫ _ =
        (_ ≫ ffd.mapZ (aSquare (zstageMaps r side L Q ffd w (n + 1)) h' w) ≫ _) ≫
          _ ≫ ffd.mapZ (aSquare (zstageMaps r side L Q ffd w' (n + 1)) h' w') ≫ _
      rw [hsq, ffd.mapZ_comp]
      simp

variable (r) in
/-- **The degree-zero-identity Reedy factorization as a functor on the arrow category.** -/
noncomputable def zFunctor : Arrow (R ⥤ C) ⥤ (R ⥤ C) where
  obj f := zHinf r f.hom side L Q ffd.factorizationData
  map φ := zθInf side L Q ffd (Arrow.w φ)
  map_id f := NatTrans.ext (funext fun x =>
    NatTrans.congr_app (zstageMaps_id side L Q ffd (Arrow.w (𝟙 f)) (r.deg x + 1)) ⟨x, _⟩)
  map_comp φ ψ := NatTrans.ext (funext fun x =>
    NatTrans.congr_app (zstageMaps_comp side L Q ffd (Arrow.w φ) (Arrow.w ψ)
      (Arrow.w (φ ≫ ψ)) (r.deg x + 1)) ⟨x, _⟩)

variable (r) in
/-- The natural left map `F → zHinf`. -/
noncomputable def zFunctorι : Arrow.leftFunc ⟶ zFunctor r side L Q ffd where
  app f := ziInf r f.hom side L Q ffd.factorizationData
  naturality _ _ φ := ziInf_zθInf side L Q ffd (Arrow.w φ)

variable (r) in
/-- The natural right map `zHinf → G`. -/
noncomputable def zFunctorπ : zFunctor r side L Q ffd ⟶ Arrow.rightFunc where
  app f := zpInf r f.hom side L Q ffd.factorizationData
  naturality _ _ φ := zθInf_zpInf side L Q ffd (Arrow.w φ)

end FunctorialLaws

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.ReedyZero
