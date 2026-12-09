module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.GluingEquiv
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornFiltration
import StableAdams.AlgebraicTopology.Quasicategory.Slice.JoinIdentification

@[expose] public section

/-!
# Relative finite suffix slices are right fibrations

For `p : E → S`, face complexes `K ⊆ L ⊆ Δ[m]` and `τ : L → E`, let
`D = E_{/K} ×_{S_{/K}} S_{/L}` be the degreewise pullback. If `p` is an inner fibration then
`q : E_{/L} → D` is a right fibration: a right-horn lifting problem for `q` is, by the finite
gluing equivalence, an extension problem for `(Λ^i[r] ⋆ L) ∪ (Δ[r] ⋆ K) ↪ Δ[r] ⋆ L` against `p`,
which is solved by the inner filtration.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex

variable {r m : ℕ}

/-! ### The gluing equivalence in both directions -/

lemma restrictJoin_glue {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex} {C : SSet.{u}}
    {τ : (K : SSet.{u}) ⟶ C} (φ : (A : SSet.{u}) ⟶ slice K τ) : restrictJoin (glue φ) (sufIncl_glue φ) = φ :=
  (gluingEquiv A K τ).symm_apply_apply φ

lemma glue_restrictJoin {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex} {C : SSet.{u}}
    {τ : (K : SSet.{u}) ⟶ C} (F : (join A K : SSet.{u}) ⟶ C) (hF : sufIncl A K ≫ F = τ) :
    glue (restrictJoin F hF) = F :=
  congrArg Subtype.val ((gluingEquiv A K τ).apply_symm_apply ⟨F, hF⟩)

lemma eq_of_restrictJoin_eq {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex}
    {C : SSet.{u}} {τ : (K : SSet.{u}) ⟶ C} {F F' : (join A K : SSet.{u}) ⟶ C} (hF : sufIncl A K ≫ F = τ)
    (hF' : sufIncl A K ≫ F' = τ) (h : restrictJoin F hF = restrictJoin F' hF') : F = F' := by
  rw [← glue_restrictJoin F hF, ← glue_restrictJoin F' hF', h]

/-! ### The relative pullback -/

variable {E S : SSet.{u}} (p : E ⟶ S) {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L)
  (τ : (L : SSet.{u}) ⟶ E)

/-- `S_{/L} → S_{/K}`. -/
abbrev resS : slice L (τ ≫ p) ⟶ slice K (Subcomplex.homOfLE h ≫ τ ≫ p) := sliceRestrict h (τ ≫ p)

/-- `E_{/K} → S_{/K}`. -/
abbrev postK : slice K (Subcomplex.homOfLE h ≫ τ) ⟶ slice K (Subcomplex.homOfLE h ≫ τ ≫ p) :=
  slicePost K (Subcomplex.homOfLE h ≫ τ) p

/-- **The degreewise pullback `D = E_{/K} ×_{S_{/K}} S_{/L}`.** -/
def relPullback : SSet.{u} where
  obj U := {x : (slice K (Subcomplex.homOfLE h ≫ τ)).obj U × (slice L (τ ≫ p)).obj U //
    (postK p h τ).app U x.1 = (resS p h τ).app U x.2}
  map {U V} φ := ↾fun x => ⟨((slice K _).map φ x.1.1, (slice L _).map φ x.1.2), by
    rw [NatTrans.naturality_apply, x.2, ← NatTrans.naturality_apply]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)

/-- The first projection `D → E_{/K}`. -/
def relFst : relPullback p h τ ⟶ slice K (Subcomplex.homOfLE h ≫ τ) where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

/-- The second projection `D → S_{/L}`. -/
def relSnd : relPullback p h τ ⟶ slice L (τ ≫ p) where
  app _ := ↾fun x => x.1.2
  naturality _ _ _ := rfl

lemma relFst_postK : relFst p h τ ≫ postK p h τ = relSnd p h τ ≫ resS p h τ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact x.2

lemma relPullback_hom_ext {X : SSet.{u}} {f g : X ⟶ relPullback p h τ}
    (h₁ : f ≫ relFst p h τ = g ≫ relFst p h τ) (h₂ : f ≫ relSnd p h τ = g ≫ relSnd p h τ) : f = g := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply Subtype.ext
  exact Prod.ext (congrArg (fun F => F.app U x) h₁) (congrArg (fun F => F.app U x) h₂)

/-- The map into `D` from a compatible pair. -/
def relLift {X : SSet.{u}} (f : X ⟶ slice K (Subcomplex.homOfLE h ≫ τ)) (g : X ⟶ slice L (τ ≫ p))
    (w : f ≫ postK p h τ = g ≫ resS p h τ) : X ⟶ relPullback p h τ where
  app U := ↾fun x => ⟨(f.app U x, g.app U x), congrArg (fun F => F.app U x) w⟩
  naturality U V φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change f.app V (X.map φ x) = (slice K (Subcomplex.homOfLE h ≫ τ)).map φ (f.app U x)
      exact NatTrans.naturality_apply f φ x
    · change g.app V (X.map φ x) = (slice L (τ ≫ p)).map φ (g.app U x)
      exact NatTrans.naturality_apply g φ x

@[reassoc (attr := simp)]
lemma relLift_fst {X : SSet.{u}} (f : X ⟶ slice K (Subcomplex.homOfLE h ≫ τ)) (g : X ⟶ slice L (τ ≫ p)) (w) :
    relLift p h τ f g w ≫ relFst p h τ = f := rfl

@[reassoc (attr := simp)]
lemma relLift_snd {X : SSet.{u}} (f : X ⟶ slice K (Subcomplex.homOfLE h ≫ τ)) (g : X ⟶ slice L (τ ≫ p)) (w) :
    relLift p h τ f g w ≫ relSnd p h τ = g := rfl

/-- **`D` is the pullback.** -/
lemma relPullback_isPullback : IsPullback (relFst p h τ) (relSnd p h τ) (postK p h τ) (resS p h τ) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (relFst_postK p h τ)
    (fun s => relLift p h τ s.fst s.snd s.condition) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h₁ h₂ => relPullback_hom_ext p h τ (h₁.trans rfl) (h₂.trans rfl)))

lemma sliceRestrict_slicePost_hom : sliceRestrict h τ ≫ postK p h τ = slicePost L τ p ≫ resS p h τ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  exact Subtype.ext (sliceRestrict_slicePost h τ p f)

/-- **The comparison map `q : E_{/L} → D`.** -/
def relQ : slice L τ ⟶ relPullback p h τ :=
  relLift p h τ (sliceRestrict h τ) (slicePost L τ p) (sliceRestrict_slicePost_hom p h τ)

lemma restrictJoin_congr {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex}
    {C : SSet.{u}} {τ : (K : SSet.{u}) ⟶ C} {F F' : (join A K : SSet.{u}) ⟶ C} (e : F = F')
    (hF : sufIncl A K ≫ F = τ) (hF' : sufIncl A K ≫ F' = τ) : restrictJoin F hF = restrictJoin F' hF' := by
  subst e; rfl

lemma join_inf_join {A A' : (Δ[r] : SSet.{u}).Subcomplex} {K K' : (Δ[m] : SSet.{u}).Subcomplex} :
    join A K ⊓ join A' K' = join (A ⊓ A') (K ⊓ K') := by
  ext U z
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _)
  rw [le_inf_iff, le_inf_iff]
  tauto

/-! ### `q` is a right fibration -/

/-- **A right-horn lifting problem for `q` is solved through the join filtration.** -/
theorem relQ_hasLiftingProperty [InnerFibration p] {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
    HasLiftingProperty (horn.{u} (n + 1) i).ι (relQ p h τ) := by
  constructor
  intro t b sq
  let Λ := horn.{u} (n + 1) i
  let T := (⊤ : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let F := glue t
  have hF : sufIncl Λ L ≫ F = τ := sufIncl_glue t
  let b₁ : (T : SSet.{u}) ⟶ slice K (Subcomplex.homOfLE h ≫ τ) := T.ι ≫ b ≫ relFst p h τ
  let b₂ : (T : SSet.{u}) ⟶ slice L (τ ≫ p) := T.ι ≫ b ≫ relSnd p h τ
  let G₁ := glue b₁
  let G₂ := glue b₂
  have e1 : t ≫ sliceRestrict h τ = Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ b₁ := by
    change t ≫ relQ p h τ ≫ relFst p h τ = Λ.ι ≫ b ≫ relFst p h τ
    rw [← Category.assoc, sq.w, Category.assoc]
  have e2 : t ≫ slicePost L τ p = Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ b₂ := by
    change t ≫ relQ p h τ ≫ relSnd p h τ = Λ.ι ≫ b ≫ relSnd p h τ
    rw [← Category.assoc, sq.w, Category.assoc]
  have e3 : b₁ ≫ postK p h τ = b₂ ≫ resS p h τ := by
    change T.ι ≫ b ≫ relFst p h τ ≫ postK p h τ = T.ι ≫ b ≫ relSnd p h τ ≫ resS p h τ
    rw [relFst_postK]
  let bsq : Subcomplex.BicartSq (join Λ K) (join Λ L) (join T K) (hornDom i L K) :=
    { sup_eq := rfl
      inf_eq := by rw [join_inf_join, inf_top_eq, inf_eq_right.2 h] }
  have agree : Subcomplex.homOfLE bsq.le₁₂ ≫ F = Subcomplex.homOfLE bsq.le₁₃ ≫ G₁ := by
    refine eq_of_restrictJoin_eq (τ := Subcomplex.homOfLE h ≫ τ)
      (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, hF])
      (by rw [← Category.assoc]; exact sufIncl_glue b₁) ?_
    rw [restrictJoin_restrict h F hF, restrictJoin_congr rfl _ (sufIncl_glue t), restrictJoin_glue,
      restrictJoin_homOfLE (le_top : Λ ≤ T) G₁ (sufIncl_glue b₁), restrictJoin_glue, e1]
  let G : (hornDom i L K : SSet.{u}) ⟶ E := bsq.isPushout.desc F G₁ agree
  have hGl : Subcomplex.homOfLE bsq.le₂₄ ≫ G = F := bsq.isPushout.inl_desc _ _ _
  have hGr : Subcomplex.homOfLE bsq.le₃₄ ≫ G = G₁ := bsq.isPushout.inr_desc _ _ _
  have wsq : G ≫ p = Subcomplex.homOfLE (hornDom_le i L h) ≫ G₂ := by
    refine bsq.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hGl, Subcomplex.homOfLE_comp_assoc]
      refine eq_of_restrictJoin_eq (τ := τ ≫ p) (by rw [← Category.assoc, hF])
        (by rw [← Category.assoc]; exact sufIncl_glue b₂) ?_
      rw [restrictJoin_comp F hF p, restrictJoin_congr rfl _ (sufIncl_glue t), restrictJoin_glue,
        restrictJoin_homOfLE (le_top : Λ ≤ T) G₂ (sufIncl_glue b₂), restrictJoin_glue, e2]
    · rw [← Category.assoc, hGr, Subcomplex.homOfLE_comp_assoc]
      refine eq_of_restrictJoin_eq (τ := Subcomplex.homOfLE h ≫ τ ≫ p)
        (by rw [← Category.assoc, sufIncl_glue b₁, Category.assoc])
        (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, sufIncl_glue b₂]) ?_
      rw [restrictJoin_comp G₁ (sufIncl_glue b₁) p, restrictJoin_glue,
        restrictJoin_restrict h G₂ (sufIncl_glue b₂), restrictJoin_glue]
      exact e3
  have csq : CommSq G (Subcomplex.homOfLE (hornDom_le i L h)) p G₂ := ⟨wsq⟩
  have := hornDom_hasLiftingProperty i hi h p
  let l := csq.lift
  have hl1 : Subcomplex.homOfLE (hornDom_le i L h) ≫ l = G := csq.fac_left
  have hl2 : l ≫ p = G₂ := csq.fac_right
  have hl : sufIncl T L ≫ l = τ := by
    calc sufIncl T L ≫ l = sufIncl Λ L ≫ Subcomplex.homOfLE bsq.le₂₄ ≫
          (Subcomplex.homOfLE (hornDom_le i L h) ≫ l) := rfl
      _ = τ := by rw [hl1, hGl, hF]
  have hTL : Subcomplex.homOfLE (join_mono (le_top : Λ ≤ T) le_rfl) ≫ l = F := by
    rw [← hGl, ← hl1]; rfl
  have hKL : Subcomplex.homOfLE (join_mono (le_rfl : T ≤ T) h) ≫ l = G₁ := by
    rw [← hGr, ← hl1]; rfl
  refine ⟨⟨{ l := (Subcomplex.topIso _).inv ≫ restrictJoin l hl, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ restrictJoin l hl = t
    rw [← restrictJoin_homOfLE (le_top : Λ ≤ T) l hl, restrictJoin_congr hTL _ hF]
    exact restrictJoin_glue t
  · refine relPullback_hom_ext p h τ ?_ ?_
    · change (Subcomplex.topIso _).inv ≫ restrictJoin l hl ≫ sliceRestrict h τ = b ≫ relFst p h τ
      rw [← restrictJoin_restrict h l hl, restrictJoin_congr hKL _ (sufIncl_glue b₁), restrictJoin_glue]
      change (Subcomplex.topIso _).inv ≫ T.ι ≫ b ≫ relFst p h τ = _
      rw [← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]
    · change (Subcomplex.topIso _).inv ≫ restrictJoin l hl ≫ slicePost L τ p = b ≫ relSnd p h τ
      rw [← restrictJoin_comp l hl p, restrictJoin_congr hl2 _ (sufIncl_glue b₂), restrictJoin_glue]
      change (Subcomplex.topIso _).inv ≫ T.ι ≫ b ≫ relSnd p h τ = _
      rw [← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]

/-- **`q : E_{/L} → E_{/K} ×_{S_{/K}} S_{/L}` is a right fibration** for an inner fibration `p`. -/
theorem relQ_rightFibration [InnerFibration p] : rightFibrations (relQ p h τ) := by
  intro _ _ j hj
  cases hj with
  | intro i h0 => exact relQ_hasLiftingProperty p h τ i h0

/-! ### Absolute suffix slices of a quasicategory -/

lemma rightFibrations_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] : rightFibrations f :=
  MorphismProperty.rlp_of_isIso _ f

instance (U : SimplexCategoryᵒᵖ) {C : SSet.{u}} (τ : (L : SSet.{u}) ⟶ C) :
    Subsingleton ((slice L (τ ≫ terminal.from C)).obj U) :=
  ⟨fun _ _ => Subtype.ext (terminal.hom_ext _ _)⟩

instance isIso_relFst_terminal {C : SSet.{u}} (τ : (L : SSet.{u}) ⟶ C) :
    IsIso (relFst (terminal.from C) h τ) := by
  have : ∀ U, IsIso ((relFst (terminal.from C) h τ).app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun x y e => Subtype.ext (Prod.ext e (Subsingleton.elim _ _)), fun x => ?_⟩
    exact ⟨⟨(x, ⟨terminal.from _, terminal.hom_ext _ _⟩), Subtype.ext (terminal.hom_ext _ _)⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- **For a quasicategory `C`, restriction `C_{/L} → C_{/K}` is a right fibration.** -/
theorem sliceRestrict_rightFibration {C : SSet.{u}} [Quasicategory C] (τ : (L : SSet.{u}) ⟶ C) :
    rightFibrations (sliceRestrict h τ) := by
  have hq := relQ_rightFibration (terminal.from C) h τ
  have : sliceRestrict h τ = relQ (terminal.from C) h τ ≫ relFst (terminal.from C) h τ := rfl
  rw [this]
  exact rightFibrations_closure.1.comp_mem _ _ hq (rightFibrations_of_isIso _)

/-- **For a quasicategory `C`, prefix restriction `C_{/K} → C` is a right fibration** (the identity
up to `C_{/∅} = C` when `K` is empty). -/
theorem sliceProj_rightFibration {C : SSet.{u}} [Quasicategory C] (τ : (K : SSet.{u}) ⟶ C) :
    rightFibrations (sliceProj K τ) := by
  have e : sliceProj K τ = sliceRestrict (bot_le : ⊥ ≤ K) τ ≫ sliceProj ⊥ _ := rfl
  rw [e]
  exact rightFibrations_closure.1.comp_mem _ _ (sliceRestrict_rightFibration bot_le τ)
    (rightFibrations_of_isIso _)

/-! ### Quasicategory base -/

/-- The prefix projection `r : D → E`. -/
def relR : relPullback p h τ ⟶ E := relFst p h τ ≫ sliceProj K (Subcomplex.homOfLE h ≫ τ)

/-- **If `S` is a quasicategory, so is `E`, and the prefix projection `r : D → E` is a right
fibration**; `D → E_{/K}` is the pullback of the right fibration `S_{/L} → S_{/K}`. -/
theorem relR_rightFibration [InnerFibration p] [Quasicategory S] :
    Quasicategory E ∧ rightFibrations (relFst p h τ) ∧ rightFibrations (relR p h τ) := by
  have hE : Quasicategory E := quasicategory_of_innerFibration p
  have hfst : rightFibrations (relFst p h τ) :=
    rightFibrations_closure.2.1.of_isPullback (relPullback_isPullback p h τ).flip
      (sliceRestrict_rightFibration h (τ ≫ p))
  exact ⟨hE, hfst, rightFibrations_closure.1.comp_mem _ _ hfst (sliceProj_rightFibration _)⟩

end OrdJoin

end StableAdams.SectionedFibrationClassification
