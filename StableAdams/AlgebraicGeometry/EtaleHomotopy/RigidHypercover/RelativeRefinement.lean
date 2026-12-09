module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleRefinement
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed rigid refinements over a relative étale hypercovering

Let `Ω` be separably closed, `X` locally noetherian, `R` a pointed rigid hypercovering of `X` and
`w : K ⟶ R.W` a map of simplicial objects of `Sch/X` such that:

* the matching maps of `K` are étale and separated and `K₀ ⟶ X` is étale;
* `w` lifts geometric points relatively: every geometric point of `K₀`'s target lifts through
  `w₀`, and every compatible pair (a geometric point of `M_{n+1} K` and one of `R_{n+1}` over the
  same point of `M_{n+1} R`) lifts to `K_{n+1}`.

Then there is a pointed rigid hypercovering `R'` with a map `R' ⟶ R` in `HRR(X)` whose underlying
map of simplicial objects factors through `w` (`RigidHypercover.exists_pointed_over`).

The construction is that of `RigidToHypercover`, with the geometric point `k(s)` of `K_{n+1}` over
a nondegenerate point `s` of the matching object chosen to map to the *mark* of `R` at the image
point. On degeneracy-cone images the forced value already maps to a mark, because `R` is pointed
and the stage map to `R` is rigid. Consequently the induced map of the new term to `R_{n+1}` is a
pointed map of rigid covers, and the stage map to `R` extends (`RigidRefine.StageHom.next`). In
degree `0` the neighbourhoods are marked components of affine open subschemes of `K₀`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidToHypercover

namespace StableAdams.EtaleHomotopyType

namespace RigidOver

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} {K : SimplicialObject (Over X)}
  {R : RigidHypercover Ω X} (w : K ⟶ R.W)

/-- A pointed map from a preconnected scheme into the total space of a rigid cover, whose base
point goes to the mark of `x`, factors through the neighbourhood of `x`. -/
lemma exists_toNbhd {B W : Scheme.{u}} [PreconnectedSpace W] (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B)
    (x : Spec (.of Ω) ⟶ B) (g : W ⟶ A.total) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = markA A x) :
    ∃ g' : W ⟶ (A.nbhd x).U, g' ≫ Sigma.ι (fun x => (A.nbhd x).U) x = g ∧ s ≫ g' = (A.nbhd x).u := by
  obtain ⟨g', hg'⟩ := exists_fac_of_mem g (s (Classical.arbitrary _)) x (by
    rw [← Scheme.Hom.comp_apply, hs, markA, Scheme.Hom.comp_apply, sumIdx_ι])
  refine ⟨g', hg', ?_⟩
  rw [← cancel_mono (Sigma.ι (fun x => (A.nbhd x).U) x), Category.assoc, hg', hs]

/-- The mark of `R` in degree `n + 1` at a geometric point of the matching object. -/
abbrev markR (n : ℕ) (x : Spec (.of Ω) ⟶ matchingObj R.W n) :
    Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left :=
  markA (R.A n) x ≫ (R.e n).inv

lemma markR_matching (n : ℕ) (x : Spec (.of Ω) ⟶ matchingObj R.W n) :
    markR (R := R) n x ≫ matchingHom R.W n = x := by
  rw [markR, Category.assoc, ← R.w n, Iso.inv_hom_id_assoc, markA, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]

lemma decomp_mark_succ (n : ℕ) (x : Spec (.of Ω) ⟶ matchingObj R.W n) :
    (R.decomp (n + 1)).mark x = markR (R := R) n x := by
  exact (Category.assoc _ _ _).symm

/-- A mark of `R` in degree `n + 1` is the mark at its image in the matching object. -/
lemma isMark_eq (n : ℕ) (t : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left)
    (ht : (R.decomp (n + 1)).IsMark t) : t = markR (R := R) n (t ≫ matchingHom R.W n) := by
  obtain ⟨x, rfl⟩ := ht
  have := decomp_mark_succ (R := R) n x
  rw [this]
  exact congrArg (markR (R := R) n) (markR_matching (R := R) n x).symm

variable {n : ℕ} {V : SimplicialObject.Truncated (Over X) n}
  (φ : V ⟶ (SimplicialObject.truncation n).obj K) (S : Stage Ω n V)
  (H : RigidRefine.StageHom S R)

lemma Mφ_comp (hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ) :
    Mφ φ ≫ (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left = RigidRefine.Mφ H := by
  rw [← Over.comp_left, ← NatTrans.comp_app]
  change ((coskMap φ ≫ coskMap ((SimplicialObject.truncation n).map w)).app _).left = _
  rw [← Functor.map_comp, hφ]

/-- The value of a degenerate point maps to the mark of `R`. -/
lemma val_w (hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ) (hR : R.Pointed)
    {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [he : Epi e]
    (i : (S.decomp b.len hb).I) :
    val φ S hb e i ≫ (w.app (op ⦋n + 1⦌)).left =
      markR (R := R) n (pt S hb e i ≫ RigidRefine.Mφ H) := by
  have hnat : (Kdeg K hb e).left ≫ (w.app (op ⦋n + 1⦌)).left =
      (w.app (op b)).left ≫ (R.W.map e.op).left :=
    (Over.comp_left ..).symm.trans ((congrArg CommaMorphism.left (w.naturality e.op)).trans
      (Over.comp_left ..))
  have hφb : (φ.app (op ⟨b, hb⟩)).left ≫ (w.app (op b)).left = (H.φ.app (op ⟨b, hb⟩)).left :=
    (Over.comp_left ..).symm.trans (congrArg (fun z => (z.app (op ⟨b, hb⟩)).left) hφ)
  have h1 : val φ S hb e i ≫ (w.app (op ⦋n + 1⦌)).left =
      ((S.decomp b.len hb).mark i ≫ (H.φ.app (op ⟨b, hb⟩)).left) ≫ (R.W.map e.op).left := by
    simp only [val, Category.assoc]
    rw [hnat]
    exact congrArg ((S.decomp b.len hb).mark i ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (R.W.map e.op).left) hφb))
  have hm := H.isMark b.len hb _ ⟨i, rfl⟩
  have hm' := hR (n + 1) b.len e he _ hm
  refine h1.trans ((isMark_eq n _ hm').trans (congrArg (markR (R := R) n) ?_))
  have := H.degen_matching_left hb e
  simp only [pt, Category.assoc]
  exact congrArg ((S.decomp b.len hb).mark i ≫ ·) this

variable [IsSepClosed Ω]
  (hrel : ∀ (a : Spec (.of Ω) ⟶ matchingObj K n) (r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left),
    a ≫ (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left = r ≫ matchingHom R.W n →
      ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left,
        y ≫ matchingHom K n = a ∧ y ≫ (w.app (op ⦋n + 1⦌)).left = r)

include hrel in
lemma exists_relLift (hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ)
    (s : Spec (.of Ω) ⟶ (M V).left) :
    ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left,
      y ≫ matchingHom K n = s ≫ Mφ φ ∧
        y ≫ (w.app (op ⦋n + 1⦌)).left = markR (R := R) n (s ≫ RigidRefine.Mφ H) :=
  hrel _ _ (by rw [Category.assoc, Mφ_comp w φ S H hφ, markR_matching])

/-- **The chosen geometric point of `K_{n+1}`**, mapping to the mark of `R`. -/
def kptR (hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ)
    (s : Spec (.of Ω) ⟶ (M V).left) : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left := by
  classical
  exact if h : Nonempty (DegRep S s) then
    have r := Classical.choice h
    val φ S r.hb r.e r.i
  else (exists_relLift w φ S H hrel hφ s).choose

variable (hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ)

lemma kptR_deg {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [he : Epi e]
    (i : (S.decomp b.len hb).I) : kptR w φ S H hrel hφ (pt S hb e i) = val φ S hb e i := by
  classical
  have hne : Nonempty (DegRep S (pt S hb e i)) := ⟨⟨b, hb, e, he, i, rfl⟩⟩
  simp only [kptR, hne, ↓reduceDIte]
  set r := Classical.choice hne
  have := r.he
  exact val_eq_of_pt_eq φ S r.hb hb r.e e r.i i r.h

lemma kptR_matching (s : Spec (.of Ω) ⟶ (M V).left) :
    kptR w φ S H hrel hφ s ≫ matchingHom K n = s ≫ Mφ φ := by
  classical
  by_cases h : Nonempty (DegRep S s)
  · obtain ⟨r⟩ := h
    have := r.he
    rw [← r.h, kptR_deg w φ S H hrel hφ r.hb r.e r.i, val_matching]
  · simp only [kptR, h, ↓reduceDIte]
    exact (exists_relLift w φ S H hrel hφ s).choose_spec.1

lemma kptR_w (hR : R.Pointed) (s : Spec (.of Ω) ⟶ (M V).left) :
    kptR w φ S H hrel hφ s ≫ (w.app (op ⦋n + 1⦌)).left =
      markR (R := R) n (s ≫ RigidRefine.Mφ H) := by
  classical
  by_cases h : Nonempty (DegRep S s)
  · obtain ⟨r⟩ := h
    have := r.he
    rw [← r.h, kptR_deg w φ S H hrel hφ r.hb r.e r.i, val_w w φ S H hφ hR]
  · simp only [kptR, h, ↓reduceDIte]
    exact (exists_relLift w φ S H hrel hφ s).choose_spec.2
variable [Etale (matchingHom K n)] [IsSeparated (matchingHom K n)] [IsLocallyNoetherian X]

/-- The rigid neighbourhood of `s`: the marked component of `M ×_{M K} K_{n+1}` at
`(s, k(s))`. -/
def nbhdR (s : Spec (.of Ω) ⟶ (M V).left) : StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd Ω s :=
  haveI := isLocallyNoetherian_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhd (pullback.fst (Mφ φ) (matchingHom K n))
    (pullback.lift s (kptR w φ S H hrel hφ s) (kptR_matching w φ S H hrel hφ s).symm) s
    (pullback.lift_fst _ _ _)

/-- **The lifting cover into `K`, rigid over `R`.** -/
def LR : LiftCover S :=
  haveI := isLocallyNoetherian_M S
  { A := ⟨nbhdR w φ S H hrel hφ⟩
    a := fun hb e he i => StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift _ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (cone V hb e).left)
        (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (φ.app (op ⟨_, hb⟩)).left ≫
          (Kdeg K hb e).left) (by simp only [Category.assoc, degen_matching_left]))
      ((S.decomp _ hb).u i) (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
          simp only [Decomp.mark, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, kptR_deg w φ S H hrel hφ hb e i]
          simp only [val, Decomp.mark, Category.assoc])
    a_p := fun hb e he i => (StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc _ _ _
      (pullback.lift_fst _ _ _) _ _ _ _).trans (pullback.lift_fst _ _ _)
    a_pt := fun hb e he i => StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _ }

/-- The inclusion of the neighbourhood of `s` into `M ×_{M K} K_{n+1}`. -/
def ιR (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdR w φ S H hrel hφ s).U ⟶ pullback (Mφ φ) (matchingHom K n) :=
  haveI := isLocallyNoetherian_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι (pullback.fst (Mφ φ) (matchingHom K n))
    (pullback.lift s (kptR w φ S H hrel hφ s) (kptR_matching w φ S H hrel hφ s).symm) s
    (pullback.lift_fst _ _ _)

lemma nbhdR_p (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdR w φ S H hrel hφ s).p = ιR w φ S H hrel hφ s ≫ pullback.fst _ _ := rfl

lemma u_ιR (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdR w φ S H hrel hφ s).u ≫ ιR w φ S H hrel hφ s =
      pullback.lift s (kptR w φ S H hrel hφ s) (kptR_matching w φ S H hrel hφ s).symm := by
  have := isLocallyNoetherian_M S
  exact StableAdams.AlgebraicPermutativeCategories.RigidCover.u_compNbhdι _ _ _ _

/-- The map from the new term to `K_{n+1}` on underlying schemes. -/
def descR : (LR w φ S H hrel hφ).A.total ⟶ (K.obj (op ⦋n + 1⦌)).left :=
  Sigma.desc fun s => ιR w φ S H hrel hφ s ≫ pullback.snd (Mφ φ) (matchingHom K n)

lemma descR_matching :
    descR w φ S H hrel hφ ≫ matchingHom K n = (LR w φ S H hrel hφ).A.totalMap ≫ Mφ φ := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [descR, Sigma.ι_desc_assoc]
  exact (Category.assoc _ _ _).trans ((congrArg (ιR w φ S H hrel hφ s ≫ ·)
    pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Mφ φ)
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap (LR w φ S H hrel hφ).A s).symm).trans
        (Category.assoc _ _ _))))

/-- The new component of the map to `K`. -/
def psiR : Ynew (LR w φ S H hrel hφ) ⟶ K.obj (op ⦋n + 1⦌) :=
  Over.homMk (descR w φ S H hrel hφ) (by
    have hw := Over.w (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌))
    have hM := Over.w ((coskMap φ).app (op ⦋n + 1⦌))
    change descR w φ S H hrel hφ ≫ (K.obj (op ⦋n + 1⦌)).hom =
      (LR w φ S H hrel hφ).A.totalMap ≫ (M V).hom
    exact (congrArg (descR w φ S H hrel hφ ≫ ·) hw.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (descR_matching w φ S H hrel hφ)).trans ((Category.assoc _ _ _).trans
        (congrArg ((LR w φ S H hrel hφ).A.totalMap ≫ ·) hM)))))

lemma psiR_unit : psiR w φ S H hrel hφ ≫
    ((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌) =
    mO (LR w φ S H hrel hφ) ≫ (coskMap φ).app (op ⦋n + 1⦌) :=
  Over.OverMorphism.ext (descR_matching w φ S H hrel hφ)

lemma psiR_face (hS : S.Pointed) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    psiR w φ S H hrel hφ ≫ OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K)
      (by omega) le_rfl β =
      (data (LR w φ S H hrel hφ) hS).m ≫ (data (LR w φ S H hrel hφ) hS).π hb β ≫
        OneStep.Data.φa φ hb := by
  have h1 := coskAdj_unit_π K hb β
  have h2 := coskMap_π φ (m := ⦋n + 1⦌) hb β
  change psiR w φ S H hrel hφ ≫ K.map β.op = mO (LR w φ S H hrel hφ) ≫ π V hb β ≫ φ.app (op ⟨b, hb⟩)
  exact (congrArg (psiR w φ S H hrel hφ ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π _ hb β) (psiR_unit w φ S H hrel hφ)).trans ((Category.assoc _ _ _).trans
      (congrArg (mO (LR w φ S H hrel hφ) ≫ ·) h2))))

lemma psiR_degen (hS : S.Pointed) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) :
    (data (LR w φ S H hrel hφ) hS).lift hb e he ≫ psiR w φ S H hrel hφ = OneStep.Data.φa φ hb ≫
      OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K) le_rfl (by omega) e := by
  change liftE (LR w φ S H hrel hφ) hb e he ≫ psiR w φ S H hrel hφ = φ.app (op ⟨b, hb⟩) ≫ Kdeg K hb e
  apply Over.OverMorphism.ext
  change liftL (LR w φ S H hrel hφ) hb e he ≫ descR w φ S H hrel hφ =
    (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left
  rw [← cancel_epi (S.decomp b.len hb).iso.inv]
  have e1 : (S.decomp b.len hb).iso.inv ≫ liftL (LR w φ S H hrel hφ) hb e he =
      Sigma.desc fun i => (LR w φ S H hrel hφ).a hb e he i ≫
        Sigma.ι (fun x => ((LR w φ S H hrel hφ).A.nbhd x).U) _ := by
    rw [liftL, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, e1]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc_assoc, Category.assoc, descR, Sigma.ι_desc]
  have := isLocallyNoetherian_M S
  dsimp only [LR, ιR]
  exact (StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc _ _ _ (pullback.lift_fst _ _ _) _
    ((S.decomp b.len hb).u i) _ _).trans (pullback.lift_snd _ _ _)

/-- **The extended map to `K`.** -/
def φnextR (hS : S.Pointed) :
    Zext (LR w φ S H hrel hφ) hS ⟶ (SimplicialObject.truncation (n + 1)).obj K :=
  (data (LR w φ S H hrel hφ) hS).extendHom (W := (SimplicialObject.truncation (n + 1)).obj K) φ
    (psiR w φ S H hrel hφ) (fun hb β => psiR_face w φ S H hrel hφ hS hb β)
    (fun hb e he => psiR_degen w φ S H hrel hφ hS hb e he)

lemma trunc_φnextR (hS : S.Pointed) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (φnextR w φ S H hrel hφ hS) =
      eqToHom (trunc_Zext (LR w φ S H hrel hφ) hS) ≫ φ :=
  (data (LR w φ S H hrel hφ) hS).trunc_map_extendHom
    (W := (SimplicialObject.truncation (n + 1)).obj K) φ (psiR w φ S H hrel hφ)
    (fun hb β => psiR_face w φ S H hrel hφ hS hb β)
    (fun hb e he => psiR_degen w φ S H hrel hφ hS hb e he)

/-! ### The rigid map of covers into `R` -/

lemma exists_htotA (hR : R.Pointed) (s : Spec (.of Ω) ⟶ (M V).left) :
    ∃ g' : (nbhdR w φ S H hrel hφ s).U ⟶ ((R.A n).nbhd (s ≫ RigidRefine.Mφ H)).U,
      g' ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) (s ≫ RigidRefine.Mφ H) =
        ιR w φ S H hrel hφ s ≫ pullback.snd _ _ ≫ (w.app (op ⦋n + 1⦌)).left ≫ (R.e n).hom ∧
      (nbhdR w φ S H hrel hφ s).u ≫ g' = ((R.A n).nbhd (s ≫ RigidRefine.Mφ H)).u :=
  exists_toNbhd (R.A n) _ _ _ (by
    rw [← Category.assoc, u_ιR, pullback.lift_snd_assoc, ← Category.assoc,
      kptR_w w φ S H hrel hφ hR, markR, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The components of the rigid map of covers. -/
def htotA (hR : R.Pointed) (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdR w φ S H hrel hφ s).U ⟶ ((R.A n).nbhd (s ≫ RigidRefine.Mφ H)).U :=
  (exists_htotA w φ S H hrel hφ hR s).choose

lemma htotA_ι (hR : R.Pointed) (s : Spec (.of Ω) ⟶ (M V).left) :
    htotA w φ S H hrel hφ hR s ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) (s ≫ RigidRefine.Mφ H) =
      ιR w φ S H hrel hφ s ≫ pullback.snd _ _ ≫ (w.app (op ⦋n + 1⦌)).left ≫ (R.e n).hom :=
  (exists_htotA w φ S H hrel hφ hR s).choose_spec.1

/-- **The rigid map of covers** from the new lifting cover to the cover of `R_{n+1}`. -/
def htotR (hR : R.Pointed) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (RigidRefine.Mφ H) (LR w φ S H hrel hφ).A (R.A n) where
  a s := htotA w φ S H hrel hφ hR s
  w s := by
    have hc := htotA_ι w φ S H hrel hφ hR s
    have key : (ιR w φ S H hrel hφ s ≫ pullback.snd _ _ ≫ (w.app (op ⦋n + 1⦌)).left ≫
        (R.e n).hom) ≫ (R.A n).totalMap = (nbhdR w φ S H hrel hφ s).p ≫ RigidRefine.Mφ H := by
      rw [nbhdR_p]
      simp only [Category.assoc]
      rw [R.w n]
      congr 1
      have hu : (w.app (op ⦋n + 1⦌)).left ≫ matchingHom R.W n = matchingHom K n ≫
          (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left :=
        (Over.comp_left ..).symm.trans ((congrArg CommaMorphism.left
          (NatTrans.congr_app ((SimplicialObject.coskAdj n).unit.naturality w) (op ⦋n + 1⦌))).trans
            (Over.comp_left ..))
      rw [hu]
      rw [← Category.assoc, ← pullback.condition, Category.assoc, Mφ_comp w φ S H hφ]
    exact (congrArg (_ ≫ ·) (StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (R.A n).totalMap) hc).trans key))
  pt s := (exists_htotA w φ S H hrel hφ hR s).choose_spec.2

lemma ι_htotR_total (hR : R.Pointed) (s : Spec (.of Ω) ⟶ (M V).left) :
    Sigma.ι (fun x => ((LR w φ S H hrel hφ).A.nbhd x).U) s ≫ (htotR w φ S H hrel hφ hR).total =
      ιR w φ S H hrel hφ s ≫ pullback.snd _ _ ≫ (w.app (op ⦋n + 1⦌)).left ≫ (R.e n).hom := by
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total]
  exact htotA_ι w φ S H hrel hφ hR s

/-! ### The two extensions are compatible -/

lemma psiR_w (hR : R.Pointed) :
    psiR w φ S H hrel hφ ≫ w.app (op ⦋n + 1⦌) =
      RigidRefine.psi (LR w φ S H hrel hφ) H (htotR w φ S H hrel hφ hR) := by
  apply Over.OverMorphism.ext
  change descR w φ S H hrel hφ ≫ (w.app (op ⦋n + 1⦌)).left =
    (htotR w φ S H hrel hφ hR).total ≫ (R.e n).inv
  refine Sigma.hom_ext _ _ fun s => ?_
  have h1 := ι_htotR_total w φ S H hrel hφ hR s
  have h2 : Sigma.ι (fun x => ((LR w φ S H hrel hφ).A.nbhd x).U) s ≫ descR w φ S H hrel hφ =
      ιR w φ S H hrel hφ s ≫ pullback.snd _ _ := Sigma.ι_desc _ _
  have h3 : (ιR w φ S H hrel hφ s ≫ pullback.snd _ _) ≫ (w.app (op ⦋n + 1⦌)).left =
      (ιR w φ S H hrel hφ s ≫ pullback.snd _ _ ≫ (w.app (op ⦋n + 1⦌)).left ≫ (R.e n).hom) ≫
        (R.e n).inv := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (w.app (op ⦋n + 1⦌)).left) h2).trans
    (h3.trans ((congrArg (· ≫ (R.e n).inv) h1.symm).trans (Category.assoc _ _ _))))

lemma φnextR_comp (hS : S.Pointed) (hR : R.Pointed) :
    φnextR w φ S H hrel hφ hS ≫ (SimplicialObject.truncation (n + 1)).map w =
      RigidRefine.φnext (LR w φ S H hrel hφ) H (htotR w φ S H hrel hφ hR) hS hR := by
  apply NatTrans.ext
  funext x
  obtain ⟨⟨⟨a⟩, ha⟩⟩ := x
  change a ≤ n + 1 at ha
  rcases Nat.lt_or_ge n a with h | h
  · obtain rfl : a = n + 1 := by omega
    change (φnextR w φ S H hrel hφ hS).app (op ⟨⦋n + 1⦌, le_rfl⟩) ≫ w.app (op ⦋n + 1⦌) =
      (RigidRefine.φnext (LR w φ S H hrel hφ) H (htotR w φ S H hrel hφ hR) hS hR).app
        (op ⟨⦋n + 1⦌, le_rfl⟩)
    rw [φnextR, RigidRefine.φnext]
    erw [OneStep.Data.extendHom_app_top, OneStep.Data.extendHom_app_top]
    exact (Category.assoc _ _ _).trans (congrArg _ (psiR_w w φ S H hrel hφ hR))
  · change (φnextR w φ S H hrel hφ hS).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) ≫
        w.app (op ⦋a⦌) =
      (RigidRefine.φnext (LR w φ S H hrel hφ) H (htotR w φ S H hrel hφ hR) hS hR).app
        (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩)
    rw [φnextR, RigidRefine.φnext]
    erw [OneStep.Data.extendHom_app_low _ _ _ _ _ h, OneStep.Data.extendHom_app_low _ _ _ _ _ h]
    exact (Category.assoc _ _ _).trans (congrArg _ (congrArg (fun z => z.app (op ⟨⦋a⦌, h⟩)) hφ))
end RigidOver

namespace RigidOver

open RigidCofiltered

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} {K : SimplicialObject (Over X)}
  {R : RigidHypercover Ω X} (w : K ⟶ R.W)

/-! ### The base stage -/

section base

/-- The mark of `R` in degree `0`. -/
abbrev markR₀ (x : Spec (.of Ω) ⟶ X) : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left :=
  markA R.A₀ x ≫ R.e₀.inv

variable (h0 : ∀ r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left,
    ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋0⦌)).left, y ≫ (w.app (op ⦋0⦌)).left = r)

/-- The lifted point of `K₀`. -/
def k₀ (x : Spec (.of Ω) ⟶ X) : Spec (.of Ω) ⟶ (K.obj (op ⦋0⦌)).left := (h0 (markR₀ x)).choose

lemma k₀_w (x : Spec (.of Ω) ⟶ X) : k₀ w h0 x ≫ (w.app (op ⦋0⦌)).left = markR₀ x :=
  (h0 (markR₀ x)).choose_spec

lemma markR₀_hom (x : Spec (.of Ω) ⟶ X) : markR₀ (R := R) x ≫ (R.W.obj (op ⦋0⦌)).hom = x := by
  rw [markR₀, Category.assoc, ← R.w₀, Iso.inv_hom_id_assoc, markA, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]

lemma k₀_hom (x : Spec (.of Ω) ⟶ X) : k₀ w h0 x ≫ (K.obj (op ⦋0⦌)).hom = x := by
  rw [← Over.w (w.app (op ⦋0⦌)), ← Category.assoc, k₀_w, markR₀_hom]

omit [Field Ω] in
lemma exists_affine_mem {T : Scheme.{u}} (z : T) : ∃ U : T.Opens, IsAffine U ∧ z ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  exact ⟨U, hU, hz⟩

/-- An affine open of `K₀` around the lifted point. -/
def U₀ (x : Spec (.of Ω) ⟶ X) : (K.obj (op ⦋0⦌)).left.Opens :=
  (exists_affine_mem (k₀ w h0 x (Classical.arbitrary _))).choose

lemma U₀_spec (x : Spec (.of Ω) ⟶ X) :
    IsAffine (U₀ w h0 x) ∧ k₀ w h0 x (Classical.arbitrary _) ∈ U₀ w h0 x :=
  (exists_affine_mem (k₀ w h0 x (Classical.arbitrary _))).choose_spec

/-- The lifted point inside `U₀`. -/
def t₀ (x : Spec (.of Ω) ⟶ X) : Spec (.of Ω) ⟶ (U₀ w h0 x : Scheme.{u}) :=
  IsOpenImmersion.lift (U₀ w h0 x).ι (k₀ w h0 x) (by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim p (Classical.arbitrary _)]
    exact (U₀_spec w h0 x).2)

@[reassoc]
lemma t₀_ι (x : Spec (.of Ω) ⟶ X) : t₀ w h0 x ≫ (U₀ w h0 x).ι = k₀ w h0 x :=
  IsOpenImmersion.lift_fac _ _ _

/-- The structure map of `U₀`. -/
abbrev q₀ (x : Spec (.of Ω) ⟶ X) : (U₀ w h0 x : Scheme.{u}) ⟶ X := (U₀ w h0 x).ι ≫ (K.obj (op ⦋0⦌)).hom

variable [Etale (K.obj (op ⦋0⦌)).hom] [IsLocallyNoetherian X]

instance (x : Spec (.of Ω) ⟶ X) : Etale (q₀ w h0 x) := inferInstance

instance (x : Spec (.of Ω) ⟶ X) : IsSeparated (q₀ w h0 x) := by
  have := (U₀_spec w h0 x).1
  infer_instance

lemma t₀_q₀ (x : Spec (.of Ω) ⟶ X) : t₀ w h0 x ≫ q₀ w h0 x = x := by
  rw [q₀, t₀_ι_assoc, k₀_hom]

/-- The base rigid cover. -/
def A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X :=
  ⟨fun x => StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhd (q₀ w h0 x) (t₀ w h0 x) x (t₀_q₀ w h0 x)⟩

/-- The inclusion of the base neighbourhoods into `K₀`. -/
def ι₀ (x : Spec (.of Ω) ⟶ X) : ((A₀ w h0).nbhd x).U ⟶ (K.obj (op ⦋0⦌)).left :=
  StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι (q₀ w h0 x) (t₀ w h0 x) x (t₀_q₀ w h0 x) ≫ (U₀ w h0 x).ι

lemma u_ι₀ (x : Spec (.of Ω) ⟶ X) : ((A₀ w h0).nbhd x).u ≫ ι₀ w h0 x = k₀ w h0 x :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (U₀ w h0 x).ι)
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.u_compNbhdι (q₀ w h0 x) (t₀ w h0 x) x (t₀_q₀ w h0 x))).trans
      (t₀_ι w h0 x))

lemma p_A₀ (x : Spec (.of Ω) ⟶ X) : ((A₀ w h0).nbhd x).p = ι₀ w h0 x ≫ (K.obj (op ⦋0⦌)).hom :=
  (Category.assoc _ _ _).symm

lemma exists_a₀ (x : Spec (.of Ω) ⟶ X) :
    ∃ g' : ((A₀ w h0).nbhd x).U ⟶ (R.A₀.nbhd x).U,
      g' ≫ Sigma.ι (fun x => (R.A₀.nbhd x).U) x =
        ι₀ w h0 x ≫ (w.app (op ⦋0⦌)).left ≫ R.e₀.hom ∧
      ((A₀ w h0).nbhd x).u ≫ g' = (R.A₀.nbhd x).u :=
  exists_toNbhd R.A₀ x _ _ (by
    rw [← Category.assoc, u_ι₀, ← Category.assoc, k₀_w, markR₀, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])

/-- The components of the base map of rigid covers. -/
def a₀ (x : Spec (.of Ω) ⟶ X) : ((A₀ w h0).nbhd x).U ⟶ (R.A₀.nbhd x).U :=
  (exists_a₀ w h0 x).choose

lemma a₀_ι (x : Spec (.of Ω) ⟶ X) : a₀ w h0 x ≫ Sigma.ι (fun x => (R.A₀.nbhd x).U) x =
    ι₀ w h0 x ≫ (w.app (op ⦋0⦌)).left ≫ R.e₀.hom :=
  (exists_a₀ w h0 x).choose_spec.1

/-- **The base map of rigid covers** `A₀ ⟶ R.A₀`. -/
def h₀ : A₀ w h0 ⟶ R.A₀ where
  a x := a₀ w h0 x
  w x := by
    rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, ← Category.assoc, a₀_ι, p_A₀]
    simp only [Category.assoc]
    rw [R.w₀, Over.w]
  pt x := (exists_a₀ w h0 x).choose_spec.2

/-- The base map to `K₀`. -/
def f₀ : Over.mk (A₀ w h0).totalMap ⟶ K.obj (op ⦋0⦌) :=
  Over.homMk (Sigma.desc fun x => ι₀ w h0 x) (by
    refine Sigma.hom_ext _ _ fun x => ?_
    change Sigma.ι _ x ≫ Sigma.desc (fun x => ι₀ w h0 x) ≫ (K.obj (op ⦋0⦌)).hom =
      Sigma.ι _ x ≫ (A₀ w h0).totalMap
    rw [Sigma.ι_desc_assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, p_A₀])

lemma f₀_w : f₀ w h0 ≫ w.app (op ⦋0⦌) = base₀ (A₀ w h0) (h₀ w h0) := by
  apply Over.OverMorphism.ext
  change Sigma.desc (fun x => ι₀ w h0 x) ≫ (w.app (op ⦋0⦌)).left =
    StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom (h₀ w h0) ≫ R.e₀.inv
  refine Sigma.hom_ext _ _ fun x => ?_
  rw [Sigma.ι_desc_assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalHom_assoc]
  change _ = a₀ w h0 x ≫ Sigma.ι (fun x => (R.A₀.nbhd x).U) x ≫ R.e₀.inv
  rw [← Category.assoc, a₀_ι]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The base map of `0`-truncated objects to `K`. -/
abbrev φ₀ : V₀A (A₀ w h0) ⟶ (SimplicialObject.truncation 0).obj K :=
  RigidToHypercover.baseHomK K (A₀ w h0) (f₀ w h0)

lemma φ₀_comp : φ₀ w h0 ≫ (SimplicialObject.truncation 0).map w = baseHom (A₀ w h0) (h₀ w h0) := by
  apply NatTrans.ext
  funext x
  obtain rfl := zero_obj x
  change (f₀ w h0 ≫ eqToHom rfl) ≫ w.app (op ⦋0⦌) = base₀ (A₀ w h0) (h₀ w h0) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.comp_id]
  exact f₀_w w h0

end base
/-! ### The tower -/

/-- A pointed stage with a map to `K` lying over a rigid stage map to `R`. -/
structure KRStage (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over X) n
  /-- The stage. -/
  S : Stage Ω n V
  hS : S.Pointed
  /-- The map to `K`. -/
  φ : V ⟶ (SimplicialObject.truncation n).obj K
  /-- The rigid stage map to `R`. -/
  H : RigidRefine.StageHom S R
  hφ : φ ≫ (SimplicialObject.truncation n).map w = H.φ

variable [IsSepClosed Ω] [IsLocallyNoetherian X] (hR : R.Pointed)
  [∀ n, Etale (matchingHom K n)] [∀ n, IsSeparated (matchingHom K n)]
  (hrel : ∀ (n : ℕ) (a : Spec (.of Ω) ⟶ matchingObj K n)
    (r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left),
    a ≫ (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left = r ≫ matchingHom R.W n →
      ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left,
        y ≫ matchingHom K n = a ∧ y ≫ (w.app (op ⦋n + 1⦌)).left = r)

/-- The one-step extension. -/
def KRStage.next {n : ℕ} (P : KRStage w n) : KRStage w (n + 1) :=
  ⟨Zext (LR w P.φ P.S P.H (hrel n) P.hφ) P.hS, Snext _ P.hS, Snext_pointed _ P.hS,
    φnextR w P.φ P.S P.H (hrel n) P.hφ P.hS,
    P.H.next (LR w P.φ P.S P.H (hrel n) P.hφ) (htotR w P.φ P.S P.H (hrel n) P.hφ hR) P.hS hR,
    φnextR_comp w P.φ P.S P.H (hrel n) P.hφ P.hS hR⟩

variable (h0 : ∀ r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left,
    ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋0⦌)).left, y ≫ (w.app (op ⦋0⦌)).left = r)
  [Etale (K.obj (op ⦋0⦌)).hom]

/-- The base stage. -/
def baseKR : KRStage w 0 :=
  ⟨V₀A (A₀ w h0), S₀A _, S₀A_pointed _, φ₀ w h0, baseStageHom (A₀ w h0) (h₀ w h0), φ₀_comp w h0⟩

/-- The sequence of stages. -/
def seqKR : (n : ℕ) → KRStage w n :=
  Nat.rec (motive := fun n => KRStage w n) (baseKR w h0) fun _ P => P.next w hR hrel

/-- The tower. -/
def towerKR : SimplicialObject.TruncatedTower (Over X) where
  level n := (seqKR w hR hrel h0 n).V
  trunc_level_succ n := trunc_Zext _ (seqKR w hR hrel h0 n).hS

/-- The assembled simplicial object. -/
abbrev KKR : SimplicialObject (Over X) := (towerKR w hR hrel h0).assemble

lemma kpR (n : ℕ) :
    (seqKR w hR hrel h0 n).V = (SimplicialObject.truncation n).obj (KKR w hR hrel h0) :=
  ((towerKR w hR hrel h0).truncation_obj_assemble n).symm

/-- The stages of the truncations. -/
def ksR (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (KKR w hR hrel h0)) :=
  kpR w hR hrel h0 n ▸ (seqKR w hR hrel h0 n).S

lemma ksR_pointed (n : ℕ) : (ksR w hR hrel h0 n).Pointed := by
  unfold ksR
  exact (Stage.pointed_transport (kpR w hR hrel h0 n) _).2 (seqKR w hR hrel h0 n).hS

lemma ksR_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (ksR w hR hrel h0 (n + 1)).decomp b (by omega) = (ksR w hR hrel h0 n).decomp b hb := by
  unfold ksR
  exact RigidExistence.decomp_next _ (seqKR w hR hrel h0 n).hS
    (kpR w hR hrel h0 (n + 1)) (kpR w hR hrel h0 n) b hb

lemma ksR_decomp (n b : ℕ) (hb : b ≤ n) :
    (ksR w hR hrel h0 n).decomp b hb = (ksR w hR hrel h0 b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [ksR_succ_decomp w hR hrel h0 m b hbm, ih]

/-- The maps of truncations to `K`. -/
def kφR (n : ℕ) : (SimplicialObject.truncation n).obj (KKR w hR hrel h0) ⟶
    (SimplicialObject.truncation n).obj K :=
  eqToHom (kpR w hR hrel h0 n).symm ≫ (seqKR w hR hrel h0 n).φ

lemma kφR_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (kφR w hR hrel h0 (n + 1)) =
      kφR w hR hrel h0 n := by
  rw [kφR, kφR, Functor.map_comp, eqToHom_map]
  erw [trunc_φnextR]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

/-- The stage maps of the truncations to `R`. -/
def hKR (n : ℕ) : RigidRefine.StageHom (ksR w hR hrel h0 n) R :=
  (seqKR w hR hrel h0 n).H.transport (kpR w hR hrel h0 n)

lemma hKR_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (hKR w hR hrel h0 (n + 1)).φ =
      (hKR w hR hrel h0 n).φ := by
  rw [hKR, hKR, RigidRefine.StageHom.transport_φ, RigidRefine.StageHom.transport_φ,
    Functor.map_comp, eqToHom_map]
  erw [RigidRefine.trunc_φnext _ _ _ _ hR]
  rw [RigidRefine.StageHom.transport_φ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

lemma kφR_comp (n : ℕ) : kφR w hR hrel h0 n ≫ (SimplicialObject.truncation n).map w =
    (hKR w hR hrel h0 n).φ := by
  rw [kφR, hKR, RigidRefine.StageHom.transport_φ, Category.assoc, (seqKR w hR hrel h0 n).hφ]

/-- **The pointed rigid hypercovering over `K`.** -/
def rigidOver : RigidHypercover Ω X where
  W := KKR w hR hrel h0
  A₀ := (ksR w hR hrel h0 0).c₀.A
  e₀ := (ksR w hR hrel h0 0).c₀.e
  w₀ := (ksR w hR hrel h0 0).c₀.w
  A n := ((ksR w hR hrel h0 (n + 1)).c n le_rfl).A
  e n := ((ksR w hR hrel h0 (n + 1)).c n le_rfl).e
  w n := ((ksR w hR hrel h0 (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (KKR w hR hrel h0)))

lemma rigidOver_decomp (j : ℕ) :
    (rigidOver w hR hrel h0).decomp j = (ksR w hR hrel h0 j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma rigidOver_pointed : (rigidOver w hR hrel h0).Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [rigidOver_decomp, ← ksR_decomp w hR hrel h0 j b hbj] at ht
  rw [rigidOver_decomp]
  exact ksR_pointed w hR hrel h0 j j b le_rfl hbj e he t ht

/-- The map to `K`. -/
def toK : (rigidOver w hR hrel h0).W ⟶ K :=
  towerHom (fun n => kφR w hR hrel h0 n) (kφR_coherent w hR hrel h0)

/-- **The rigid map to `R`.** -/
def toR : rigidOver w hR hrel h0 ⟶ R :=
  let G := hKR w hR hrel h0
  let hG := hKR_coherent w hR hrel h0
  let f : KKR w hR hrel h0 ⟶ R.W := towerHom (fun n => (G n).φ) hG
  have hf : ∀ n, (SimplicialObject.truncation n).map f = (G n).φ :=
    truncation_map_towerHom (fun n => (G n).φ) hG
  have hbase : ∀ n, ((((SimplicialObject.cosk n).map f).app (op ⦋n + 1⦌)).left) =
      ((coskMap ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map
        (G (n + 1)).φ)).app (op ⦋n + 1⦌)).left := fun n => by
    change ((coskMap ((SimplicialObject.truncation n).map f)).app (op ⦋n + 1⦌)).left = _
    rw [hf, hG]
    rfl
  { f := f
    h₀ := (G 0).rigid₀.choose
    hw₀ := (G 0).rigid₀.choose_spec
    h n := ((G (n + 1)).rigid n le_rfl).choose.congr (hbase n).symm
    hw n := ((G (n + 1)).rigid n le_rfl).choose_spec.trans
      (RigidCover.total_eq_of_eq (hbase n).symm _ _) }

lemma toK_w : toK w hR hrel h0 ≫ w = (toR w hR hrel h0).f := by
  apply NatTrans.ext
  funext a
  change (kφR w hR hrel h0 a.unop.len).app (op ⟨a.unop, le_rfl⟩) ≫ w.app a =
    (hKR w hR hrel h0 a.unop.len).φ.app (op ⟨a.unop, le_rfl⟩)
  rw [← kφR_comp w hR hrel h0 a.unop.len]
  rfl

end RigidOver

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

/-- **Pointed rigid refinements over a relative étale hypercovering.** Let `Ω` be separably closed,
`X` locally noetherian, `R` a pointed rigid hypercovering and `w : K ⟶ R.W` a map of simplicial
objects over `X` such that `K₀ ⟶ X` and the matching maps of `K` are étale, the matching maps of
`K` are separated, every geometric point of `R₀` lifts through `w₀`, and every geometric point of
`R_{n+1} ×_{M_{n+1} R} M_{n+1} K` lifts to `K_{n+1}`. Then some pointed rigid hypercovering
`R'` has a map `g : R' ⟶ R` in `HRR(X)` whose underlying map factors through `w`. -/
theorem RigidHypercover.exists_pointed_over [IsSepClosed Ω] [IsLocallyNoetherian X]
    {K : SimplicialObject (Over X)} {R : RigidHypercover Ω X} (hR : R.Pointed) (w : K ⟶ R.W)
    [Etale (K.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom K n)] [∀ n, IsSeparated (matchingHom K n)]
    (h0 : ∀ r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left,
      ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋0⦌)).left, y ≫ (w.app (op ⦋0⦌)).left = r)
    (hrel : ∀ (n : ℕ) (a : Spec (.of Ω) ⟶ matchingObj K n)
      (r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left),
      a ≫ (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left = r ≫ matchingHom R.W n →
        ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left,
          y ≫ matchingHom K n = a ∧ y ≫ (w.app (op ⦋n + 1⦌)).left = r) :
    ∃ (R' : RigidHypercover Ω X) (g : R' ⟶ R) (k : R'.W ⟶ K), R'.Pointed ∧ k ≫ w = g.f :=
  ⟨RigidOver.rigidOver w hR hrel h0, RigidOver.toR w hR hrel h0, RigidOver.toK w hR hrel h0,
    RigidOver.rigidOver_pointed w hR hrel h0, RigidOver.toK_w w hR hrel h0⟩

end StableAdams.EtaleHomotopyType
