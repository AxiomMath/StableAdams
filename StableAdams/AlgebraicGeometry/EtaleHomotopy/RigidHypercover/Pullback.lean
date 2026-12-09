module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CommonRefinementUniversal
public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.HomFromOneStepExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CanonicalTerminal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid pullback of a rigid hypercovering

Let `f : Y ⟶ X` with `Y` locally noetherian and `R` a pointed rigid hypercovering of `X`. The
*rigid pullback* `f^*R` (Isaksen, math/0106158, Def. 6.8) is the pointed rigid hypercovering of
`Y` built degree by degree: `(f^*R)_0` is the rigid pullback `f^*R.A₀` of the cover of `X`, and
`(f^*R)_{n+1}` is the rigid pullback of the cover `R_{n+1} ⟶ M_{n+1} R` along the induced matching
map `M_{n+1}(f^*R) ⟶ M_{n+1} R`. It comes with a rigid map over `f` to `R`
(`RigidHypercover.pullbackπ`) and the universal property of Isaksen Prop. 6.10
(`RigidHypercover.exists_mapOver_pullback`).

This file: stages with rigid maps over `f` (`StageF`), their matching maps over `f` (`MF`), and
the pullback lifting cover (`pbLC`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

namespace RigidPullbackHyper

variable {Ω : Type u} [Field Ω] {X Y : Scheme.{u}} (f : Y ⟶ X) (R : RigidHypercover Ω X)

/-- A stage map over `f`: a map of truncations over `f` sending marks to marks. -/
structure StageMapF {n : ℕ} {V : SimplicialObject.Truncated (Over Y) n} (S : Stage Ω n V) where
  /-- The map of truncations over `f`. -/
  φ : V ⋙ Over.map f ⟶ (SimplicialObject.truncation n).obj R.W
  marks : ∀ (j : ℕ) (hj : j ≤ n) (t : Spec (.of Ω) ⟶ (V.obj (op ⟨⦋j⦌, hj⟩)).left),
    (S.decomp j hj).IsMark t → (R.decomp j).IsMark (t ≫ (φ.app (op ⟨⦋j⦌, hj⟩)).left)

variable {f R} {n : ℕ} {V : SimplicialObject.Truncated (Over Y) n} {S : Stage Ω n V}

/-- The components of a stage map over `f`. -/
abbrev StageMapF.φl (H : StageMapF f R S) {b : SimplexCategory} (hb : b.len ≤ n) :
    (tObj V hb).left ⟶ (tObj ((SimplicialObject.truncation n).obj R.W) hb).left :=
  (H.φ.app (op ⟨b, hb⟩)).left

/-- **The matching map over `f`**. -/
def StageMapF.MF (H : StageMapF f R S) : (M V).left ⟶ matchingObj R.W n :=
  Mf f (V := V) (V' := (SimplicialObject.truncation n).obj R.W) (fun _ hb => H.φl hb)
    (fun b hb => Over.w (H.φ.app (op ⟨b, hb⟩)))
    (fun b b' hb hb' t => congrArg CommaMorphism.left (H.φ.naturality
      (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨b, hb⟩ : SimplexCategory.Truncated n))
        (Y := ⟨b', hb'⟩) t)))) ⦋n + 1⦌

@[reassoc]
lemma StageMapF.MF_π (H : StageMapF f R S) {b : SimplexCategory} (hb : b.len ≤ n)
    (β : b ⟶ ⦋n + 1⦌) :
    H.MF ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left = (π V hb β).left ≫ H.φl hb :=
  Mf_π _ _ _ _ _ _ _

lemma StageMapF.MF_hom (H : StageMapF f R S) :
    H.MF ≫ (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom = (M V).hom ≫ f :=
  Mf_hom _ _ _ _ _

/-- The degeneracy `R(e)` read from the truncation, with target the `(n + 1)`-st term. -/
abbrev Rdeg {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    (tObj ((SimplicialObject.truncation n).obj R.W) hb).left ⟶ (R.W.obj (op ⦋n + 1⦌)).left :=
  (R.W.map e.op).left

/-- The faces of `R` with target a term of its truncation. -/
abbrev Rface {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    (R.W.obj (op ⦋n + 1⦌)).left ⟶ (tObj ((SimplicialObject.truncation n).obj R.W) hb).left :=
  (R.W.map β.op).left

lemma matching_πR {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    matchingHom R.W n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left = Rface hb β :=
  (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (coskAdj_unit_π R.W hb β))

/-- The degeneracy-cone compatibility of a stage map over `f`. -/
lemma StageMapF.degen_matching (H : StageMapF f R S) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) :
    H.φl hb ≫ Rdeg hb e ≫ matchingHom R.W n = (cone V hb e).left ≫ H.MF := by
  let s : Over X := (Over.map f).obj (tObj V hb)
  let l : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (H.φl hb ≫ Rdeg hb e ≫ matchingHom R.W n) (by
      change _ = (tObj V hb).hom ≫ f
      rw [Category.assoc, Category.assoc]
      erw [Over.w (((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌))]
      erw [Over.w (R.W.map e.op)]
      exact Over.w (H.φ.app (op ⟨b, hb⟩)))
  let r : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk ((cone V hb e).left ≫ H.MF) (by
      change _ = (tObj V hb).hom ≫ f
      rw [Category.assoc, H.MF_hom, ← Category.assoc]
      erw [Over.w (cone V hb e)])
  have key : l = r := by
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun a ha β => ?_
    apply Over.OverMorphism.ext
    change (H.φl hb ≫ Rdeg hb e ≫ matchingHom R.W n) ≫ (π _ ha β).left =
      ((cone V hb e).left ≫ H.MF) ≫ (π _ ha β).left
    have h1 := matching_πR (R := R) ha β
    have h2 : Rdeg hb e ≫ Rface ha β =
        (tMap ((SimplicialObject.truncation n).obj R.W) ha hb (β ≫ e)).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (R.W.map_comp e.op β.op).symm)
    have h3 := H.MF_π ha β
    have h4 : (cone V hb e).left ≫ (π V ha β).left = (tMap V ha hb (β ≫ e)).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (cone_π V ha hb e β))
    have h5 : (tMap V ha hb (β ≫ e)).left ≫ H.φl ha =
        H.φl hb ≫ (tMap ((SimplicialObject.truncation n).obj R.W) ha hb (β ≫ e)).left :=
      congrArg CommaMorphism.left (H.φ.naturality
        (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨a, ha⟩ : SimplexCategory.Truncated n))
          (Y := ⟨b, hb⟩) (β ≫ e))))
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (H.φl hb ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (Rdeg hb e ≫ ·) h1))).trans ?_
    refine (congrArg (H.φl hb ≫ ·) h2).trans ?_
    refine h5.symm.trans ?_
    refine (congrArg (· ≫ H.φl ha) h4.symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg ((cone V hb e).left ≫ ·) h3.symm).trans (Category.assoc _ _ _).symm
  exact congrArg CommaMorphism.left key
section lifts

variable (H : StageMapF f R S) (hR : R.Pointed) {b : SimplexCategory} (hb : b.len ≤ n)
  (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (i : (S.decomp b.len hb).I)

/-- The degeneracy of `R` on a summand, in the total space of `R`'s cover. -/
def GfullF : (S.decomp b.len hb).U i ⟶ (R.A n).total :=
  Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ H.φl hb ≫ Rdeg hb e ≫ (R.e n).hom

lemma GfullF_totalMap : GfullF H hb e i ≫ (R.A n).totalMap =
    (Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ (cone V hb e).left) ≫ H.MF := by
  simp only [GfullF, Category.assoc, R.w n]
  exact congrArg (fun z => Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ z) (H.degen_matching hb e)

include hR he in
lemma u_GfullF : (S.decomp b.len hb).u i ≫ GfullF H hb e i =
    markA (R.A n) (((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ H.MF) := by
  have hm1 := H.marks b.len hb _ ⟨i, rfl⟩
  have hm2 := hR (n + 1) b.len e he _ hm1
  have hm3 := RigidHypercover.isMark_succ_eq R n _ hm2
  have e1 : (S.decomp b.len hb).u i ≫ GfullF H hb e i =
      ((S.decomp b.len hb).mark i ≫ H.φl hb ≫ Rdeg hb e) ≫ (R.e n).hom := by
    simp only [GfullF, Decomp.mark, Category.assoc]
  have e2 : ((S.decomp b.len hb).mark i ≫ H.φl hb ≫ Rdeg hb e) ≫ matchingHom R.W n =
      ((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ H.MF := by
    rw [Category.assoc, Category.assoc, H.degen_matching hb e, Category.assoc]
  rw [e1]
  erw [hm3]
  exact (congrArg (fun z => R.markS n z ≫ (R.e n).hom) e2).trans (by simp [RigidHypercover.markS])

/-- The pointed lift of the degeneracy of `R` on a summand. -/
def degLiftF : (S.decomp b.len hb).U i ⟶
    ((R.A n).nbhd (((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ H.MF)).U :=
  (RigidHypercover.exists_toNbhd' (R.A n) _ (GfullF H hb e i) ((S.decomp b.len hb).u i)
    (u_GfullF H hR hb e he i)).choose

lemma degLiftF_ι : degLiftF H hR hb e he i ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) _ =
    GfullF H hb e i :=
  (RigidHypercover.exists_toNbhd' (R.A n) _ (GfullF H hb e i) ((S.decomp b.len hb).u i)
    (u_GfullF H hR hb e he i)).choose_spec.1

lemma degLiftF_pt : (S.decomp b.len hb).u i ≫ degLiftF H hR hb e he i = ((R.A n).nbhd _).u :=
  (RigidHypercover.exists_toNbhd' (R.A n) _ (GfullF H hb e i) ((S.decomp b.len hb).u i)
    (u_GfullF H hR hb e he i)).choose_spec.2

lemma degLiftF_p : degLiftF H hR hb e he i ≫ ((R.A n).nbhd _).p =
    (Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ (cone V hb e).left) ≫ H.MF := by
  rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, ← Category.assoc, degLiftF_ι, GfullF_totalMap]

end lifts

variable [IsLocallyNoetherian Y]

/-- **The pullback lifting cover**: the rigid pullback of the cover of `R_{n+1}` along the
matching map over `f`. -/
def pbLC (H : StageMapF f R S) (hR : R.Pointed) : LiftCover S :=
  haveI := isLocallyNoetherian_M S
  { A := StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover H.MF (R.A n)
    a := fun hb e he i => pbLift H.MF (R.A n)
      (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (cone V hb e).left) ((S.decomp _ hb).u i)
      ((S.decomp _ hb).mark i ≫ (cone V hb e).left) (by simp only [Decomp.mark, Category.assoc])
      (degLiftF H hR hb e he i) (degLiftF_p H hR hb e he i) (degLiftF_pt H hR hb e he i)
    a_p := fun hb e he i => pbLift_p _ _ _ _ _ _ _ _ _
    a_pt := fun hb e he i => pbLift_pt _ _ _ _ _ _ _ _ _ }
section extend

variable (H : StageMapF f R S) (hR : R.Pointed) (hS : S.Pointed)

/-- The rigid projection of the new cover. -/
abbrev πF : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver H.MF (pbLC H hR).A (R.A n) :=
  haveI := isLocallyNoetherian_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ H.MF (R.A n)

lemma e_inv_hom (R : RigidHypercover Ω X) (n : ℕ) :
    (R.e n).inv ≫ (R.W.obj (op ⦋n + 1⦌)).hom =
      (R.A n).totalMap ≫ (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom :=
  RigidRefine.e_inv_hom_eq (R := R) (n := n)

/-- The new component over `f`. -/
def psiF : (Over.map f).obj (Ynew (pbLC H hR)) ⟶ R.W.obj (op ⦋n + 1⦌) :=
  Over.homMk ((πF H hR).total ≫ (R.e n).inv) (by
    change _ = ((pbLC H hR).A.totalMap ≫ (M V).hom) ≫ f
    rw [Category.assoc, e_inv_hom, ← Category.assoc,
      StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, Category.assoc, H.MF_hom, Category.assoc])

lemma e_inv_face (R : RigidHypercover Ω X) {b : SimplexCategory} (hb : b.len ≤ n)
    (β : b ⟶ ⦋n + 1⦌) :
    (R.e n).inv ≫ Rface hb β =
      (R.A n).totalMap ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left := by
  rw [← matching_πR, ← R.w n, Category.assoc, Iso.inv_hom_id_assoc]

lemma psiF_face {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    psiF H hR ≫ OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj R.W)
      (by omega) le_rfl β =
      (Over.map f).map ((data (pbLC H hR) hS).m ≫ (data (pbLC H hR) hS).π hb β) ≫
        OneStep.Data.φF (Over.map f) (W := (SimplicialObject.truncation (n + 1)).obj R.W) H.φ hb := by
  apply Over.OverMorphism.ext
  change ((πF H hR).total ≫ (R.e n).inv) ≫ Rface hb β =
    ((pbLC H hR).A.totalMap ≫ (π V hb β).left) ≫ H.φl hb
  rw [Category.assoc, e_inv_face, ← Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, Category.assoc, H.MF_π, Category.assoc]

include hS in
lemma psiF_degen {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    (Over.map f).map ((data (pbLC H hR) hS).lift hb e he) ≫ psiF H hR =
      OneStep.Data.φF (Over.map f) (W := (SimplicialObject.truncation (n + 1)).obj R.W) H.φ hb ≫
        OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj R.W) le_rfl (by omega) e := by
  apply Over.OverMorphism.ext
  change liftL (pbLC H hR) hb e he ≫ (πF H hR).total ≫ (R.e n).inv = H.φl hb ≫ Rdeg hb e
  rw [← cancel_mono (R.e n).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Decomp.hom_ext_of_marks (S.decomp b.len hb) (R.A n) _ _ ?_ fun i => ?_
  · rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, liftL_totalMap_assoc,
      Category.assoc, Category.assoc, R.w n, H.degen_matching hb e]
  · rw [← Category.assoc, mark_liftL, RigidRefine.markA_total]
    have := u_GfullF H hR hb e he i
    rw [← this]
    simp only [GfullF, Decomp.mark, Category.assoc]

/-- **The extended stage map over `f`.** -/
def φnextF : Zext (pbLC H hR) hS ⋙ Over.map f ⟶
    (SimplicialObject.truncation (n + 1)).obj R.W :=
  (data (pbLC H hR) hS).extendHomF (Over.map f) (W := (SimplicialObject.truncation (n + 1)).obj R.W)
    H.φ (psiF H hR) (fun hb β => psiF_face H hR hS hb β) (fun hb e he => psiF_degen H hR hS hb e he)

lemma φnextF_app_low {a : ℕ} (ha : a ≤ n) :
    (φnextF H hR hS).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      (Over.map f).map (eqToHom ((data (pbLC H hR) hS).objE_low ha)) ≫ H.φ.app (op ⟨⦋a⦌, ha⟩) :=
  (data (pbLC H hR) hS).extendHomF_app_low _ _ _ _ _ ha

lemma φnextF_app_top :
    (φnextF H hR hS).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
      (Over.map f).map (eqToHom (data (pbLC H hR) hS).extend_obj_top) ≫ psiF H hR :=
  (data (pbLC H hR) hS).extendHomF_app_top _ _ _ _ _

end extend

/-- **The extended stage map** over `f` on the extended stage. -/
def StageMapF.next (H : StageMapF f R S) (hR : R.Pointed) (hS : S.Pointed) :
    StageMapF f R (Snext (pbLC H hR) hS) where
  φ := φnextF H hR hS
  marks j hj t ht := by
    rcases Nat.lt_or_ge n j with hj' | hj'
    · obtain rfl : j = n + 1 := by omega
      rw [Snext, Stage.extendTop_decomp_top, isMark_ctop] at ht
      obtain ⟨y, hy⟩ := ht
      have hval : t ≫ ((φnextF H hR hS).app (op ⟨⦋n + 1⦌, le_rfl⟩)).left =
          (t ≫ (topIso (pbLC H hR) hS).hom) ≫ (πF H hR).total ≫ (R.e n).inv := by
        rw [φnextF_app_top]
        rfl
      have hc : (c₁ (pbLC H hR)).decomp.mark y = markA (pbLC H hR).A y := by
        simp [Decomp.mark, Decomp.ofCover, CovData.decomp, c₁, markA]
      refine ⟨y ≫ H.MF, hval.trans ?_⟩
      rw [hy, hc, ← Category.assoc]
      erw [RigidRefine.markA_total (πF H hR) (y : Spec (.of Ω) ⟶ (M V).left)]
      rfl
    · rw [Snext, Stage.extendTop_decomp_low _ _ _ j hj'] at ht
      have ht' := (Stage.isMark_transport (trunc_Zext (pbLC H hR) hS).symm S j hj' t).1 ht
      have := H.marks j hj' _ ht'
      rw [φnextF_app_low H hR hS hj']
      simp only [Over.comp_left, Over.map_map_left, Over.eqToHom_left] at this ⊢
      convert this using 1
      exact (Category.assoc _ _ _).symm

variable (f) in
/-- A pointed stage over `Y` with a stage map over `f` to `R`. -/
structure PStageF (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over Y) n
  /-- The stage. -/
  S : Stage Ω n V
  hS : S.Pointed
  /-- The stage map over `f`. -/
  H : StageMapF f R S

/-- The next stage. -/
def PStageF.next (hR : R.Pointed) {n : ℕ} (P : PStageF f (R := R) n) : PStageF f (R := R) (n + 1) :=
  ⟨Zext (pbLC P.H hR) P.hS, Snext _ P.hS, Snext_pointed _ P.hS, P.H.next hR P.hS⟩

lemma trunc_φnextF (H : StageMapF f R S) (hR : R.Pointed) (hS : S.Pointed) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (φnextF H hR hS) =
      Functor.whiskerRight (eqToHom (trunc_Zext (pbLC H hR) hS)) (Over.map f) ≫ H.φ :=
  (data (pbLC H hR) hS).trunc_map_extendHomF _ _ _ _ _

section base

open RigidCofiltered

variable (f R)

/-- The degree-`0` cover of the rigid pullback. -/
abbrev A₀F : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y := StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover f R.A₀

/-- The degree-`0` component of the base stage map. -/
def baseF₀ : (Over.map f).obj (Over.mk (A₀F f R).totalMap) ⟶ R.W.obj (op ⦋0⦌) :=
  Over.homMk ((StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ f R.A₀).total ≫ R.e₀.inv) (by
    change _ = (A₀F f R).totalMap ≫ f
    have : R.e₀.inv ≫ (R.W.obj (op ⦋0⦌)).hom = R.A₀.totalMap := by
      rw [← R.w₀, Iso.inv_hom_id_assoc]
    rw [Category.assoc, this, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap])

/-- The base map of `0`-truncations over `f`. -/
def baseHomF : V₀A (A₀F f R) ⋙ Over.map f ⟶ (SimplicialObject.truncation 0).obj R.W where
  app x := baseF₀ f R ≫ eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj
    R.W).obj y) (zero_obj x).symm)
  naturality x y g := by
    obtain rfl := zero_obj x
    obtain rfl := zero_obj y
    have : g = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    subst this
    simp

/-- The base stage map over `f`. -/
def baseMapF : StageMapF f R (S₀A (A₀F f R)) where
  φ := baseHomF f R
  marks j hj t ht := by
    obtain rfl : j = 0 := by omega
    obtain ⟨x, rfl⟩ := ht
    refine ⟨x ≫ f, ?_⟩
    have e : (baseHomF f R).app (op ⟨⦋0⦌, hj⟩) = baseF₀ f R := Category.comp_id _
    have hm : ((S₀A (A₀F f R)).decomp 0 hj).mark x = markA (A₀F f R) x := by
      simp [Decomp.mark, Stage.decomp, Decomp.ofCover, CovData.decomp, S₀A, markA]
      rfl
    rw [e, hm]
    change markA (A₀F f R) x ≫ ((StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ f R.A₀).total ≫ R.e₀.inv) = _
    rw [← Category.assoc]
    erw [RigidRefine.markA_total (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ f R.A₀) (x : Spec (.of Ω) ⟶ Y)]
    rfl

/-- The base stage of the rigid pullback. -/
def PStageF.base : PStageF f (R := R) 0 :=
  ⟨V₀A (A₀F f R), S₀A _, S₀A_pointed _, baseMapF f R⟩

end base

variable (f) (hR : R.Pointed)

/-- The sequence of stages of the rigid pullback. -/
def pseq : (n : ℕ) → PStageF f (R := R) n :=
  Nat.rec (motive := fun n => PStageF f (R := R) n) (PStageF.base f R) fun _ P => P.next hR

/-- The tower of the rigid pullback. -/
def towerF : SimplicialObject.TruncatedTower (Over Y) where
  level n := (pseq f hR n).V
  trunc_level_succ n := trunc_Zext _ (pseq f hR n).hS

/-- The assembled simplicial object of the rigid pullback. -/
abbrev KF : SimplicialObject (Over Y) := (towerF f hR).assemble

lemma pKF (n : ℕ) : (pseq f hR n).V = (SimplicialObject.truncation n).obj (KF f hR) :=
  ((towerF f hR).truncation_obj_assemble n).symm

/-- The stages of the truncations of the rigid pullback. -/
def sKF (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (KF f hR)) :=
  pKF f hR n ▸ (pseq f hR n).S

lemma sKF_pointed (n : ℕ) : (sKF f hR n).Pointed := by
  unfold sKF
  exact (Stage.pointed_transport (pKF f hR n) _).2 (pseq f hR n).hS

lemma sKF_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (sKF f hR (n + 1)).decomp b (by omega) = (sKF f hR n).decomp b hb := by
  unfold sKF
  exact RigidExistence.decomp_next (pbLC (pseq f hR n).H hR) (pseq f hR n).hS
    (pKF f hR (n + 1)) (pKF f hR n) b hb

lemma sKF_decomp (n b : ℕ) (hb : b ≤ n) :
    (sKF f hR n).decomp b hb = (sKF f hR b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [sKF_succ_decomp f hR m b hbm, ih]

end RigidPullbackHyper

open RigidPullbackHyper in
/-- **The rigid pullback** `f^*R` of a pointed rigid hypercovering (Isaksen, math/0106158,
Def. 6.8). -/
def RigidHypercover.pullback {Ω : Type u} [Field Ω] {X Y : Scheme.{u}} (f : Y ⟶ X)
    {R : RigidHypercover Ω X} [IsLocallyNoetherian Y] (hR : R.Pointed) : RigidHypercover Ω Y where
  W := KF f hR
  A₀ := (sKF f hR 0).c₀.A
  e₀ := (sKF f hR 0).c₀.e
  w₀ := (sKF f hR 0).c₀.w
  A n := ((sKF f hR (n + 1)).c n le_rfl).A
  e n := ((sKF f hR (n + 1)).c n le_rfl).e
  w n := ((sKF f hR (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (KF f hR)))

namespace RigidPullbackHyper

variable {Ω : Type u} [Field Ω] {X Y : Scheme.{u}} (f : Y ⟶ X) {R : RigidHypercover Ω X}
  [IsLocallyNoetherian Y] (hR : R.Pointed)

lemma pullback_decomp (j : ℕ) :
    (RigidHypercover.pullback f hR).decomp j = (sKF f hR j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma pullback_pointed : (RigidHypercover.pullback f hR).Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [pullback_decomp, ← sKF_decomp f hR j b hbj] at ht
  rw [pullback_decomp]
  exact sKF_pointed f hR j j b le_rfl hbj e he t ht

/-- The maps of truncations of the projection `f^*R ⟶ R` over `f`. -/
def pχ (n : ℕ) : (SimplicialObject.truncation n).obj (RigidInto.Tg f (RigidHypercover.pullback f hR)) ⟶
    (SimplicialObject.truncation n).obj R.W :=
  eqToHom (show (SimplicialObject.truncation n).obj (RigidInto.Tg f (RigidHypercover.pullback f hR)) =
      (pseq f hR n).V ⋙ Over.map f from
    congrArg (· ⋙ Over.map f) (pKF f hR n).symm) ≫ (pseq f hR n).H.φ

omit [IsLocallyNoetherian Y] in
lemma whiskerRight_eqToHom' {J C D : Type*} [Category J] [Category C] [Category D] {F G : J ⥤ C}
    (h : F = G) (K : C ⥤ D) :
    Functor.whiskerRight (eqToHom h) K = eqToHom (congrArg (· ⋙ K) h) := by
  subst h
  simp

lemma pχ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (pχ f hR (n + 1)) =
      pχ f hR n := by
  rw [pχ, pχ, Functor.map_comp]
  erw [eqToHom_map]
  erw [trunc_φnextF (pseq f hR n).H hR (pseq f hR n).hS]
  rw [whiskerRight_eqToHom']
  exact eqToHom_trans_assoc _ _ _

lemma pχ_marks (j : ℕ) (t : Spec (.of Ω) ⟶ ((RigidHypercover.pullback f hR).W.obj (op ⦋j⦌)).left)
    (ht : ((RigidHypercover.pullback f hR).decomp j).IsMark t) :
    (R.decomp j).IsMark (t ≫ ((pχ f hR j).app (op ⟨⦋j⦌, le_rfl⟩)).left) := by
  rw [pullback_decomp] at ht
  unfold sKF at ht
  have h1 := (Stage.isMark_transport (pKF f hR j) (pseq f hR j).S j le_rfl t).1 ht
  have h2 := (pseq f hR j).H.marks j le_rfl _ h1
  rw [pχ, NatTrans.comp_app]
  erw [eqToHom_app]
  simp only [Over.comp_left, Over.eqToHom_left] at h2 ⊢
  convert h2 using 1
  exact (Category.assoc _ _ _).symm

end RigidPullbackHyper

/-- **The projection of the rigid pullback**, a rigid map over `f` from `f^*R` to `R`. -/
def RigidHypercover.pullbackπ {Ω : Type u} [Field Ω] {X Y : Scheme.{u}} (f : Y ⟶ X)
    {R : RigidHypercover Ω X} [IsLocallyNoetherian Y] (hR : R.Pointed) :
    RigidHypercover.MapOver f (RigidHypercover.pullback f hR) R :=
  RigidHypercover.MapOver.ofTower (RigidPullbackHyper.pχ f hR) (RigidPullbackHyper.pχ_coherent f hR)
    (RigidPullbackHyper.pχ_marks f hR)

/-- **The rigid pullback is pointed.** -/
theorem RigidHypercover.pullback_pointed {Ω : Type u} [Field Ω] {X Y : Scheme.{u}} (f : Y ⟶ X)
    {R : RigidHypercover Ω X} [IsLocallyNoetherian Y] (hR : R.Pointed) :
    (RigidHypercover.pullback f hR).Pointed :=
  RigidPullbackHyper.pullback_pointed f hR
namespace RigidPullbackHyper

open RigidInto RigidCofiltered

variable {Ω : Type u} [Field Ω] {X Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y}
  {R : RigidHypercover Ω X} {T : RigidHypercover Ω Z}

/-- The matching maps of a co-stage over `g` and a stage map over `f` compose to the matching map
of a rigid map over `g ≫ f` they factor. -/
lemma MT_MF {n : ℕ} {V : SimplicialObject.Truncated (Over Y) n} {S : Stage Ω n V}
    (C : CoStage g T S) (H : StageMapF f R S) (φ : RigidHypercover.MapOver (g ≫ f) T R)
    (hC : ∀ (b : SimplexCategory) (hb : b.len ≤ n), C.χl hb ≫ H.φl hb = φ.ψ.app (op b)) :
    C.MT ≫ H.MF = φ.Mψ n := by
  let s : Over X := Over.mk ((((SimplicialObject.cosk n).obj T.W).obj (op ⦋n + 1⦌)).hom ≫ g ≫ f)
  let l : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (C.MT ≫ H.MF) (by
      change (C.MT ≫ H.MF) ≫ _ = _
      rw [Category.assoc, H.MF_hom, ← Category.assoc, C.MT_hom, Category.assoc]
      rfl)
  let r : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (φ.Mψ n) (φ.Mψ_hom n)
  have key : l = r := by
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun b hb β => ?_
    apply Over.OverMorphism.ext
    change (C.MT ≫ H.MF) ≫ (π _ hb β).left = φ.Mψ n ≫ (π _ hb β).left
    have h1 := H.MF_π hb β
    have h2 := C.MT_π hb β
    have h4 : φ.Mψ n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (π ((SimplicialObject.truncation n).obj T.W) hb β).left ≫ φ.ψ.app (op b) :=
      Mf_π _ _ _ _ _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (C.MT ≫ ·) h1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.φl hb) h2).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hC b hb)).trans h4.symm)
  exact congrArg CommaMorphism.left key

section base

variable (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y) (hA : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver g T.A₀ A)

/-- The base component into `S₀A A`. -/
def f₀G : ((SimplicialObject.truncation 0).obj (Tg g T)).obj (op ⟨⦋0⦌, le_rfl⟩) ⟶ Over.mk A.totalMap :=
  Over.homMk ((T.e₀.hom : (T.W.obj (op ⦋0⦌)).left ⟶ T.A₀.total) ≫ hA.total) (by
    exact (Category.assoc _ _ _).trans ((congrArg (T.e₀.hom ≫ ·)
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) T.w₀))))

/-- The base co-stage into `S₀A A` given by a cover map. -/
def base₀G : CoStage g T (S₀A A) where
  χ :=
    { app := fun x => eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj (Tg g T)).obj y)
        (zero_obj x)) ≫ f₀G A hA
      naturality := fun x y f => by
        obtain rfl := zero_obj x
        obtain rfl := zero_obj y
        have : f = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
        subst this
        simp }
  marks j hj t ht := by
    obtain rfl : j = 0 := by omega
    obtain ⟨x, rfl⟩ := ht
    refine ⟨x ≫ g, ?_⟩
    change ((markA T.A₀ x ≫ T.e₀.inv) ≫ (𝟙 _ ≫ (f₀G A hA)).left) = _
    rw [Category.id_comp]
    change (markA T.A₀ x ≫ T.e₀.inv) ≫ T.e₀.hom ≫ hA.total = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (RigidRefine.markA_total _ (x : Spec (.of Ω) ⟶ Z)).trans
      (by
        simp [Decomp.mark, Stage.decomp, Decomp.ofCover, CovData.decomp, S₀A, markA]
        exact congrArg _ (Category.comp_id _).symm)

lemma base₀G_app : (base₀G A hA).χ.app (op ⟨⦋0⦌, le_rfl⟩) = f₀G A hA := by
  simp only [base₀G, eqToHom_refl]
  exact Category.id_comp _

end base

variable [IsLocallyNoetherian Y] (hR : R.Pointed) (hT : T.Pointed)
  (φ : RigidHypercover.MapOver (g ≫ f) T R)

variable (f R) in
/-- A co-stage into the pullback tower, compatible with `φ`. -/
structure US (hR : R.Pointed) (φ : RigidHypercover.MapOver (g ≫ f) T R) (n : ℕ) where
  /-- The co-stage. -/
  C : CoStage g T (pseq f hR n).S
  inv : ∀ (b : SimplexCategory) (hb : b.len ≤ n), C.χl hb ≫ (pseq f hR n).H.φl hb = φ.ψ.app (op b)

variable {hR φ}

/-- The cover map into the pulled-back cover. -/
def US.h {n : ℕ} (P : US f R hR φ n) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver P.C.MT (T.A n) (pbLC (pseq f hR n).H hR).A :=
  haveI := isLocallyNoetherian_M (pseq f hR n).S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackLift (pseq f hR n).H.MF
    (((RigidHypercover.MapOver.homOverS φ n)).congr (MT_MF P.C _ φ P.inv).symm)

lemma US.h_total {n : ℕ} (P : US f R hR φ n) :
    (P.h).total ≫ (πF (pseq f hR n).H hR).total = (φ.homOverS n).total := by
  rw [← RigidCover.total_comp]
  exact RigidCover.total_eq_of_eq (MT_MF P.C _ φ P.inv) _ _

lemma key_eqToHom'' {A B : Scheme.{u}} (a : A = B) (b : B = A) : eqToHom a ≫ eqToHom b = 𝟙 A := by
  subst a
  simp

lemma cancel_aux {A B C D : Scheme.{u}} (x : A ⟶ B) (p : B = C) (q : C = B) (y : B ⟶ D) :
    (x ≫ eqToHom p) ≫ eqToHom q ≫ y = x ≫ y := by
  subst p
  simp

/-- The next co-stage. -/
def US.next {n : ℕ} (P : US f R hR φ n) : US f R hR φ (n + 1) where
  C := P.C.next (pbLC (pseq f hR n).H hR) (pseq f hR n).hS hT P.h
  inv b hb := by
    obtain ⟨a⟩ := b
    change a ≤ n + 1 at hb
    change ((χnext P.C _ _ hT P.h).app (op ⟨⦋a⦌, hb⟩)).left ≫
      ((φnextF (pseq f hR n).H hR (pseq f hR n).hS).app (op ⟨⦋a⦌, hb⟩)).left = _
    rcases Nat.lt_or_ge n a with h | h
    · obtain rfl : a = n + 1 := by omega
      rw [χnext_app_top, φnextF_app_top]
      simp only [Over.comp_left, eqToHom_map, Over.eqToHom_left]
      erw [Over.comp_left, Over.eqToHom_left, cancel_aux]
      change ((T.e n).hom ≫ (P.h).total) ≫ ((πF (pseq f hR n).H hR).total ≫ (R.e n).inv) =
        φ.ψ.app (op ⦋n + 1⦌)
      rw [Category.assoc, ← Category.assoc (P.h).total, P.h_total,
        RigidHypercover.MapOver.homOverS_total]
      simp
    · rw [χnext_app_low P.C _ _ hT P.h h, φnextF_app_low _ hR _ h]
      simp only [Over.comp_left, Over.map_map_left, Over.eqToHom_left]
      erw [Category.assoc, ← Category.assoc (eqToHom _), key_eqToHom'', Category.id_comp]
      exact P.inv ⦋a⦌ h

variable (hR φ) in
/-- The base co-stage. -/
def US.base : US f R hR φ 0 where
  C := base₀G (A₀F f R) (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackLift f
    (RigidHypercover.MapOver.exists_homOver₀ φ).choose)
  inv b hb := by
    obtain ⟨a⟩ := b
    change a ≤ 0 at hb
    obtain rfl : a = 0 := by omega
    change ((base₀G _ _).χ.app (op ⟨⦋0⦌, le_rfl⟩)).left ≫
      ((baseHomF f R).app (op ⟨⦋0⦌, le_rfl⟩)).left = _
    rw [base₀G_app]
    have e : (baseHomF f R).app (op ⟨⦋0⦌, le_rfl⟩) = baseF₀ f R := Category.comp_id _
    rw [e]
    change ((T.e₀.hom ≫ (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackLift f
      (RigidHypercover.MapOver.exists_homOver₀ φ).choose).total) ≫
        ((StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ f R.A₀).total ≫ R.e₀.inv)) = _
    rw [Category.assoc, ← Category.assoc (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total _),
      ← RigidCover.total_comp,
      RigidCover.total_eq_of_eq rfl _ (RigidHypercover.MapOver.exists_homOver₀ φ).choose,
      (RigidHypercover.MapOver.exists_homOver₀ φ).choose_spec]
    simp

variable (hR φ) in
/-- The sequence of co-stages into the pullback tower. -/
def useq : (n : ℕ) → US f R hR φ n :=
  Nat.rec (motive := fun n => US f R hR φ n) (US.base hR φ) fun _ P => P.next hT

/-- The maps of truncations into the pullback. -/
def uχ (n : ℕ) : (SimplicialObject.truncation n).obj (Tg g T) ⟶
    (SimplicialObject.truncation n).obj (RigidHypercover.pullback f hR).W :=
  (useq hR hT φ n).C.χ ≫ eqToHom (pKF f hR n)

lemma uχ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over Y) (n + 1) n (by omega)).map
      (uχ (hR := hR) hT (φ := φ) (n + 1)) = uχ (hR := hR) hT (φ := φ) n := by
  rw [uχ, uχ, Functor.map_comp]
  erw [eqToHom_map]
  erw [trunc_χnext _ _ _ hT]
  erw [Category.assoc, eqToHom_trans]
  rfl

lemma uχ_marks (j : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left) (ht : (T.decomp j).IsMark t) :
    ((RigidHypercover.pullback f hR).decomp j).IsMark
      (t ≫ ((uχ (hR := hR) hT (φ := φ) j).app (op ⟨⦋j⦌, le_rfl⟩)).left) := by
  rw [pullback_decomp]
  unfold sKF
  refine (Stage.isMark_transport (pKF f hR j) (pseq f hR j).S j le_rfl _).2 ?_
  rw [uχ, NatTrans.comp_app]
  erw [eqToHom_app]
  simp only [Over.comp_left, Over.eqToHom_left]
  erw [Category.assoc, Category.assoc, key_eqToHom'', Category.comp_id]
  exact (useq hR hT φ j).C.marks j le_rfl t ht

end RigidPullbackHyper

/-- **The universal property of the rigid pullback** (Isaksen, math/0106158, Prop. 6.10): for
`g : Z ⟶ Y` and a pointed rigid hypercovering `T` of `Z`, a rigid map over `g ≫ f` from `T` to `R`
gives a rigid map over `g` from `T` to `f^*R`. -/
theorem RigidHypercover.exists_mapOver_pullback {Ω : Type u} [Field Ω] {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) {g : Z ⟶ Y} {R : RigidHypercover Ω X} {T : RigidHypercover Ω Z}
    [IsLocallyNoetherian Y] (hR : R.Pointed) (hT : T.Pointed)
    (φ : RigidHypercover.MapOver (g ≫ f) T R) :
    Nonempty (RigidHypercover.MapOver g T (RigidHypercover.pullback f hR)) :=
  ⟨RigidHypercover.MapOver.ofTower (RigidPullbackHyper.uχ (hR := hR) hT (φ := φ))
    (RigidPullbackHyper.uχ_coherent hT) (RigidPullbackHyper.uχ_marks hT)⟩

end StableAdams.EtaleHomotopyType
