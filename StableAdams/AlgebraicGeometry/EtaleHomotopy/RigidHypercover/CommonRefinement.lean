module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Existence
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.IntersectionLift
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Common refinements of pointed rigid hypercoverings

Given pointed rigid hypercoverings `R` and `R'` of `X`, we build a pointed rigid hypercovering
`R''` with maps `R'' ⟶ R` and `R'' ⟶ R'` in `HRR(X)`, degree by degree.

A *stage map* `StageHom S R` from a rigid stage `(V, S)` to `R` is a map of truncated simplicial
objects `V ⟶ R.W|_{≤ n}` that is, in every degree, induced by a map of rigid covers over the
identity of `X` (degree `0`) or over the induced map of matching objects. Given stage maps to
`R` and `R'`, the new term in degree `n + 1` is the total space of the rigid product
`f^*A_R ∩ f'^*A_{R'}` of the pulled-back covers. Degeneracy lifts land in the marked components,
because the degeneracies of `R` and `R'` send marks to marks; this is where pointedness of `R`
and `R'` is used.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

namespace RigidRefine

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

/-- A rigid map from a stage to a rigid hypercovering: a map of truncated simplicial objects which
in every degree is induced by a map of rigid covers over the identity of `X` (degree `0`) or over
the induced map of matching objects. Such maps of rigid covers are unique when they exist, so
their existence is recorded as a proposition. -/
structure StageHom {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} (S : Stage Ω n V)
    (R : RigidHypercover Ω X) where
  /-- The underlying map of truncated simplicial objects. -/
  φ : V ⟶ (SimplicialObject.truncation n).obj R.W
  rigid₀ : ∃ h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (𝟙 X) S.c₀.A R.A₀,
    S.c₀.e.inv ≫ (φ.app (op ⟨⦋0⦌, Nat.zero_le n⟩)).left ≫ R.e₀.hom = h.total
  rigid : ∀ (k : ℕ) (hk : k + 1 ≤ n), ∃ h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver
    ((coskMap ((SimplicialObject.Truncated.trunc (Over X) n k (by omega)).map φ)).app
      (op ⦋k + 1⦌)).left (S.c k hk).A (R.A k),
    (S.c k hk).e.inv ≫ (φ.app (op ⟨⦋k + 1⦌, hk⟩)).left ≫ (R.e k).hom = h.total

variable {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} {S : Stage Ω n V}
  {R : RigidHypercover Ω X}

/-- A stage map sends marks to marks. -/
lemma StageHom.isMark (H : StageHom S R) (b : ℕ) (hb : b ≤ n) (t : Spec (.of Ω) ⟶ _)
    (ht : (S.decomp b hb).IsMark t) :
    (R.decomp b).IsMark (t ≫ (H.φ.app (op ⟨⦋b⦌, hb⟩)).left) := by
  obtain ⟨i, rfl⟩ := ht
  match b, hb, i with
  | 0, _, i =>
    obtain ⟨h, hw⟩ := H.rigid₀
    exact ⟨i ≫ 𝟙 X, Decomp.ofCover_mark_map _ _ _ h hw i⟩
  | k + 1, hk, i =>
    obtain ⟨h, hw⟩ := H.rigid k hk
    exact ⟨_, Decomp.ofCover_mark_map _ _ _ h hw i⟩

/-- The induced map of matching objects in degree `n + 1`. -/
abbrev Mφ (H : StageHom S R) : (M V).left ⟶ matchingObj R.W n :=
  ((coskMap H.φ).app (op ⦋n + 1⦌)).left

/-- The degeneracy `R(e) : R_b ⟶ R_{n+1}`, read from the truncation. -/
abbrev Rdeg (R : RigidHypercover Ω X) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) :
    ((SimplicialObject.truncation n).obj R.W).obj (op ⟨b, hb⟩) ⟶ R.W.obj (op ⦋n + 1⦌) :=
  R.W.map e.op

/-- Degeneracies of `R` are compatible with the degeneracy cones of `V`. -/
lemma StageHom.degen_matching (H : StageHom S R) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) :
    H.φ.app (op ⟨b, hb⟩) ≫ Rdeg R hb e ≫
        ((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌) =
      cone V hb e ≫ (coskMap H.φ).app (op ⦋n + 1⦌) := by
  refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun a ha β => ?_
  have h1 := coskAdj_unit_π R.W ha β
  have h2 := coskMap_π H.φ (m := ⦋n + 1⦌) ha β
  have h3 := cone_π V ha hb e β
  have h4 := tMap_naturality H.φ ha hb (β ≫ e)
  have h5 : Rdeg R hb e ≫ R.W.map β.op =
      tMap ((SimplicialObject.truncation n).obj R.W) ha hb (β ≫ e) :=
    (R.W.map_comp e.op β.op).symm
  rw [Category.assoc, Category.assoc]
  erw [h1]
  rw [Category.assoc, h2, ← Category.assoc (cone V hb e), h3, h4]
  congr 1

@[reassoc]
lemma StageHom.degen_matching_left (H : StageHom S R) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) :
    (H.φ.app (op ⟨b, hb⟩)).left ≫ (Rdeg R hb e).left ≫ matchingHom R.W n =
      (cone V hb e).left ≫ Mφ H :=
  congrArg CommaMorphism.left (H.degen_matching hb e)

section degLift

variable (H : StageHom S R) (hR : R.Pointed) {b : SimplexCategory} (hb : b.len ≤ n)
  (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (i : (S.decomp b.len hb).I)

/-- The degeneracy of `R` restricted to a summand of `V_b`, in the total space of `R`'s cover. -/
def Gfull : (S.decomp b.len hb).U i ⟶ (R.A n).total :=
  Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ (H.φ.app (op ⟨b, hb⟩)).left ≫
    (Rdeg R hb e).left ≫ (R.e n).hom

lemma Gfull_totalMap :
    Gfull H hb e i ≫ (R.A n).totalMap =
      (Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ (cone V hb e).left) ≫ Mφ H := by
  simp only [Gfull, Category.assoc, R.w n]
  exact congrArg (fun z => Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ z)
    (H.degen_matching_left hb e)

include hR he in
lemma u_Gfull :
    (S.decomp b.len hb).u i ≫ Gfull H hb e i =
      markA (R.A n) (((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ Mφ H) := by
  obtain ⟨y, hy⟩ := H.isMark b.len hb _ ⟨i, rfl⟩
  obtain ⟨z, hz⟩ := hR (n + 1) b.len e he _ ⟨y, rfl⟩
  have h₁ : (S.decomp b.len hb).u i ≫ Gfull H hb e i = markA (R.A n) z := by
    have e1 : (S.decomp b.len hb).u i ≫ Gfull H hb e i =
        (((S.decomp b.len hb).mark i ≫ (H.φ.app (op ⟨b, hb⟩)).left) ≫
          (Rdeg R hb e).left) ≫ (R.e n).hom := by
      simp only [Gfull, Decomp.mark, Category.assoc]
    have e2 : ((S.decomp b.len hb).mark i ≫ (H.φ.app (op ⟨b, hb⟩)).left) ≫ (Rdeg R hb e).left =
        (R.decomp (n + 1)).mark z :=
      (congrArg (· ≫ (Rdeg R hb e).left) hy).trans hz
    rw [e1, e2]
    simp [Decomp.mark, Decomp.ofCover, RigidHypercover.decomp, markA]
  have h₃ : markA (R.A n) z ≫ (R.A n).totalMap = z := by
    change ((R.A n).nbhd z).u ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) z ≫ (R.A n).totalMap = z
    erw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap]
    exact ((R.A n).nbhd z).fac
  have h₄ : ((S.decomp b.len hb).u i ≫ Gfull H hb e i) ≫ (R.A n).totalMap =
      ((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ Mφ H := by
    rw [Category.assoc, Gfull_totalMap]
    simp only [Decomp.mark, Category.assoc]
  have h₂ : z = ((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ Mφ H :=
    h₃.symm.trans ((congrArg (· ≫ (R.A n).totalMap) h₁).symm.trans h₄)
  rw [h₁, h₂]

include hR he in
lemma exists_degLift : ∃ g : (S.decomp b.len hb).U i ⟶ ((R.A n).nbhd
    (((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ Mφ H)).U,
    g ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) _ = Gfull H hb e i := by
  refine exists_fac_of_mem (Gfull H hb e i) ((S.decomp b.len hb).u i (Classical.arbitrary _))
    _ ?_
  rw [← Scheme.Hom.comp_apply, u_Gfull H hR hb e he i, markA, Scheme.Hom.comp_apply, sumIdx_ι]

/-- The pointed lift of the degeneracy of `R` on a summand. -/
def degLift : (S.decomp b.len hb).U i ⟶ ((R.A n).nbhd
    (((S.decomp b.len hb).mark i ≫ (cone V hb e).left) ≫ Mφ H)).U :=
  (exists_degLift H hR hb e he i).choose

@[reassoc]
lemma degLift_ι : degLift H hR hb e he i ≫ Sigma.ι (fun x => ((R.A n).nbhd x).U) _ =
    Gfull H hb e i :=
  (exists_degLift H hR hb e he i).choose_spec

lemma degLift_pt : (S.decomp b.len hb).u i ≫ degLift H hR hb e he i = ((R.A n).nbhd _).u := by
  rw [← cancel_mono (Sigma.ι (fun x => ((R.A n).nbhd x).U) _), Category.assoc, degLift_ι,
    u_Gfull H hR hb e he i]

lemma degLift_p : degLift H hR hb e he i ≫ ((R.A n).nbhd _).p =
    (Sigma.ι _ i ≫ (S.decomp b.len hb).iso.inv ≫ (cone V hb e).left) ≫ Mφ H := by
  rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, degLift_ι_assoc, Gfull_totalMap]

end degLift

/-! ### The rigid product lifting cover -/

section refLC

variable [IsLocallyNoetherian X] {R' : RigidHypercover Ω X}

/-- **The rigid product lifting cover**: the common refinement of the pullbacks of the rigid
covers of the matching objects of `R` and `R'`, with the summandwise lifts of their
degeneracies. -/
def refLC (H : StageHom S R) (H' : StageHom S R') (hR : R.Pointed) (hR' : R'.Pointed) :
    LiftCover S :=
  haveI := isLocallyNoetherian_M S
  { A := StableAdams.AlgebraicPermutativeCategories.RigidCover.inter
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover (Mφ H) (R.A n))
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover (Mφ H') (R'.A n))
    a := fun hb e he i => interLift (Mφ H) (Mφ H') (R.A n) (R'.A n)
      (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (cone V hb e).left) ((S.decomp _ hb).u i)
      ((S.decomp _ hb).mark i ≫ (cone V hb e).left) (by simp only [Decomp.mark, Category.assoc])
      (degLift H hR hb e he i) (degLift_p H hR hb e he i) (degLift_pt H hR hb e he i)
      (degLift H' hR' hb e he i) (degLift_p H' hR' hb e he i) (degLift_pt H' hR' hb e he i)
    a_p := fun hb e he i => interLift_p _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a_pt := fun hb e he i => interLift_pt _ _ _ _ _ _ _ _ _ _ _ _ _ _ }

/-- The map from the rigid product to the first factor. -/
def refFst (H : StageHom S R) (H' : StageHom S R') (hR : R.Pointed) (hR' : R'.Pointed) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (Mφ H) (refLC H H' hR hR').A (R.A n) :=
  haveI := isLocallyNoetherian_M S
  ((StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst _ _)).comp
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ (Mφ H) (R.A n))).congr (Category.id_comp _)

/-- The map from the rigid product to the second factor. -/
def refSnd (H : StageHom S R) (H' : StageHom S R') (hR : R.Pointed) (hR' : R'.Pointed) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (Mφ H') (refLC H H' hR hR').A (R'.A n) :=
  haveI := isLocallyNoetherian_M S
  ((StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd _ _)).comp
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ (Mφ H') (R'.A n))).congr (Category.id_comp _)

end refLC

/-! ### Extending a stage map along a lifting cover -/

lemma markA_total {B B' : Scheme.{u}} {f : B ⟶ B'} {A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B}
    {A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B'} (h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f A A')
    (x : Spec (.of Ω) ⟶ B) : markA A x ≫ h.total = markA A' (x ≫ f) := by
  change ((A.nbhd x).u ≫ Sigma.ι (fun x => (A.nbhd x).U) x) ≫ h.total = _
  rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total, ← Category.assoc, h.pt]

section extend

variable (L : LiftCover S) (H : StageHom S R)
  (htot : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (Mφ H) L.A (R.A n))

lemma e_inv_hom_eq :
    (R.e n).inv ≫ (R.W.obj (op ⦋n + 1⦌)).hom =
      (R.A n).totalMap ≫ (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom := by
  have hw := Over.w (((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌))
  have : (R.W.obj (op ⦋n + 1⦌)).hom = (R.e n).hom ≫ (R.A n).totalMap ≫
      (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom := by
    rw [← Category.assoc, R.w n]
    exact hw.symm
  rw [this, Iso.inv_hom_id_assoc]

/-- The new component of the extended stage map. -/
def psi : Ynew L ⟶ R.W.obj (op ⦋n + 1⦌) :=
  Over.homMk (htot.total ≫ (R.e n).inv) (by
    change _ = L.A.totalMap ≫ (M V).hom
    rw [Category.assoc, e_inv_hom_eq, ← Category.assoc,
      StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, Category.assoc]
    exact congrArg (L.A.totalMap ≫ ·) (Over.w ((coskMap H.φ).app (op ⦋n + 1⦌))))

lemma psi_unit : psi L H htot ≫ ((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌) =
    mO L ≫ (coskMap H.φ).app (op ⦋n + 1⦌) := by
  apply Over.OverMorphism.ext
  change (htot.total ≫ (R.e n).inv) ≫ matchingHom R.W n = L.A.totalMap ≫ Mφ H
  rw [Category.assoc, ← R.w n, Iso.inv_hom_id_assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap]

lemma psi_face (hS : S.Pointed) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    psi L H htot ≫ OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj R.W)
      (by omega) le_rfl β = (data L hS).m ≫ (data L hS).π hb β ≫ OneStep.Data.φa H.φ hb := by
  have h1 := coskAdj_unit_π R.W hb β
  have h2 := coskMap_π H.φ (m := ⦋n + 1⦌) hb β
  change psi L H htot ≫ R.W.map β.op = mO L ≫ π V hb β ≫ H.φ.app (op ⟨b, hb⟩)
  exact (congrArg (psi L H htot ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π _ hb β) (psi_unit L H htot)).trans ((Category.assoc _ _ _).trans
      (congrArg (mO L ≫ ·) h2))))

lemma psi_degen (hS : S.Pointed) (hR : R.Pointed) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    (data L hS).lift hb e he ≫ psi L H htot = OneStep.Data.φa H.φ hb ≫
      OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj R.W) le_rfl (by omega) e := by
  change liftE L hb e he ≫ psi L H htot = H.φ.app (op ⟨b, hb⟩) ≫ Rdeg R hb e
  apply Over.OverMorphism.ext
  rw [← cancel_mono (R.e n).hom]
  change liftL L hb e he ≫ (htot.total ≫ (R.e n).inv) ≫ (R.e n).hom =
    (H.φ.app (op ⟨b, hb⟩)).left ≫ (Rdeg R hb e).left ≫ (R.e n).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Decomp.hom_ext_of_marks (S.decomp b.len hb) (R.A n) _ _ ?_ fun i => ?_
  · rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, liftL_totalMap_assoc,
      Category.assoc, Category.assoc, R.w n, H.degen_matching_left]
  · rw [← Category.assoc, mark_liftL, markA_total, ← u_Gfull H hR hb e he i]
    simp only [Gfull, Decomp.mark, Category.assoc]

/-- **The extended stage map.** -/
def φnext (hS : S.Pointed) (hR : R.Pointed) :
    Zext L hS ⟶ (SimplicialObject.truncation (n + 1)).obj R.W :=
  (data L hS).extendHom H.φ (psi L H htot) (fun hb β => psi_face L H htot hS hb β)
    (fun hb e he => psi_degen L H htot hS hR hb e he)

end extend

/-! ### Transport and extension of stage maps -/

/-- Transport of a stage map along an equality of truncated objects. -/
def StageHom.transport {V' : SimplicialObject.Truncated (Over X) n} (p : V = V')
    (H : StageHom S R) : StageHom (p ▸ S : Stage Ω n V') R := by
  subst p
  exact H

lemma StageHom.transport_φ {V' : SimplicialObject.Truncated (Over X) n} (p : V = V')
    (H : StageHom S R) : (H.transport p).φ = eqToHom p.symm ≫ H.φ := by
  subst p
  simp [StageHom.transport]

omit [Field Ω] in
lemma coskMap_eqToHom_comp {V' W' : SimplicialObject.Truncated (Over X) n} (p : V = V')
    (ψ : V' ⟶ W') (m : SimplexCategoryᵒᵖ) :
    ((coskMap (eqToHom p ≫ ψ)).app m).left =
      eqToHom (congrArg (fun U => ((coskV U).obj m).left) p) ≫ ((coskMap ψ).app m).left := by
  subst p
  simp

/-- Transporting a map of rigid covers along an equality of bases of cover data. -/
lemma CovData.exists_homOver_baseEq {B B' T T₂ : Scheme.{u}} {q : T ⟶ B} (hB : B = B')
    (c : CovData Ω q) {f : B ⟶ T₂} {A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₂}
    (h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f c.A A₂) (ψ : T ⟶ A₂.total)
    (hw : c.e.inv ≫ ψ = h.total) :
    ∃ h' : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (eqToHom hB.symm ≫ f) (c.baseEq hB).A A₂,
      (c.baseEq hB).e.inv ≫ ψ = h'.total := by
  subst hB
  exact ⟨h.congr (Category.id_comp _).symm,
    hw.trans (RigidCover.total_eq_of_eq (Category.id_comp _).symm _ _)⟩

section next

variable (L : LiftCover S) (H : StageHom S R)
  (htot : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (Mφ H) L.A (R.A n)) (hS : S.Pointed)
  (hR : R.Pointed)

lemma φnext_app_low {a : ℕ} (h : a ≤ n) :
    (φnext L H htot hS hR).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      (H.transport (trunc_Zext L hS).symm).φ.app (op ⟨⦋a⦌, h⟩) := by
  rw [StageHom.transport_φ, NatTrans.comp_app, eqToHom_app]
  exact (data L hS).extendHom_app_low (W := (SimplicialObject.truncation (n + 1)).obj R.W) H.φ
    (psi L H htot) (fun hb β => psi_face L H htot hS hb β)
    (fun hb e he => psi_degen L H htot hS hR hb e he) h

lemma trunc_φnext :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map
      (φnext L H htot hS hR) = (H.transport (trunc_Zext L hS).symm).φ := by
  exact ((data L hS).trunc_map_extendHom (W := (SimplicialObject.truncation (n + 1)).obj R.W)
    H.φ (psi L H htot)
    (fun hb β => psi_face L H htot hS hb β)
    (fun hb e he => psi_degen L H htot hS hR hb e he)).trans
    (StageHom.transport_φ _ _).symm

/-- **The extended stage map** is a rigid map from the extended stage. -/
def StageHom.next : StageHom (Snext L hS) R where
  φ := φnext L H htot hS hR
  rigid₀ := by
    have h := (H.transport (trunc_Zext L hS).symm).rigid₀
    rw [← φnext_app_low L H htot hS hR (Nat.zero_le n)] at h
    exact h
  rigid k hk := by
    by_cases h : k + 1 ≤ n
    · rw [Snext, Stage.extendTop_c_low _ _ _ k hk h]
      have h' := (H.transport (trunc_Zext L hS).symm).rigid k h
      rw [← φnext_app_low L H htot hS hR h] at h'
      obtain ⟨g, hg⟩ := h'
      have hb := congrArg (fun ψ => ((coskMap ((SimplicialObject.Truncated.trunc (Over X) n k
        (by omega)).map ψ)).app (op ⦋k + 1⦌)).left) (trunc_φnext L H htot hS hR)
      exact ⟨g.congr hb.symm, hg.trans (RigidCover.total_eq_of_eq hb.symm _ _)⟩
    · obtain rfl : n = k := by omega
      rw [Snext, Stage.extendTop_c_top]
      have hbase : ((coskMap ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n
          (by omega)).map (φnext L H htot hS hR))).app (op ⦋n + 1⦌)).left =
          eqToHom (hB L hS).symm ≫ Mφ H := by
        have := (data L hS).trunc_map_extendHom
          (W := (SimplicialObject.truncation (n + 1)).obj R.W) H.φ (psi L H htot)
          (fun hb β => psi_face L H htot hS hb β)
          (fun hb e he => psi_degen L H htot hS hR hb e he)
        erw [this, coskMap_eqToHom_comp]
        rfl
      have hw : ((c₁ L).ofIso (topIso L hS)).e.inv ≫
          ((φnext L H htot hS hR).app (op ⟨⦋n + 1⦌, le_rfl⟩)).left ≫ (R.e n).hom =
          htot.total := by
        erw [OneStep.Data.extendHom_app_top]
        change (𝟙 _ ≫ (eqToHom (data L hS).extend_obj_top.symm).left) ≫
          ((eqToHom (data L hS).extend_obj_top).left ≫ htot.total ≫ (R.e n).inv) ≫ (R.e n).hom =
            htot.total
        rw [Category.id_comp, ← Category.assoc, ← Category.assoc, ← Over.comp_left, eqToHom_trans,
          eqToHom_refl, Over.id_left, Category.id_comp]
        exact (Category.assoc _ _ _).trans ((congrArg (htot.total ≫ ·) (Iso.inv_hom_id _)).trans
          (Category.comp_id _))
      obtain ⟨g, hg⟩ := CovData.exists_homOver_baseEq (hB L hS) ((c₁ L).ofIso (topIso L hS))
        htot _ hw
      exact ⟨g.congr hbase.symm, hg.trans (RigidCover.total_eq_of_eq hbase.symm _ _)⟩

end next

end RigidRefine

end StableAdams.EtaleHomotopyType
