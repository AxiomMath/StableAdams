module

public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.HomIntoOneStepExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CoskeletonLift
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Existence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CommonRefinement
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid maps into rigid stages

Fix `g : Z ⟶ X` and a pointed rigid hypercovering `T` of `Z`. A *co-stage* into an `n`-truncated
rigid stage `(V, S)` over `X` is a map `χ : T|_{≤ n} ⟶ V` over `g` (a map of truncated simplicial
objects `(T ⋙ Over.map g)|_{≤ n} ⟶ V` in `Sch/X`) sending marks to marks (`CoStage`).

Given a lifting cover `L` of a pointed stage `S` and a map of rigid covers
`h : (T.A n) ⟶ L.A` over the induced map of matching objects `M_{n+1} T ⟶ M_{n+1} V`, a co-stage
extends to the one-step extension (`CoStage.next`): the new component is `e_T ≫ h.total`, and its
compatibility with degeneracies follows from pointedness of `T` and `S` by uniqueness of pointed
maps into rigid covers.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

namespace RigidInto

variable {Ω : Type u} [Field Ω] {X Z : Scheme.{u}} (g : Z ⟶ X) (T : RigidHypercover Ω Z)

/-- `T` pushed along `g`, as a simplicial object of `Sch/X`. -/
abbrev Tg : SimplicialObject (Over X) := T.W ⋙ Over.map g

/-- **A co-stage**: a map of `n`-truncations over `g` sending marks to marks. -/
structure CoStage {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} (S : Stage Ω n V) where
  /-- The map of truncations. -/
  χ : (SimplicialObject.truncation n).obj (Tg g T) ⟶ V
  marks : ∀ (j : ℕ) (hj : j ≤ n) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left),
    (T.decomp j).IsMark t → (S.decomp j hj).IsMark (t ≫ (χ.app (op ⟨⦋j⦌, hj⟩)).left)

variable {g T} {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} {S : Stage Ω n V}

/-- The induced map of matching objects `M_{n+1} T ⟶ M_{n+1} V`. -/
def CoStage.MT (C : CoStage g T S) : matchingObj T.W n ⟶ (M V).left :=
  Mf g (V := (SimplicialObject.truncation n).obj T.W) (V' := V)
    (fun b hb => (C.χ.app (op ⟨b, hb⟩)).left) (fun b hb => Over.w (C.χ.app (op ⟨b, hb⟩)))
    (fun b b' hb hb' t => congrArg CommaMorphism.left (C.χ.naturality
      (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨b, hb⟩ : SimplexCategory.Truncated n))
        (Y := ⟨b', hb'⟩) t)))) ⦋n + 1⦌

/-- The components of a co-stage, as maps of terms of `T`. -/
abbrev CoStage.χl (C : CoStage g T S) {b : SimplexCategory} (hb : b.len ≤ n) :
    (tObj ((SimplicialObject.truncation n).obj T.W) hb).left ⟶ (tObj V hb).left :=
  (C.χ.app (op ⟨b, hb⟩)).left

/-- The faces of `T` with target a term of its truncation. -/
abbrev Tm (W : SimplicialObject (Over Z)) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    (W.obj (op ⦋n + 1⦌)).left ⟶ (tObj ((SimplicialObject.truncation n).obj W) hb).left :=
  (W.map β.op).left

@[reassoc]
lemma CoStage.MT_π (C : CoStage g T S) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    C.MT ≫ (π V hb β).left =
      (π ((SimplicialObject.truncation n).obj T.W) hb β).left ≫ C.χl hb :=
  Mf_π _ _ _ _ _ _ _

lemma CoStage.MT_hom (C : CoStage g T S) :
    C.MT ≫ (M V).hom = (((SimplicialObject.cosk n).obj T.W).obj (op ⦋n + 1⦌)).hom ≫ g :=
  Mf_hom _ _ _ _ _

/-- The faces of `T` through the matching object. -/
lemma matching_π (W : SimplicialObject (Over Z)) {b : SimplexCategory} (hb : b.len ≤ n)
    (β : b ⟶ ⦋n + 1⦌) :
    matchingHom W n ≫ (π ((SimplicialObject.truncation n).obj W) hb β).left = Tm W hb β :=
  (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (coskAdj_unit_π W hb β))

/-- The degeneracy-cone compatibility of a co-stage. -/
lemma CoStage.degen_matching (C : CoStage g T S) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) :
    (T.W.map e.op).left ≫ matchingHom T.W n ≫ C.MT =
      (C.χ.app (op ⟨b, hb⟩)).left ≫ (cone V hb e).left := by
  let s : Over X := (Over.map g).obj (T.W.obj (op b))
  let l : s ⟶ M V := Over.homMk ((T.W.map e.op).left ≫ matchingHom T.W n ≫ C.MT) (by
    change _ ≫ (M V).hom = (T.W.obj (op b)).hom ≫ g
    rw [Category.assoc, Category.assoc, C.MT_hom, ← Category.assoc (matchingHom T.W n)]
    erw [Over.w (((SimplicialObject.coskAdj n).unit.app T.W).app (op ⦋n + 1⦌))]
    rw [← Category.assoc]
    erw [Over.w (T.W.map e.op)])
  let r : s ⟶ M V := C.χ.app (op ⟨b, hb⟩) ≫ cone V hb e
  have key : l = r := by
    refine hom_ext_cosk V _ _ fun a ha β => ?_
    apply Over.OverMorphism.ext
    change ((T.W.map e.op).left ≫ matchingHom T.W n ≫ C.MT) ≫ (π V ha β).left =
      ((C.χ.app (op ⟨b, hb⟩)).left ≫ (cone V hb e).left) ≫ (π V ha β).left
    have h3 : (T.W.map e.op).left ≫ Tm T.W ha β = (T.W.map (β ≫ e).op).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (T.W.map_comp e.op β.op).symm)
    have h4 : (T.W.map (β ≫ e).op).left ≫ C.χl ha =
        C.χl hb ≫ (tMap V ha hb (β ≫ e)).left :=
      (Over.comp_left ..).symm.trans ((congrArg CommaMorphism.left (C.χ.naturality
        (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨a, ha⟩ : SimplexCategory.Truncated n))
          (Y := ⟨b, hb⟩) (β ≫ e))))).trans (Over.comp_left ..))
    have h5 : (cone V hb e).left ≫ (π V ha β).left = (tMap V ha hb (β ≫ e)).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (cone_π V ha hb e β))
    change ((T.W.map e.op).left ≫ matchingHom T.W n ≫ C.MT) ≫ (π V ha β).left =
      (C.χl hb ≫ (cone V hb e).left) ≫ (π V ha β).left
    have h1 := C.MT_π ha β
    have h2 := matching_π T.W (n := n) ha β
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((T.W.map e.op).left ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (fun z => (T.W.map e.op).left ≫ matchingHom T.W n ≫ z) h1).trans ?_
    refine (congrArg (fun z => (T.W.map e.op).left ≫ z) (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (fun z => (T.W.map e.op).left ≫ z ≫ C.χl ha) h2).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ C.χl ha) h3).trans ?_
    refine h4.trans ?_
    exact (congrArg (C.χl hb ≫ ·) h5.symm).trans (Category.assoc _ _ _).symm
  exact congrArg CommaMorphism.left key

variable (C : CoStage g T S) (L : LiftCover S) (hS : S.Pointed) (hT : T.Pointed)
  (h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver C.MT (T.A n) L.A)

/-- The new component of the co-stage. -/
def ψtop : (Tg g T).obj (op ⦋n + 1⦌) ⟶ (data L hS).Y :=
  Over.homMk ((T.e n).hom ≫ h.total) (by
    change ((T.e n).hom ≫ h.total) ≫ L.A.totalMap ≫ (M V).hom = (T.W.obj (op ⦋n + 1⦌)).hom ≫ g
    rw [Category.assoc, ← Category.assoc h.total, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap,
      Category.assoc, C.MT_hom, ← Category.assoc, ← Category.assoc, T.w n]
    erw [Over.w (((SimplicialObject.coskAdj n).unit.app T.W).app (op ⦋n + 1⦌))]
    rfl)

lemma ψtop_totalMap : ((T.e n).hom ≫ h.total) ≫ L.A.totalMap = matchingHom T.W n ≫ C.MT := by
  rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap, ← Category.assoc, T.w n]

lemma ψtop_face {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    ψtop C L hS h ≫ (data L hS).m ≫ (data L hS).π hb β =
      OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj (Tg g T)) (by omega) le_rfl β ≫
        OneStep.Data.φb (W := (SimplicialObject.truncation (n + 1)).obj (Tg g T)) C.χ hb := by
  apply Over.OverMorphism.ext
  change ((T.e n).hom ≫ h.total) ≫ L.A.totalMap ≫ (π V hb β).left =
    (T.W.map β.op).left ≫ (C.χ.app (op ⟨b, hb⟩)).left
  change ((T.e n).hom ≫ h.total) ≫ L.A.totalMap ≫ (π V hb β).left = Tm T.W hb β ≫ C.χl hb
  rw [← Category.assoc, ψtop_totalMap, Category.assoc, C.MT_π, ← Category.assoc, matching_π]

include hS hT in
lemma ψtop_degen {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj (Tg g T)) le_rfl (by omega) e ≫
      ψtop C L hS h =
      OneStep.Data.φb (W := (SimplicialObject.truncation (n + 1)).obj (Tg g T)) C.χ hb ≫
        (data L hS).lift hb e he := by
  apply Over.OverMorphism.ext
  change (T.W.map e.op).left ≫ (T.e n).hom ≫ h.total =
    (C.χ.app (op ⟨b, hb⟩)).left ≫ liftL L hb e he
  have htot : ((T.W.map e.op).left ≫ (T.e n).hom ≫ h.total) ≫ L.A.totalMap =
      ((C.χ.app (op ⟨b, hb⟩)).left ≫ liftL L hb e he) ≫ L.A.totalMap := by
    rw [Category.assoc, ψtop_totalMap, Category.assoc, liftL_totalMap, C.degen_matching hb e]
  refine Decomp.hom_ext_of_marks (T.decomp b.len) L.A _ _ htot fun i => ?_
  -- the left side at a mark
  obtain ⟨x, hx⟩ := hT (n + 1) b.len e he _ ⟨i, rfl⟩
  have hl : (T.decomp b.len).mark i ≫ (T.W.map e.op).left ≫ (T.e n).hom ≫ h.total =
      markA L.A (x ≫ C.MT) := by
    rw [← Category.assoc, hx]
    change ((markA (T.A n) x ≫ (T.e n).inv) ≫ (T.e n).hom) ≫ h.total = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact RigidRefine.markA_total h (x : Spec (.of Ω) ⟶ matchingObj T.W n)
  -- the right side at a mark
  obtain ⟨i', hi'⟩ := C.marks b.len hb _ ⟨i, rfl⟩
  have hr : (T.decomp b.len).mark i ≫ (C.χ.app (op ⟨b, hb⟩)).left ≫ liftL L hb e he =
      markA L.A ((S.decomp b.len hb).mark i' ≫ (cone V hb e).left) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ liftL L hb e he) hi').trans
      (mark_liftL L hb e he i'))
  have hp : ∀ {B : Scheme.{u}} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (y), markA A y ≫ A.totalMap = y :=
    fun A y => by rw [markA, Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap,
      StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]
  have e1 : (T.decomp b.len).mark i ≫ ((T.W.map e.op).left ≫ (T.e n).hom ≫ h.total) ≫
      L.A.totalMap = (T.decomp b.len).mark i ≫ ((C.χ.app (op ⟨b, hb⟩)).left ≫ liftL L hb e he) ≫
        L.A.totalMap := congrArg ((T.decomp b.len).mark i ≫ ·) htot
  have e2 : x ≫ C.MT = (S.decomp b.len hb).mark i' ≫ (cone V hb e).left := by
    have l1 : (T.decomp b.len).mark i ≫ ((T.W.map e.op).left ≫ (T.e n).hom ≫ h.total) ≫
        L.A.totalMap = x ≫ C.MT :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.A.totalMap) hl).trans (hp _ _))
    have l2 : (T.decomp b.len).mark i ≫ ((C.χ.app (op ⟨b, hb⟩)).left ≫ liftL L hb e he) ≫
        L.A.totalMap = (S.decomp b.len hb).mark i' ≫ (cone V hb e).left :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.A.totalMap) hr).trans (hp _ _))
    exact l1.symm.trans (e1.trans l2)
  exact hl.trans ((congrArg (markA L.A) e2).trans hr.symm)

/-- The extended map of truncations. -/
def χnext : (SimplicialObject.truncation (n + 1)).obj (Tg g T) ⟶ Zext L hS :=
  (data L hS).homInto (W := (SimplicialObject.truncation (n + 1)).obj (Tg g T)) C.χ (ψtop C L hS h)
    (fun hb β => ψtop_face C L hS h hb β) (fun hb e he => ψtop_degen C L hS hT h hb e he)

lemma trunc_χnext :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (χnext C L hS hT h) =
      C.χ ≫ eqToHom (trunc_Zext L hS).symm :=
  (data L hS).trunc_map_homInto _ _ _ _

lemma χnext_app_low {a : ℕ} (ha : a ≤ n) :
    (χnext C L hS hT h).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) =
      C.χ.app (op ⟨⦋a⦌, ha⟩) ≫ eqToHom ((data L hS).objE_low ha).symm :=
  (data L hS).homInto_app_low _ _ _ _ ha

lemma χnext_app_top :
    (χnext C L hS hT h).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
      ψtop C L hS h ≫ eqToHom (data L hS).extend_obj_top.symm :=
  (data L hS).homInto_app_top _ _ _ _

/-- **The one-step extension of a co-stage.** -/
def CoStage.next : CoStage g T (Snext L hS) where
  χ := χnext C L hS hT h
  marks j hj t ht := by
    rcases Nat.lt_or_ge n j with hj' | hj'
    · obtain rfl : j = n + 1 := by omega
      obtain ⟨x, rfl⟩ := ht
      rw [Snext, Stage.extendTop_decomp_top, isMark_ctop, χnext_app_top]
      have h1 : (ψtop C L hS h ≫ eqToHom (data L hS).extend_obj_top.symm).left ≫ (topIso L hS).hom =
          (ψtop C L hS h).left := by
        change _ ≫ (eqToHom (data L hS).extend_obj_top).left = _
        rw [← Over.comp_left, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hval : (T.decomp (n + 1)).mark x ≫ (ψtop C L hS h).left = markA L.A (x ≫ C.MT) := by
        change ((markA (T.A n) x ≫ (T.e n).inv) ≫ (T.e n).hom ≫ h.total) = _
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact RigidRefine.markA_total h (x : Spec (.of Ω) ⟶ matchingObj T.W n)
      rw [Category.assoc, h1]
      erw [hval]
      exact ⟨x ≫ C.MT, by simp [Decomp.mark, Decomp.ofCover, CovData.decomp, c₁, markA]⟩
    · rw [Snext, Stage.extendTop_decomp_low _ _ _ j hj']
      refine (Stage.isMark_transport (trunc_Zext L hS).symm S j hj' _).2 ?_
      rw [χnext_app_low C L hS hT h hj']
      have key : ∀ {A B : Scheme.{u}} (a : A = B) (b : B = A), eqToHom a ≫ eqToHom b = 𝟙 A :=
        fun a b => by subst a; simp
      simp only [Over.comp_left, Over.eqToHom_left]
      erw [Category.assoc, Category.assoc, key, Category.comp_id]
      exact C.marks j hj' t ht

end RigidInto

end StableAdams.EtaleHomotopyType
