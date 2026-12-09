module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.DescendedCover
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentEquivalence
import StableAdams.Topology.Covering.Pullback
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.Faithful
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence descends along finite surjections

Let `π : X ⟶ Z` be finite surjective, `Z` affine of finite type over `ℂ`. Given a finite-fibre
surjective covering `f : E → Pt Z`, Riemann existence for `X` algebraizes its pullback
`EX = E ×_{Pt Z} Pt X` by a finite étale `v : V ⟶ X` with `α : Pt V ≃ₜ EX`. The canonical gluing
`θ` is turned into an actual descent datum (`glueDatum`):

* `theta_pt`: `θ` on raw points: it preserves the `E`-component and moves the base point from `p₁ r`
  to `p₂ r`;
* `tr_fst`, `tr_pt`: the transported isomorphisms `tr` on raw points;
* the diagonal and cocycle conditions are checked on complex points (`eq_of_comp_point_eq`).

Effective descent (`descObj`, `descCounit`) gives a finite étale `g : W ⟶ Z` with
`W ×_Z X ≅ V` compatible with `θ`. The compatibility evaluated on points is the `hcompat`
premise of `riemannExistence_of_descended`, giving **`riemannExistenceAffine_of_finiteSurjective`**.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology
open StableAdams.AlgebraicPermutativeCategories.FiniteSurjectiveDescent

namespace StableAdams.EtaleHomotopyType

namespace Artin

section glue

variable {Z X V : Over SpecC} (π : X ⟶ Z) {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)
  (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)
  (θ : pbOver v (rp₁ π) ≅ pbOver v (rp₂ π)) (hθ1 : θ.hom ≫ pbProj v (rp₂ π) = pbProj v (rp₁ π))
  (hθ2 : ∀ y, ptFunctor.map θ.hom y = canPt π f v α hα y)

include hθ2 in
/-- **`θ` on raw points.** -/
lemma theta_pt (y : SpecC ⟶ pullback v.left (pullback.fst π.left π.left))
    (hy : y ≫ pullback.snd _ _ ≫ pullback.fst π.left π.left ≫ X.hom = 𝟙 _)
    (a a' : Pt V.hom) (ha : a.1 = y ≫ pullback.fst _ _)
    (ha' : a'.1 = (y ≫ θ.hom.left) ≫ pullback.fst _ _) :
    (α a').1.1 = (α a).1.1 ∧ ((α a').1.2).1 = y ≫ pullback.snd _ _ ≫ pullback.snd π.left π.left := by
  have hyP : y ≫ pbStr v (rp₁ π) = 𝟙 _ := by
    change y ≫ pullback.snd _ _ ≫ pullback.fst π.left π.left ≫ π.left ≫ Z.hom = 𝟙 _
    rw [Over.w π]; exact hy
  let yP : ptFunctor.obj (pbOver v (rp₁ π)) := ⟨y, hyP⟩
  have h2 := congrArg (pbPtHomeo v (rp₂ π)) (hθ2 yP)
  have hc : pbPtHomeo v (rp₂ π) (canPt π f v α hα yP) = canTop π f v α hα (pbPtHomeo v (rp₁ π) yP) := by
    change pbPtHomeo v (rp₂ π) ((pbPtHomeo v (rp₂ π)).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [hc] at h2
  set q := pbPtHomeo v (rp₁ π) yP
  have hq1 : q.1.1 = a := Subtype.ext ((pbPtHomeo_fst v (rp₁ π) yP).trans ha.symm)
  have hq2 : (q.1.2).1 = y ≫ pullback.snd _ _ := pbPtHomeo_snd v (rp₁ π) yP
  have ha'Q : a' = (pbPtHomeo v (rp₂ π) (ptFunctor.map θ.hom yP)).1.1 := by
    apply Subtype.ext
    rw [pbPtHomeo_fst, ha']
    rfl
  have key := canTop_fst π f v α hα q
  rw [← h2, ← ha'Q, hq1] at key
  refine ⟨congrArg (fun z => z.1) key, ?_⟩
  have := congrArg (fun z => (z.2 : Pt X.hom).1) key
  simp only at this
  rw [this, ptMap_val, hq2]
  simp [rp₂, Category.assoc]

end glue

/-- `tr` followed by the first projection. -/
lemma tr_left_fst {Xs Zs : Scheme.{0}} {p : Xs ⟶ Zs} (W : Over Xs)
    (θ' : (pb (p₁ p)).obj W ⟶ (pb (p₂ p)).obj W) {Y : Scheme.{0}} (q : Y ⟶ R p) (a b : Y ⟶ Xs)
    (ha : q ≫ p₁ p = a) (hb : q ≫ p₂ p = b) :
    (tr W θ' q a b ha hb).left ≫ pullback.fst W.hom b =
      pullback.lift (pullback.fst W.hom a) (pullback.snd W.hom a ≫ q)
        (by rw [pullback.condition, Category.assoc, ha]) ≫ θ'.left ≫ pullback.fst W.hom (p₂ p) := by
  set L : pullback W.hom a ⟶ pullback W.hom (p₁ p) :=
    pullback.lift (pullback.fst W.hom a) (pullback.snd W.hom a ≫ q)
      (by rw [pullback.condition, Category.assoc, ha])
  set c₁ := cmp q (p₁ p) a ha W
  set c₂ := cmp q (p₂ p) b hb W
  have hHL : c₁.hom.left ≫ L = pullback.fst _ _ := by
    apply pullback.hom_ext
    · simp only [L, Category.assoc, pullback.lift_fst]
      exact cmp_hom_left_fst q (p₁ p) a ha W
    · simp only [L, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, cmp_hom_left_snd]
      exact pullback.condition.symm
  have hinv : c₁.inv.left ≫ pullback.fst _ _ = L := by
    calc c₁.inv.left ≫ pullback.fst _ _ = c₁.inv.left ≫ c₁.hom.left ≫ L := by rw [hHL]
      _ = L := by rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
  have h2 : c₂.hom.left ≫ pullback.fst W.hom b = pullback.fst _ _ ≫ pullback.fst _ _ :=
    cmp_hom_left_fst q (p₂ p) b hb W
  change (c₁.inv ≫ (pb q).map θ' ≫ c₂.hom).left ≫ pullback.fst W.hom b = L ≫ θ'.left ≫ pullback.fst _ _
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, h2]
  have h3 : ((pb q).map θ').left ≫ pullback.fst ((pb (p₂ p)).obj W).hom q =
      pullback.fst ((pb (p₁ p)).obj W).hom q ≫ θ'.left := by
    simp [pb]
  rw [← Category.assoc ((pb q).map θ').left, h3, ← hinv]
  simp only [Category.assoc]

lemma tr_left_snd {Xs Zs : Scheme.{0}} {p : Xs ⟶ Zs} (W : Over Xs)
    (θ' : (pb (p₁ p)).obj W ⟶ (pb (p₂ p)).obj W) {Y : Scheme.{0}} (q : Y ⟶ R p) (a b : Y ⟶ Xs)
    (ha : q ≫ p₁ p = a) (hb : q ≫ p₂ p = b) :
    (tr W θ' q a b ha hb).left ≫ pullback.snd W.hom b = pullback.snd W.hom a :=
  Over.w (tr W θ' q a b ha hb)

section datum

variable {Z X V : Over SpecC} (π : X ⟶ Z) {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)
  (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)
  [IsFinite v.left] [Etale v.left]

/-- `V` as a finite étale object over `X`. -/
def VFE : FiniteEtaleOver X.left := ⟨Over.mk v.left, ⟨inferInstanceAs (IsFinite v.left),
  inferInstanceAs (Etale v.left)⟩⟩

variable (θ : pbOver v (rp₁ π) ≅ pbOver v (rp₂ π)) (hθ1 : θ.hom ≫ pbProj v (rp₂ π) = pbProj v (rp₁ π))
  (hθ2 : ∀ y, ptFunctor.map θ.hom y = canPt π f v α hα y)

/-- The gluing isomorphism in the descent-data formalism. -/
def θD : (pb (p₁ π.left)).obj (VFE v).obj ≅ (pb (p₂ π.left)).obj (VFE v).obj :=
  Over.isoMk ((Over.forget SpecC).mapIso θ) (by
    have := congrArg Over.Hom.left hθ1
    exact this)

lemma θD_hom_left : (θD π v θ hθ1).hom.left = θ.hom.left := rfl

/-- A `V`-point from a raw point of `pullback v b`. -/
lemma vpt_ok {Y : Scheme.{0}} (b : Y ⟶ X.left) (P : SpecC ⟶ pullback v.left b)
    (hP : P ≫ pullback.snd _ _ ≫ b ≫ X.hom = 𝟙 _) : (P ≫ pullback.fst _ _) ≫ V.hom = 𝟙 _ := by
  rw [← Over.w v, Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
    Category.assoc]
  exact hP

include hα in
/-- **Raw points of `pullback v b` are determined by their `E`-component and base point.** -/
lemma pt_eq_of_alpha {Y : Scheme.{0}} (b : Y ⟶ X.left) (P P' : SpecC ⟶ pullback v.left b)
    (hP : P ≫ pullback.snd _ _ ≫ b ≫ X.hom = 𝟙 _) (hsnd : P ≫ pullback.snd _ _ = P' ≫ pullback.snd _ _)
    (hE : (α ⟨P ≫ pullback.fst _ _, vpt_ok v b P hP⟩).1.1 =
      (α ⟨P' ≫ pullback.fst _ _, vpt_ok v b P' (by rw [← Category.assoc, ← hsnd, Category.assoc]; exact hP)⟩).1.1) :
    P = P' := by
  have hP' : P' ≫ pullback.snd _ _ ≫ b ≫ X.hom = 𝟙 _ := by
    rw [← Category.assoc, ← hsnd, Category.assoc]; exact hP
  apply pullback.hom_ext _ hsnd
  have hX : ∀ (Q : SpecC ⟶ pullback v.left b) (hQ : Q ≫ pullback.snd _ _ ≫ b ≫ X.hom = 𝟙 _),
      ((α ⟨Q ≫ pullback.fst _ _, vpt_ok v b Q hQ⟩).1.2).1 = Q ≫ pullback.snd _ _ ≫ b := by
    intro Q hQ
    rw [hα, ptMap_val]
    change (Q ≫ pullback.fst _ _) ≫ v.left = _
    rw [Category.assoc, pullback.condition]
  have hαeq : α ⟨P ≫ pullback.fst _ _, vpt_ok v b P hP⟩ = α ⟨P' ≫ pullback.fst _ _, vpt_ok v b P' hP'⟩ := by
    apply Subtype.ext
    refine Prod.ext hE (Subtype.ext ?_)
    rw [hX P hP, hX P' hP', ← Category.assoc, hsnd, Category.assoc]
  exact congrArg Subtype.val (α.injective hαeq)

include hθ2 in
/-- **`tr` on raw points**: it preserves the `E`-component and moves the base point to `b`. -/
lemma tr_pt {Y : Scheme.{0}} (q : Y ⟶ R π.left) (a b : Y ⟶ X.left) (ha : q ≫ p₁ π.left = a)
    (hb : q ≫ p₂ π.left = b) (P : SpecC ⟶ pullback v.left a)
    (hP : P ≫ pullback.snd _ _ ≫ a ≫ X.hom = 𝟙 _) (c c' : Pt V.hom) (hc : c.1 = P ≫ pullback.fst _ _)
    (hc' : c'.1 = (P ≫ (tr (VFE v).obj (θD π v θ hθ1).hom q a b ha hb).left) ≫ pullback.fst _ _) :
    (α c').1.1 = (α c).1.1 ∧ ((α c').1.2).1 = P ≫ pullback.snd _ _ ≫ b := by
  rw [Category.assoc] at hc'
  have htr := tr_left_fst (VFE v).obj (θD π v θ hθ1).hom q a b ha hb
  change c'.1 = P ≫ (tr (VFE v).obj (θD π v θ hθ1).hom q a b ha hb).left ≫
    pullback.fst (VFE v).obj.hom b at hc'
  rw [htr] at hc'
  set y : SpecC ⟶ pullback v.left (pullback.fst π.left π.left) :=
    P ≫ pullback.lift (pullback.fst v.left a) (pullback.snd v.left a ≫ q)
      (by rw [pullback.condition, Category.assoc, ha])
  have hy1 : y ≫ pullback.fst _ _ = P ≫ pullback.fst _ _ := by simp [y]
  have hy2 : y ≫ pullback.snd _ _ = P ≫ pullback.snd _ _ ≫ q := by simp [y]
  have hy : y ≫ pullback.snd _ _ ≫ pullback.fst π.left π.left ≫ X.hom = 𝟙 _ := by
    rw [← Category.assoc, hy2, Category.assoc, Category.assoc, ← Category.assoc q, ha]
    exact hP
  obtain ⟨h1, h2⟩ := theta_pt π f v α hα θ hθ2 y hy c c' (hc.trans hy1.symm)
    (by rw [hc', ← Category.assoc, θD_hom_left]; rfl)
  refine ⟨h1, ?_⟩
  rw [h2, ← Category.assoc, hy2, Category.assoc, Category.assoc]
  congr 2

end datum

section datum2

variable {Z X V : Over SpecC} (π : X ⟶ Z) {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)
  (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)
  [IsFinite v.left] [Etale v.left]
  (θ : pbOver v (rp₁ π) ≅ pbOver v (rp₂ π)) (hθ1 : θ.hom ≫ pbProj v (rp₂ π) = pbProj v (rp₁ π))
  (hθ2 : ∀ y, ptFunctor.map θ.hom y = canPt π f v α hα y)
  [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left]

include π in
omit [IsAffine Z.left] in
lemma lft_X : LocallyOfFiniteType X.hom := by rw [← Over.w π]; infer_instance

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma r₁_X : r₁ π.left ≫ X.hom = r₂ π.left ≫ X.hom := by
  simp only [r₁, r₂, Category.assoc, ← Over.w π]
  rw [← Category.assoc (p₁ π.left), pullback.condition, Category.assoc]

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma r₃_X : r₃ π.left ≫ X.hom = r₂ π.left ≫ X.hom := by
  rw [← q₂₃_p₁]
  simp only [r₃, Category.assoc, ← Over.w π]
  rw [← Category.assoc (p₂ π.left), ← pullback.condition, Category.assoc]

include hα hθ2 in
lemma glue_diag : tr (VFE v).obj (θD π v θ hθ1).hom (Δ π.left) (𝟙 X.left) (𝟙 X.left) (by simp) (by simp) =
    𝟙 _ := by
  have := lft_X π
  ext1
  change _ = 𝟙 (pullback v.left (𝟙 X.left))
  refine eq_of_comp_point_eq (pullback.snd v.left (𝟙 X.left) ≫ X.hom) (pullback.snd v.left (𝟙 X.left))
    ((tr_left_snd _ _ _ _ _ _ _).trans (Category.id_comp _).symm) fun P hP => ?_
  rw [Category.comp_id]
  have hP' : P ≫ pullback.snd _ _ ≫ 𝟙 X.left ≫ X.hom = 𝟙 _ := by simpa using hP
  have hP2 : (P ≫ (tr (VFE v).obj (θD π v θ hθ1).hom (Δ π.left) (𝟙 X.left) (𝟙 X.left) (by simp)
      (by simp)).left) ≫ pullback.snd _ _ ≫ 𝟙 X.left ≫ X.hom = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc _ (pullback.snd _ _), tr_left_snd]; exact hP'
  refine pt_eq_of_alpha π f v α hα (𝟙 X.left) _ P hP2 ?_ ?_
  · exact (Category.assoc _ _ _).trans (congrArg (P ≫ ·) (tr_left_snd _ _ _ _ _ _ _))
  · exact (tr_pt π f v α hα θ hθ1 hθ2 (Δ π.left) (𝟙 X.left) (𝟙 X.left) (by simp) (by simp) P hP'
      ⟨P ≫ pullback.fst _ _, vpt_ok v _ P hP'⟩ ⟨_, vpt_ok v _ _ hP2⟩ rfl rfl).1

include hα hθ2 in
lemma glue_cocycle :
    tr (VFE v).obj (θD π v θ hθ1).hom (q₁₂ π.left) (r₁ π.left) (r₂ π.left) rfl rfl ≫
        tr (VFE v).obj (θD π v θ hθ1).hom (q₂₃ π.left) (r₂ π.left) (r₃ π.left) (q₂₃_p₁ π.left) rfl =
      tr (VFE v).obj (θD π v θ hθ1).hom (q₁₃ π.left) (r₁ π.left) (r₃ π.left) (q₁₃_p₁ π.left)
        (q₁₃_p₂ π.left) := by
  have := lft_X π
  set t₁₂ := tr (VFE v).obj (θD π v θ hθ1).hom (q₁₂ π.left) (r₁ π.left) (r₂ π.left) rfl rfl
  set t₂₃ := tr (VFE v).obj (θD π v θ hθ1).hom (q₂₃ π.left) (r₂ π.left) (r₃ π.left) (q₂₃_p₁ π.left) rfl
  set t₁₃ := tr (VFE v).obj (θD π v θ hθ1).hom (q₁₃ π.left) (r₁ π.left) (r₃ π.left) (q₁₃_p₁ π.left)
    (q₁₃_p₂ π.left)
  have k12 : t₁₂.left ≫ pullback.snd v.left (r₂ π.left) = pullback.snd v.left (r₁ π.left) :=
    tr_left_snd _ _ _ _ _ _ _
  have k23 : t₂₃.left ≫ pullback.snd v.left (r₃ π.left) = pullback.snd v.left (r₂ π.left) :=
    tr_left_snd _ _ _ _ _ _ _
  have k13 : t₁₃.left ≫ pullback.snd v.left (r₃ π.left) = pullback.snd v.left (r₁ π.left) :=
    tr_left_snd _ _ _ _ _ _ _
  ext1
  rw [Over.comp_left]
  refine eq_of_comp_point_eq (pullback.snd v.left (r₁ π.left) ≫ r₁ π.left ≫ X.hom)
    (pullback.snd v.left (r₃ π.left)) ?_ fun P hP => ?_
  · rw [Category.assoc, k23, k12, k13]
  · have hP1 : P ≫ pullback.snd _ _ ≫ r₁ π.left ≫ X.hom = 𝟙 _ := hP
    have hs12 : (P ≫ t₁₂.left) ≫ pullback.snd v.left (r₂ π.left) = P ≫ pullback.snd v.left (r₁ π.left) := by
      rw [Category.assoc, k12]
    have hP2 : (P ≫ t₁₂.left) ≫ pullback.snd v.left (r₂ π.left) ≫ r₂ π.left ≫ X.hom = 𝟙 _ := by
      rw [← Category.assoc _ (pullback.snd v.left (r₂ π.left)), hs12, Category.assoc, ← r₁_X]; exact hP1
    have hs : ((P ≫ t₁₂.left) ≫ t₂₃.left) ≫ pullback.snd v.left (r₃ π.left) =
        P ≫ pullback.snd v.left (r₁ π.left) := by
      rw [Category.assoc, k23]; exact hs12
    have hP3 : ((P ≫ t₁₂.left) ≫ t₂₃.left) ≫ pullback.snd v.left (r₃ π.left) ≫ r₃ π.left ≫ X.hom = 𝟙 _ := by
      rw [← Category.assoc _ (pullback.snd v.left (r₃ π.left)), hs, Category.assoc, r₃_X, ← r₁_X]; exact hP1
    have hs13 : (P ≫ t₁₃.left) ≫ pullback.snd v.left (r₃ π.left) = P ≫ pullback.snd v.left (r₁ π.left) := by
      rw [Category.assoc, k13]
    have hP4 : (P ≫ t₁₃.left) ≫ pullback.snd v.left (r₃ π.left) ≫ r₃ π.left ≫ X.hom = 𝟙 _ := by
      rw [← Category.assoc _ (pullback.snd v.left (r₃ π.left)), hs13, Category.assoc, r₃_X, ← r₁_X]; exact hP1
    rw [← Category.assoc]
    refine pt_eq_of_alpha π f v α hα (r₃ π.left) _ _ hP3 (hs.trans hs13.symm) ?_
    · have e1 := (tr_pt π f v α hα θ hθ1 hθ2 (q₂₃ π.left) (r₂ π.left) (r₃ π.left) (q₂₃_p₁ π.left) rfl
        (P ≫ t₁₂.left) hP2 ⟨_, vpt_ok v _ _ hP2⟩ ⟨_, vpt_ok v _ _ hP3⟩ rfl rfl).1
      have e2 := (tr_pt π f v α hα θ hθ1 hθ2 (q₁₂ π.left) (r₁ π.left) (r₂ π.left) rfl rfl
        P hP1 ⟨_, vpt_ok v _ _ hP1⟩ ⟨_, vpt_ok v _ _ hP2⟩ rfl rfl).1
      have e3 := (tr_pt π f v α hα θ hθ1 hθ2 (q₁₃ π.left) (r₁ π.left) (r₃ π.left) (q₁₃_p₁ π.left)
        (q₁₃_p₂ π.left) P hP1 ⟨_, vpt_ok v _ _ hP1⟩ ⟨_, vpt_ok v _ _ hP4⟩ rfl rfl).1
      exact e1.trans (e2.trans e3.symm)

/-- **The descent datum of the algebraized pulled-back covering.** -/
def glueDatum : Datum π.left where
  V := VFE v
  θ := θD π v θ hθ1
  diag := glue_diag π f v α hα θ hθ1 hθ2
  cocycle := glue_cocycle π f v α hα θ hθ1 hθ2

end datum2

/-- The inverse of `cmp` followed by the first projection. -/
lemma cmp_inv_left_fst {Ws Xs Ys : Scheme.{0}} (g : Ws ⟶ Xs) (f : Xs ⟶ Ys) (h : Ws ⟶ Ys) (hgf : g ≫ f = h)
    (W : Over Ys) :
    (cmp g f h hgf W).inv.left ≫ pullback.fst _ _ =
      pullback.lift (pullback.fst W.hom h) (pullback.snd W.hom h ≫ g)
        (by rw [pullback.condition, Category.assoc, hgf]) := by
  exact pullback.lift_fst _ _ _

/-- Raw points of `W ×_Z X` from compatible points. -/
lemma pbPtHomeo_symm_val {W X Z : Over SpecC} (g : W ⟶ Z) (π : X ⟶ Z) (q : PbSet g π) :
    ((pbPtHomeo g π).symm q).1 = pullback.lift q.1.1.1 q.1.2.1 (by
      have := congrArg Subtype.val q.2
      simpa [ptMap_val] using this) := by
  set y := (pbPtHomeo g π).symm q
  have h := (pbPtHomeo g π).apply_symm_apply q
  apply pullback.hom_ext
  · rw [pullback.lift_fst, ← pbPtHomeo_fst, h]
  · rw [pullback.lift_snd, ← pbPtHomeo_snd, h]

section assemble

variable {Z X V : Over SpecC} (π : X ⟶ Z) {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)
  (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)
  [IsFinite v.left] [Etale v.left]
  (θ : pbOver v (rp₁ π) ≅ pbOver v (rp₂ π)) (hθ1 : θ.hom ≫ pbProj v (rp₂ π) = pbProj v (rp₁ π))
  (hθ2 : ∀ y, ptFunctor.map θ.hom y = canPt π f v α hα y)
  [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left]
  (U : FiniteEtaleOver Z.left)
  (c : (finiteEtaleToDescent π.left).obj U ≅ glueDatum π f v α hα θ hθ1 hθ2)

/-- The descended scheme over `ℂ`. -/
abbrev Wd : Over SpecC := Over.mk (U.obj.hom ≫ Z.hom)

/-- Its structure map to `Z`. -/
def gd : Wd U ⟶ Z := Over.homMk U.obj.hom rfl

lemma gd_left : (gd U).left = U.obj.hom := rfl

include hθ2 in
lemma cw : c.hom.f.hom.left ≫ v.left = pullback.snd U.obj.hom π.left := Over.w c.hom.f.hom

/-- `W ×_Z X ≅ V`. -/
def ψd : pbOver (gd U) π ≅ V :=
  Over.isoMk
    { hom := c.hom.f.hom.left
      inv := c.inv.f.hom.left
      hom_inv_id := by
        rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, ← Datum.comp_f, c.hom_inv_id]
        rfl
      inv_hom_id := by
        rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, ← Datum.comp_f, c.inv_hom_id]
        rfl } (by
    change c.hom.f.hom.left ≫ V.hom = pullback.snd U.obj.hom π.left ≫ X.hom
    rw [← Over.w v, ← Category.assoc]
    exact congrArg (· ≫ X.hom) (cw π f v α hα θ hθ1 hθ2 U c))

lemma ψd_hom_left : (ψd π f v α hα θ hθ1 hθ2 U c).hom.left = c.hom.f.hom.left := rfl

lemma ψd_hom : (ψd π f v α hα θ hθ1 hθ2 U c).hom ≫ v = pbProj (gd U) π := by
  ext1
  exact cw π f v α hα θ hθ1 hθ2 U c

/-- The `θ`-compatibility of `c`, on schemes. -/
lemma c_comm_left :
    ((pb (p₁ π.left)).map c.hom.f.hom).left ≫ θ.hom.left =
      (canIso π.left U.obj).hom.left ≫ ((pb (p₂ π.left)).map c.hom.f.hom).left := by
  have h := c.hom.comm
  exact congrArg Over.Hom.left h

lemma pbmap_fst₁ :
    ((pb (p₁ π.left)).map c.hom.f.hom).left ≫ pullback.fst v.left (pullback.fst π.left π.left) =
      pullback.fst (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) ≫ c.hom.f.hom.left :=
  pullback.lift_fst _ _ _

lemma pbmap_snd₁ :
    ((pb (p₁ π.left)).map c.hom.f.hom).left ≫ pullback.snd v.left (pullback.fst π.left π.left) =
      pullback.snd (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) :=
  pullback.lift_snd _ _ _

lemma pbmap_fst₂ :
    ((pb (p₂ π.left)).map c.hom.f.hom).left ≫ pullback.fst v.left (pullback.snd π.left π.left) =
      pullback.fst (pullback.snd U.obj.hom π.left) (pullback.snd π.left π.left) ≫ c.hom.f.hom.left :=
  pullback.lift_fst _ _ _

omit [IsFinite v.left] [Etale v.left] [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma canIso_fst :
    (canIso π.left U.obj).hom.left ≫ pullback.fst (pullback.snd U.obj.hom π.left) (pullback.snd π.left π.left) =
      pullback.lift (pullback.fst (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) ≫
        pullback.fst U.obj.hom π.left)
        (pullback.snd (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) ≫ pullback.snd π.left π.left)
        (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
            Category.assoc, pullback.condition]) := by
  have hc2 : (cmp (p₂ π.left) π.left (p₁ π.left ≫ π.left) pullback.condition.symm U.obj).inv.left ≫
      pullback.fst (pullback.snd U.obj.hom π.left) (pullback.snd π.left π.left) =
      pullback.lift (pullback.fst U.obj.hom (p₁ π.left ≫ π.left))
        (pullback.snd U.obj.hom (p₁ π.left ≫ π.left) ≫ pullback.snd π.left π.left)
        (by rw [pullback.condition, Category.assoc, pullback.condition]) :=
    cmp_inv_left_fst _ _ _ _ _
  have hc1f : (cmp (p₁ π.left) π.left (p₁ π.left ≫ π.left) rfl U.obj).hom.left ≫
      pullback.fst U.obj.hom (p₁ π.left ≫ π.left) =
      pullback.fst (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) ≫
        pullback.fst U.obj.hom π.left := cmp_hom_left_fst _ _ _ _ _
  have hc1s : (cmp (p₁ π.left) π.left (p₁ π.left ≫ π.left) rfl U.obj).hom.left ≫
      pullback.snd U.obj.hom (p₁ π.left ≫ π.left) =
      pullback.snd (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) := cmp_hom_left_snd _ _ _ _ _
  change ((cmp (p₁ π.left) π.left (p₁ π.left ≫ π.left) rfl U.obj).hom.left ≫
    (cmp (p₂ π.left) π.left (p₁ π.left ≫ π.left) pullback.condition.symm U.obj).inv.left) ≫ _ = _
  rw [Category.assoc, hc2]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hc1f]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hc1s]

omit [IsFinite v.left] [Etale v.left] [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma canTop_apply' (q : PbSet v (rp₁ π)) :
    canTop π f v α hα q = canFun π f v α hα (rp₁ π) (rp₂ π) (pr_comm π) q := rfl

omit [IsFinite v.left] [Etale v.left] [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] in
lemma ψR_snd' {W : Over SpecC} (g : W ⟶ Z) (ψ : pbOver g π ≅ V) (hψ : ψ.hom ≫ v = pbProj g π)
    (p : RR π ⟶ X) (w : ptFunctor.obj W) (r : ptFunctor.obj (RR π))
    (h : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map p r)) :
    (ψR π v g ψ hψ p w r h).1.2 = r := rfl

lemma ψpt_val' {W : Over SpecC} (g : W ⟶ Z) (ψ : pbOver g π ≅ V) (q : PbSet g π) :
    (ψpt π g ψ q).1 = ((pbPtHomeo g π).symm q).1 ≫ ψ.hom.left := rfl

include hθ2 in
/-- **The point-level compatibility** (`hcompat` of `riemannExistence_of_descended`). -/
theorem compat_of_descent (w : ptFunctor.obj (Wd U)) (r : ptFunctor.obj (RR π))
    (h₁ : ptFunctor.map (gd U) w = ptFunctor.map π (ptFunctor.map (rp₁ π) r))
    (h₂ : ptFunctor.map (gd U) w = ptFunctor.map π (ptFunctor.map (rp₂ π) r)) :
    canTop π f v α hα (ψR π v (gd U) (ψd π f v α hα θ hθ1 hθ2 U c) (ψd_hom π f v α hα θ hθ1 hθ2 U c)
      (rp₁ π) w r h₁) =
      ψR π v (gd U) (ψd π f v α hα θ hθ1 hθ2 U c) (ψd_hom π f v α hα θ hθ1 hθ2 U c) (rp₂ π) w r h₂ := by
  rw [canTop_apply', canFun_eq_iff π f v α hα (rp₁ π) (rp₂ π) (pr_comm π) _ _
    ((ψR_snd' π v _ _ _ (rp₂ π) w r h₂).trans (ψR_snd' π v _ _ _ (rp₁ π) w r h₁).symm)]
  set ψ := ψd π f v α hα θ hθ1 hθ2 U c
  have hg1 : w.1 ≫ U.obj.hom = (r.1 ≫ pullback.fst π.left π.left) ≫ π.left := by
    have := congrArg Subtype.val h₁
    simpa [ptMap_val, gd, rp₁] using this
  set x₁ : SpecC ⟶ pullback U.obj.hom π.left := pullback.lift w.1 (r.1 ≫ pullback.fst π.left π.left) hg1
  set Q : SpecC ⟶ pullback (pullback.snd U.obj.hom π.left) (pullback.fst π.left π.left) :=
    pullback.lift x₁ r.1 (by simp [x₁])
  have hQ1 : Q ≫ pullback.fst _ _ = x₁ := pullback.lift_fst _ _ _
  have hQ2 : Q ≫ pullback.snd _ _ = r.1 := pullback.lift_snd _ _ _
  set y : SpecC ⟶ pullback v.left (pullback.fst π.left π.left) := Q ≫ ((pb (p₁ π.left)).map c.hom.f.hom).left
  have hy1 : y ≫ pullback.fst v.left (pullback.fst π.left π.left) = x₁ ≫ c.hom.f.hom.left := by
    rw [Category.assoc, pbmap_fst₁, ← Category.assoc, hQ1]
  have hy2 : y ≫ pullback.snd v.left (pullback.fst π.left π.left) = r.1 := by
    rw [Category.assoc, pbmap_snd₁, hQ2]
  have hr : r.1 ≫ pullback.fst π.left π.left ≫ X.hom = 𝟙 _ := by
    have := r.2
    change r.1 ≫ (pullback.fst π.left π.left ≫ π.left) ≫ Z.hom = 𝟙 _ at this
    rw [Category.assoc, Over.w π] at this
    exact this
  have hyv : y ≫ pullback.snd v.left (pullback.fst π.left π.left) ≫ pullback.fst π.left π.left ≫ X.hom =
      𝟙 _ := by
    rw [← Category.assoc, hy2]; exact hr
  have hθs : θ.hom.left ≫ pullback.snd v.left (pullback.snd π.left π.left) =
      pullback.snd v.left (pullback.fst π.left π.left) := congrArg Over.Hom.left hθ1
  have hr2 : r.1 ≫ pullback.snd π.left π.left ≫ X.hom = 𝟙 _ := by
    have h := r.2
    change r.1 ≫ (pullback.fst π.left π.left ≫ π.left) ≫ Z.hom = 𝟙 _ at h
    rw [pullback.condition, Category.assoc, Over.w π] at h
    exact h
  have hyθ : (y ≫ θ.hom.left) ≫ pullback.snd v.left (pullback.snd π.left π.left) ≫
      pullback.snd π.left π.left ≫ X.hom = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc θ.hom.left, hθs, ← Category.assoc, hy2]; exact hr2
  -- the two `V`-points
  have hψ1 : (ψpt π (gd U) ψ ⟨(w, ptFunctor.map (rp₁ π) r), h₁⟩).1 = x₁ ≫ c.hom.f.hom.left := by
    rw [ψpt_val', pbPtHomeo_symm_val]
    rfl
  have hψ2 : (ψpt π (gd U) ψ ⟨(w, ptFunctor.map (rp₂ π) r), h₂⟩).1 =
      (y ≫ θ.hom.left) ≫ pullback.fst v.left (pullback.snd π.left π.left) := by
    rw [ψpt_val', pbPtHomeo_symm_val]
    symm
    calc (y ≫ θ.hom.left) ≫ pullback.fst v.left (pullback.snd π.left π.left)
        = Q ≫ (((pb (p₁ π.left)).map c.hom.f.hom).left ≫ θ.hom.left) ≫
            pullback.fst v.left (pullback.snd π.left π.left) := by simp only [y, Category.assoc]
      _ = Q ≫ ((canIso π.left U.obj).hom.left ≫ ((pb (p₂ π.left)).map c.hom.f.hom).left) ≫
            pullback.fst v.left (pullback.snd π.left π.left) := by rw [c_comm_left]
      _ = (Q ≫ (canIso π.left U.obj).hom.left ≫
            pullback.fst (pullback.snd U.obj.hom π.left) (pullback.snd π.left π.left)) ≫
            c.hom.f.hom.left := by
          rw [Category.assoc, pbmap_fst₂]; simp only [Category.assoc]
      _ = _ := by
          congr 1
          rw [canIso_fst]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hQ1]
            exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
          · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hQ2]
            exact (pullback.lift_snd _ _ _).symm
  obtain ⟨hE1, -⟩ := theta_pt π f v α hα θ hθ2 y hyv
    (ψpt π (gd U) ψ ⟨(w, ptFunctor.map (rp₁ π) r), h₁⟩)
    (ψpt π (gd U) ψ ⟨(w, ptFunctor.map (rp₂ π) r), h₂⟩) (hψ1.trans hy1.symm) hψ2
  exact hE1

end assemble

/-- **Riemann existence descends along finite surjections** of affine finite-type complex schemes.
The proof uses effective finite-surjective descent (`descObj`, `descCounit`) and the analytic gluing
`riemannExistence_of_descended`. -/
theorem riemannExistenceAffine_of_finiteSurjective {Z X : Over SpecC} [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] (π : X ⟶ Z) [IsFinite π.left] [Surjective π.left]
    (hX : RiemannExistenceAffine X) : RiemannExistenceAffine Z := by
  intro E f hcov hsurj hfin
  let fE : E → Pt Z.hom := f
  let E' : TopCat.{0} := TopCat.of (EX π fE)
  let f' : E' ⟶ ptFunctor.obj X := TopCat.ofHom ⟨fun q => q.1.2,
    continuous_snd.comp continuous_subtype_val⟩
  have hcov' : IsCoveringMap f' :=
    IsCoveringMap.pullbackSnd (f := fE) (g := ptFunctor.map π) hcov (ptFunctor.map π).hom.continuous
  have hsurj' : Function.Surjective f' := fun x => by
    obtain ⟨e, he⟩ := hsurj (ptFunctor.map π x)
    exact ⟨⟨(e, x), he⟩, rfl⟩
  have hfin' : ∀ x, (f' ⁻¹' {x}).Finite := fun x =>
    finite_fibre_pullbackSnd (f := fE) (g := ptFunctor.map π) hfin x
  obtain ⟨V, v, hvfin, hvet, -, e, he⟩ := hX E' f' hcov' hsurj' hfin'
  let α : Pt V.hom ≃ₜ EX π fE := e
  have hα : ∀ a, (α a).1.2 = ptFunctor.map v a := he
  obtain ⟨θ, ⟨hθ1, hθ2⟩, -⟩ := existsUnique_glueIso π fE v α hα
  have : IsFinite (gd (descObj π.left (glueDatum π fE v α hα θ hθ1 hθ2))).left :=
    (descObj π.left (glueDatum π fE v α hα θ hθ1 hθ2)).property.1
  have : Etale (gd (descObj π.left (glueDatum π fE v α hα θ hθ1 hθ2))).left :=
    (descObj π.left (glueDatum π fE v α hα θ hθ1 hθ2)).property.2
  exact riemannExistence_of_descended π fE v α hα (gd _) (ψd π fE v α hα θ hθ1 hθ2 _ (descCounit π.left _))
    (ψd_hom π fE v α hα θ hθ1 hθ2 _ _) hcov hsurj
    (compat_of_descent π fE v α hα θ hθ1 hθ2 _ (descCounit π.left _))

end Artin

end StableAdams.EtaleHomotopyType
