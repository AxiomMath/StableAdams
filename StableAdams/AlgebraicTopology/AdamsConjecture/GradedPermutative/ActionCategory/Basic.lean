module

public import StableAdams.AlgebraicGeometry.Limits.SigmaPullback
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-rank internal action category
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (s : SimplexCategoryᵒᵖ)

/-- The objects in rank `n`. -/
abbrev Xs (n : ℕ) : Over B := (P.X n).obj s

/-- The arrows in rank `n`. -/
noncomputable abbrev Ms (n : ℕ) : Over B := P.Xs s n ⊗ P.G n

/-- The total object scheme `O = ∐ₙ Xⁿ_s`. -/
noncomputable abbrev TO : Scheme.{0} := ∐ fun n => (P.Xs s n).left

/-- The total arrow scheme `M = ∐ₙ Xⁿ_s ×_B Gₙ`. -/
noncomputable abbrev TM : Scheme.{0} := ∐ fun n => (P.Ms s n).left

/-- The coproduct inclusion of rank `n` objects. -/
noncomputable abbrev ιO (n : ℕ) : (P.Xs s n).left ⟶ P.TO s := Sigma.ι (fun n => (P.Xs s n).left) n

/-- The coproduct inclusion of rank `n` arrows. -/
noncomputable abbrev ιM (n : ℕ) : (P.Ms s n).left ⟶ P.TM s := Sigma.ι (fun n => (P.Ms s n).left) n

/-- The structure map of `O`. -/
noncomputable abbrev pO : P.TO s ⟶ B := Sigma.desc fun n => (P.Xs s n).hom

/-- The structure map of `M`. -/
noncomputable abbrev pM : P.TM s ⟶ B := Sigma.desc fun n => (P.Ms s n).hom

/-- Source. -/
noncomputable def srcT : P.TM s ⟶ P.TO s := Limits.Sigma.map fun n => (fst (P.Xs s n) (P.G n)).left

/-- Target. -/
noncomputable def tgtT : P.TM s ⟶ P.TO s := Limits.Sigma.map fun n => (P.act n s).act.left

/-- Identities. -/
noncomputable def identT : P.TO s ⟶ P.TM s :=
  Limits.Sigma.map fun n => (lift (𝟙 (P.Xs s n)) 1 : P.Xs s n ⟶ P.Ms s n).left

@[reassoc] lemma ι_srcT (n : ℕ) : P.ιM s n ≫ P.srcT s = (fst (P.Xs s n) (P.G n)).left ≫ P.ιO s n :=
  Sigma.ι_map _ _

@[reassoc] lemma ι_tgtT (n : ℕ) : P.ιM s n ≫ P.tgtT s = (P.act n s).act.left ≫ P.ιO s n :=
  Sigma.ι_map _ _

@[reassoc] lemma ι_identT (n : ℕ) : P.ιO s n ≫ P.identT s =
    (lift (𝟙 (P.Xs s n)) 1 : P.Xs s n ⟶ P.Ms s n).left ≫ P.ιM s n :=
  Sigma.ι_map _ _

@[reassoc] lemma ι_pO (n : ℕ) : P.ιO s n ≫ P.pO s = (P.Xs s n).hom := Sigma.ι_desc _ _

@[reassoc] lemma ι_pM (n : ℕ) : P.ιM s n ≫ P.pM s = (P.Ms s n).hom := Sigma.ι_desc _ _

lemma srcT_pO : P.srcT s ≫ P.pO s = P.pM s := by
  ext n; rw [ι_srcT_assoc, ι_pO, ι_pM]; exact Over.w (fst (P.Xs s n) (P.G n))

lemma tgtT_pO : P.tgtT s ≫ P.pO s = P.pM s := by
  ext n; rw [ι_tgtT_assoc, ι_pO, ι_pM]; exact Over.w (P.act n s).act

lemma identT_pM : P.identT s ≫ P.pM s = P.pO s := by
  ext n; rw [ι_identT_assoc, ι_pM, ι_pO]; exact Over.w _

/-- Identities have source and target the
object. -/
theorem identT_srcT : P.identT s ≫ P.srcT s = 𝟙 _ := by
  ext n
  rw [ι_identT_assoc, ι_srcT, ← Category.assoc, ← Over.comp_left, lift_fst, Over.id_left,
    Category.id_comp, Category.comp_id]

theorem identT_tgtT : P.identT s ≫ P.tgtT s = 𝟙 _ := by
  ext n
  rw [ι_identT_assoc, ι_tgtT, ← Category.assoc, ← Over.comp_left, (P.act n s).act_one, Over.id_left,
    Category.id_comp, Category.comp_id]

section comp

variable (n : ℕ)

/-- The rank-`n` composable pairs, as a scheme. -/
noncomputable abbrev CL : Scheme.{0} :=
  pullback (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left

lemma CL_w : pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom =
    pullback.fst (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom := by
  have h1 := Over.w (fst (P.Xs s n) (P.G n))
  have h2 := Over.w (P.act n s).act
  calc pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom
      = pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫
          (fst (P.Xs s n) (P.G n)).left ≫ (P.Xs s n).hom := by rw [h1]
    _ = pullback.fst (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫
          (P.act n s).act.left ≫ (P.Xs s n).hom := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
    _ = _ := by rw [h2]

/-- The rank-`n` composable pairs as a scheme over `B`. -/
noncomputable abbrev Cn : Over B :=
  Over.mk (pullback.fst (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom)

/-- The first arrow of a composable pair. -/
noncomputable def a1 : P.Cn s n ⟶ P.Ms s n := Over.homMk (pullback.fst _ _) rfl

/-- The second arrow of a composable pair. -/
noncomputable def a2 : P.Cn s n ⟶ P.Ms s n := Over.homMk (pullback.snd _ _) (P.CL_w s n)

lemma a1_act : P.a1 s n ≫ (P.act n s).act = P.a2 s n ≫ fst _ _ := by
  ext1; exact pullback.condition

lemma lift_fst_snd_comp {W Y Z : Over B} (u : W ⟶ Y ⊗ Z) : lift (u ≫ fst _ _) (u ≫ snd _ _) = u := by
  ext <;> simp

/-- The rank-`n` composition `(x, g), (x g, h) ↦ (x, g h)`. -/
noncomputable def compRank : P.Cn s n ⟶ P.Ms s n :=
  lift (P.a1 s n ≫ fst _ _) ((P.a1 s n ≫ snd _ _) * (P.a2 s n ≫ snd _ _))

lemma compRank_fst : P.compRank s n ≫ fst _ _ = P.a1 s n ≫ fst _ _ := lift_fst _ _

lemma compRank_act : P.compRank s n ≫ (P.act n s).act = P.a2 s n ≫ (P.act n s).act := by
  rw [compRank, ← (P.act n s).act_mul, lift_fst_snd_comp, P.a1_act, lift_fst_snd_comp]

/-- The rank-`n` composition as a scheme map. -/
noncomputable def compL : P.CL s n ⟶ (P.Ms s n).left := (P.compRank s n).left

lemma compL_fst : P.compL s n ≫ (fst (P.Xs s n) (P.G n)).left =
    pullback.fst _ _ ≫ (fst (P.Xs s n) (P.G n)).left :=
  (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left (P.compRank_fst s n))

lemma compL_act : P.compL s n ≫ (P.act n s).act.left = pullback.snd _ _ ≫ (P.act n s).act.left :=
  (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left (P.compRank_act s n))

variable {n}

/-- The decomposition of composable pairs by rank. -/
noncomputable def decC : (∐ fun n => P.CL s n) ⟶ pullback (P.tgtT s) (P.srcT s) :=
  Sigma.desc (sigmaPbComp (fun n => (P.act n s).act.left) (fun n => (fst (P.Xs s n) (P.G n)).left))

instance : IsIso (P.decC s) := isIso_sigmaPb _ _

/-- The component inclusion of composable pairs of rank `n`. -/
noncomputable abbrev ιC (n : ℕ) : P.CL s n ⟶ pullback (P.tgtT s) (P.srcT s) :=
  sigmaPbComp (fun n => (P.act n s).act.left) (fun n => (fst (P.Xs s n) (P.G n)).left) n

/-- Composition on the all-rank arrow scheme,
glued from the fixed-rank compositions. -/
noncomputable def compT : pullback (P.tgtT s) (P.srcT s) ⟶ P.TM s :=
  inv (P.decC s) ≫ Limits.Sigma.map fun n => P.compL s n

lemma ι_decC (n : ℕ) : Sigma.ι (fun n => P.CL s n) n ≫ P.decC s = P.ιC s n := Sigma.ι_desc _ _

@[reassoc] lemma ιC_compT (n : ℕ) : P.ιC s n ≫ P.compT s = P.compL s n ≫ P.ιM s n := by
  have e := P.ι_decC s n
  calc P.ιC s n ≫ P.compT s = (Sigma.ι (fun n => P.CL s n) n ≫ P.decC s) ≫ P.compT s := by rw [e]
    _ = _ := by rw [compT, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_map]

@[reassoc] lemma ιC_fst (n : ℕ) : P.ιC s n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιM s n :=
  pullback.lift_fst _ _ _

@[reassoc] lemma ιC_snd (n : ℕ) : P.ιC s n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιM s n :=
  pullback.lift_snd _ _ _

lemma decC_ext {W : Scheme.{0}} {u w : pullback (P.tgtT s) (P.srcT s) ⟶ W}
    (h : ∀ n, P.ιC s n ≫ u = P.ιC s n ≫ w) : u = w := by
  rw [← cancel_epi (P.decC s)]
  ext n
  rw [← Category.assoc, ← Category.assoc, P.ι_decC s n]
  exact h n

/-- The source of a composite is the source of the first arrow. -/
theorem compT_srcT : P.compT s ≫ P.srcT s = pullback.fst _ _ ≫ P.srcT s := by
  refine P.decC_ext s fun n => ?_
  rw [ιC_compT_assoc, ι_srcT, ← Category.assoc, compL_fst, ιC_fst_assoc, ι_srcT, Category.assoc]

/-- The target of a composite is the target of the second arrow. -/
theorem compT_tgtT : P.compT s ≫ P.tgtT s = pullback.snd _ _ ≫ P.tgtT s := by
  refine P.decC_ext s fun n => ?_
  rw [ιC_compT_assoc, ι_tgtT, ← Category.assoc, compL_act, ιC_snd_assoc, ι_tgtT, Category.assoc]

end comp

section unitLaws

variable (n : ℕ)

/-- `(ident (src f), f)` as a rank-`n` composable pair. -/
noncomputable def idlO : P.Ms s n ⟶ P.Cn s n :=
  Over.homMk (pullback.lift (fst (P.Xs s n) (P.G n) ≫ lift (𝟙 _) 1).left (𝟙 _) (by
    rw [Category.id_comp, ← Over.comp_left, Category.assoc, (P.act n s).act_one, Category.comp_id]))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (P.Ms s n).hom = _
      rw [pullback.lift_fst_assoc]
      exact Over.w (fst (P.Xs s n) (P.G n) ≫ lift (𝟙 _) 1))

/-- `(f, ident (tgt f))` as a rank-`n` composable pair. -/
noncomputable def idrO : P.Ms s n ⟶ P.Cn s n :=
  Over.homMk (pullback.lift (𝟙 _) ((P.act n s).act ≫ lift (𝟙 _) 1).left (by
    rw [Category.id_comp, ← Over.comp_left, Category.assoc, lift_fst, Category.comp_id]))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (P.Ms s n).hom = _
      rw [pullback.lift_fst_assoc, Category.id_comp])

lemma idlO_a1 : P.idlO s n ≫ P.a1 s n = fst _ _ ≫ lift (𝟙 _) 1 := by
  apply Over.OverMorphism.ext; exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma idlO_a2 : P.idlO s n ≫ P.a2 s n = 𝟙 _ := by
  apply Over.OverMorphism.ext; exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma idrO_a1 : P.idrO s n ≫ P.a1 s n = 𝟙 _ := by
  apply Over.OverMorphism.ext; exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma idrO_a2 : P.idrO s n ≫ P.a2 s n = (P.act n s).act ≫ lift (𝟙 _) 1 := by
  apply Over.OverMorphism.ext; exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma idlO_comp : P.idlO s n ≫ P.compRank s n = 𝟙 _ := by
  rw [compRank, comp_lift, ← Category.assoc, idlO_a1, Category.assoc, lift_fst, Category.comp_id,
    comp_mul, ← Category.assoc, idlO_a1, Category.assoc, lift_snd, ← Category.assoc, idlO_a2,
    Category.id_comp]
  rw [show fst (P.Xs s n) (P.G n) ≫ (1 : P.Xs s n ⟶ P.G n) = 1 from comp_one _, _root_.one_mul]
  exact lift_fst_snd

lemma idrO_comp : P.idrO s n ≫ P.compRank s n = 𝟙 _ := by
  rw [compRank, comp_lift, ← Category.assoc, idrO_a1, Category.id_comp, comp_mul, ← Category.assoc,
    idrO_a1, Category.id_comp, ← Category.assoc, idrO_a2, Category.assoc, lift_snd]
  rw [show (P.act n s).act ≫ (1 : P.Xs s n ⟶ P.G n) = 1 from comp_one _, _root_.mul_one]
  exact lift_fst_snd

variable {n}

lemma ιM_lift_src_ident (n : ℕ) :
    P.ιM s n ≫ pullback.lift (P.srcT s ≫ P.identT s) (𝟙 _) (by
      rw [Category.assoc, identT_tgtT, Category.comp_id, Category.id_comp]) =
      (P.idlO s n).left ≫ P.ιC s n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, ιC_fst, ι_srcT_assoc, ι_identT]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
    rw [pullback.lift_fst, Over.comp_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, ιC_snd]
    change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _
    rw [pullback.lift_snd, Category.id_comp]

lemma ιM_lift_ident_tgt (n : ℕ) :
    P.ιM s n ≫ pullback.lift (𝟙 _) (P.tgtT s ≫ P.identT s) (by
      rw [Category.assoc, identT_srcT, Category.comp_id, Category.id_comp]) =
      (P.idrO s n).left ≫ P.ιC s n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, ιC_fst]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
    rw [pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, ιC_snd, ι_tgtT_assoc, ι_identT]
    change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _
    rw [pullback.lift_snd, Over.comp_left, Category.assoc]

/-- Left identity law of the all-rank composition. -/
theorem ident_compT : pullback.lift (P.srcT s ≫ P.identT s) (𝟙 _) (by
      rw [Category.assoc, identT_tgtT, Category.comp_id, Category.id_comp]) ≫ P.compT s = 𝟙 _ := by
  ext n
  rw [← Category.assoc, ιM_lift_src_ident, Category.assoc, ιC_compT, ← Category.assoc, compL,
    ← Over.comp_left, idlO_comp, Over.id_left, Category.id_comp, Category.comp_id]

/-- Right identity law of the all-rank composition. -/
theorem compT_ident : pullback.lift (𝟙 _) (P.tgtT s ≫ P.identT s) (by
      rw [Category.assoc, identT_srcT, Category.comp_id, Category.id_comp]) ≫ P.compT s = 𝟙 _ := by
  ext n
  rw [← Category.assoc, ιM_lift_ident_tgt, Category.assoc, ιC_compT, ← Category.assoc, compL,
    ← Over.comp_left, idrO_comp, Over.id_left, Category.id_comp, Category.comp_id]

end unitLaws

section assocLaw

variable (n : ℕ)

/-- `pullback.snd ≫ act` on rank-`n` composable pairs. -/
noncomputable abbrev sndAct : P.CL s n ⟶ (P.Xs s n).left :=
  pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.act n s).act.left

/-- Rank-`n` composable triples, as a scheme. -/
noncomputable abbrev TL : Scheme.{0} := pullback (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left

/-- The all-rank composable triples. -/
noncomputable abbrev TT : Scheme.{0} :=
  pullback (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s)

lemma sndAct_ι : P.sndAct s n ≫ P.ιO s n = P.ιC s n ≫ pullback.snd _ _ ≫ P.tgtT s := by
  rw [ιC_snd_assoc, ι_tgtT, Category.assoc]

/-- The component inclusion of composable triples of rank `n`. -/
noncomputable def ιT : P.TL s n ⟶ P.TT s :=
  pullback.map _ _ _ _ (P.ιC s n) (P.ιM s n) (P.ιO s n) (P.sndAct_ι s n) (ι_srcT P s n).symm

@[reassoc] lemma ιT_fst : P.ιT s n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιC s n :=
  pullback.lift_fst _ _ _

@[reassoc] lemma ιT_snd : P.ιT s n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιM s n :=
  pullback.lift_snd _ _ _

variable {n}

lemma map_sndAct : Limits.Sigma.map (fun n => P.sndAct s n) = P.decC s ≫ pullback.snd _ _ ≫ P.tgtT s := by
  ext n
  rw [Sigma.ι_map, ← Category.assoc, P.ι_decC s n, sndAct_ι]

lemma isIso_desc_ιT : IsIso (Sigma.desc fun n => P.ιT s n) := by
  have h1 := isIso_sigmaPb (fun n => P.sndAct s n) (fun n => (fst (P.Xs s n) (P.G n)).left)
  let Ψ := pullback.map (Limits.Sigma.map fun n => P.sndAct s n)
    (Limits.Sigma.map fun n => (fst (P.Xs s n) (P.G n)).left)
    (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s) (P.decC s) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, map_sndAct]) (by rw [Category.comp_id, Category.id_comp]; rfl)
  have e : (Sigma.desc fun n => P.ιT s n) =
      Sigma.desc (sigmaPbComp (fun n => P.sndAct s n) (fun n => (fst (P.Xs s n) (P.G n)).left)) ≫ Ψ := by
    apply Sigma.hom_ext
    intro n
    rw [Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc]
    apply pullback.hom_ext
    · rw [ιT_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, sigmaPbComp, pullback.lift_fst,
        Category.assoc, P.ι_decC s n]
    · rw [ιT_snd, Category.assoc, pullback.lift_snd, ← Category.assoc, sigmaPbComp, pullback.lift_snd,
        Category.comp_id]
  rw [e]
  infer_instance

lemma TT_ext {W : Scheme.{0}} {u w : P.TT s ⟶ W} (h : ∀ n, P.ιT s n ≫ u = P.ιT s n ≫ w) : u = w := by
  have := P.isIso_desc_ιT s
  rw [← cancel_epi (Sigma.desc fun n => P.ιT s n)]
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ← Category.assoc, Sigma.ι_desc]
  exact h n

end assocLaw

section assocRank

variable (n : ℕ)

lemma compRank_snd : P.compRank s n ≫ snd _ _ = (P.a1 s n ≫ snd _ _) * (P.a2 s n ≫ snd _ _) :=
  lift_snd _ _

lemma TL_cond : (pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫
    pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left) ≫ (P.act n s).act.left =
    pullback.snd (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ (fst (P.Xs s n) (P.G n)).left :=
  (Category.assoc _ _ _).trans pullback.condition

lemma TL_w : pullback.snd (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom =
    pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ (P.Cn s n).hom := by
  have h1 := Over.w (fst (P.Xs s n) (P.G n))
  have h2 := P.CL_w s n
  calc pullback.snd (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom
      = pullback.snd (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫
          (fst (P.Xs s n) (P.G n)).left ≫ (P.Xs s n).hom := by rw [h1]
    _ = (pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫
          pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left) ≫ (P.act n s).act.left ≫
            (P.Xs s n).hom := by rw [← Category.assoc, ← P.TL_cond s n, Category.assoc]
    _ = pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫
          pullback.snd (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left ≫ (P.Ms s n).hom := by
        rw [Over.w (P.act n s).act, Category.assoc]
    _ = _ := by rw [h2]; rfl

/-- Rank-`n` composable triples as a scheme over `B`. -/
noncomputable abbrev Tn : Over B :=
  Over.mk (pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ (P.Cn s n).hom)

noncomputable def p12 : P.Tn s n ⟶ P.Cn s n := Over.homMk (pullback.fst _ _) rfl

noncomputable def p3 : P.Tn s n ⟶ P.Ms s n := Over.homMk (pullback.snd _ _) (P.TL_w s n)

lemma Lmap_cond : (pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫ P.compL s n) ≫
    (P.act n s).act.left = pullback.snd _ _ ≫ (fst (P.Xs s n) (P.G n)).left := by
  rw [Category.assoc, compL_act, ← Category.assoc]; exact P.TL_cond s n

noncomputable def LmapO : P.Tn s n ⟶ P.Cn s n :=
  Over.homMk (pullback.lift _ _ (P.Lmap_cond s n)) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, Category.assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (Over.w (P.compRank s n)))

noncomputable def MidO : P.Tn s n ⟶ P.Cn s n :=
  Over.homMk (pullback.lift _ _ (P.TL_cond s n)) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, Category.assoc, P.CL_w s n]
    rfl)

lemma Rmap_cond : (pullback.fst (P.sndAct s n) (fst (P.Xs s n) (P.G n)).left ≫
    pullback.fst (P.act n s).act.left (fst (P.Xs s n) (P.G n)).left) ≫ (P.act n s).act.left =
      ((P.MidO s n).left ≫ P.compL s n) ≫ (fst (P.Xs s n) (P.G n)).left := by
  conv_rhs => rw [Category.assoc, compL_fst, ← Category.assoc]
  change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
  rw [pullback.lift_fst, Category.assoc, Category.assoc, pullback.condition]

noncomputable def RmapO : P.Tn s n ⟶ P.Cn s n :=
  Over.homMk (pullback.lift _ _ (P.Rmap_cond s n)) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, Category.assoc]
    rfl)

@[reassoc] lemma LmapO_a1 : P.LmapO s n ≫ P.a1 s n = P.p12 s n ≫ P.compRank s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma LmapO_a2 : P.LmapO s n ≫ P.a2 s n = P.p3 s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma MidO_a1 : P.MidO s n ≫ P.a1 s n = P.p12 s n ≫ P.a2 s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma MidO_a2 : P.MidO s n ≫ P.a2 s n = P.p3 s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma RmapO_a1 : P.RmapO s n ≫ P.a1 s n = P.p12 s n ≫ P.a1 s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma RmapO_a2 : P.RmapO s n ≫ P.a2 s n = P.MidO s n ≫ P.compRank s n := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma assoc_rank : P.LmapO s n ≫ P.compRank s n = P.RmapO s n ≫ P.compRank s n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, compRank_fst, LmapO_a1_assoc, RmapO_a1_assoc]
  · simp only [Category.assoc, compRank_snd, comp_mul, LmapO_a1_assoc, LmapO_a2_assoc,
      RmapO_a1_assoc, RmapO_a2_assoc, MidO_a1_assoc, MidO_a2_assoc, _root_.mul_assoc]

end assocRank

section assocGlue

lemma TT_h1 : (pullback.fst (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s) ≫ P.compT s) ≫
    P.tgtT s = pullback.snd _ _ ≫ P.srcT s := by
  rw [Category.assoc, compT_tgtT]; exact pullback.condition

lemma TT_h2 : (pullback.fst (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s) ≫
    pullback.snd (P.tgtT s) (P.srcT s)) ≫ P.tgtT s = pullback.snd _ _ ≫ P.srcT s := by
  rw [Category.assoc]; exact pullback.condition

lemma TT_h3 : (pullback.fst (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.tgtT s) (P.srcT s) ≫
    pullback.fst (P.tgtT s) (P.srcT s)) ≫ P.tgtT s =
      (pullback.lift _ _ (P.TT_h2 s) ≫ P.compT s) ≫ P.srcT s := by
  rw [Category.assoc (pullback.lift _ _ _), compT_srcT, pullback.lift_fst_assoc, Category.assoc,
    Category.assoc, pullback.condition]

lemma ιT_lift_left (n : ℕ) : P.ιT s n ≫ pullback.lift _ _ (P.TT_h1 s) = (P.LmapO s n).left ≫ P.ιC s n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιT_fst_assoc, ιC_compT, Category.assoc, ιC_fst,
      ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
    rw [pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιT_snd, Category.assoc, ιC_snd, ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _
    rw [pullback.lift_snd]

lemma ιT_lift_mid (n : ℕ) : P.ιT s n ≫ pullback.lift _ _ (P.TT_h2 s) = (P.MidO s n).left ≫ P.ιC s n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιT_fst_assoc, ιC_snd, Category.assoc, ιC_fst,
      ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
    rw [pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιT_snd, Category.assoc, ιC_snd, ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _
    rw [pullback.lift_snd]

lemma ιT_lift_right (n : ℕ) : P.ιT s n ≫ pullback.lift _ _ (P.TT_h3 s) = (P.RmapO s n).left ≫ P.ιC s n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιT_fst_assoc, ιC_fst, Category.assoc, ιC_fst,
      ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
    rw [pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ιT_lift_mid, Category.assoc, ιC_compT,
      Category.assoc, ιC_snd, ← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _
    rw [pullback.lift_snd, Category.assoc]

/-- Associativity of the all-rank
composition. -/
theorem compT_assoc : pullback.lift _ _ (P.TT_h1 s) ≫ P.compT s = pullback.lift _ _ (P.TT_h3 s) ≫ P.compT s := by
  refine P.TT_ext s fun n => ?_
  rw [← Category.assoc, ιT_lift_left, Category.assoc, ιC_compT, ← Category.assoc (P.ιT s n),
    ιT_lift_right, Category.assoc, ιC_compT, ← Category.assoc, ← Category.assoc]
  congr 1
  have H := congrArg (fun f => Over.Hom.left f) (P.assoc_rank s n)
  simp only [Over.comp_left] at H
  exact H

end assocGlue

section tensorObj

/-- The rank-pair decomposition of `O ×_B O`. -/
noncomputable def decOO : (∐ fun ij : ℕ × ℕ => pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom) ⟶
    pullback (P.pO s) (P.pO s) :=
  Sigma.desc (sigmaPbBase (fun n => (P.Xs s n).hom) (fun n => (P.Xs s n).hom))

instance : IsIso (P.decOO s) := isIso_sigmaPbBase (fun n => (P.Xs s n).hom) (fun n => (P.Xs s n).hom)

/-- The component inclusion of rank `(i, j)` pairs of objects. -/
noncomputable abbrev ιOO (i j : ℕ) : (P.Xs s i ⊗ P.Xs s j).left ⟶ pullback (P.pO s) (P.pO s) :=
  sigmaPbBase (fun n => (P.Xs s n).hom) (fun n => (P.Xs s n).hom) (i, j)

lemma ι_decOO (i j : ℕ) :
    Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom) (i, j) ≫ P.decOO s =
      P.ιOO s i j := Sigma.ι_desc _ _

lemma decOO_ext {W : Scheme.{0}} {u w : pullback (P.pO s) (P.pO s) ⟶ W}
    (h : ∀ i j, P.ιOO s i j ≫ u = P.ιOO s i j ≫ w) : u = w := by
  rw [← cancel_epi (P.decOO s)]
  apply Sigma.hom_ext
  rintro ⟨i, j⟩
  rw [← Category.assoc, ← Category.assoc, P.ι_decOO s i j]
  exact h i j

@[reassoc] lemma ιOO_fst (i j : ℕ) : P.ιOO s i j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιO s i :=
  pullback.lift_fst _ _ _

@[reassoc] lemma ιOO_snd (i j : ℕ) : P.ιOO s i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιO s j :=
  pullback.lift_snd _ _ _

/-- The all-rank tensor on objects
`O ×_B O ⟶ O`, glued from the fixed-rank tensors `Xⁱ ×_B Xʲ ⟶ X^{i+j}`. -/
noncomputable def tensO : pullback (P.pO s) (P.pO s) ⟶ P.TO s :=
  inv (P.decOO s) ≫ Sigma.desc fun ij => (P.tX ij.1 ij.2 s).left ≫ P.ιO s (ij.1 + ij.2)

@[reassoc] lemma ιOO_tensO (i j : ℕ) : P.ιOO s i j ≫ P.tensO s = (P.tX i j s).left ≫ P.ιO s (i + j) := by
  have e := P.ι_decOO s i j
  calc P.ιOO s i j ≫ P.tensO s =
      (Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom) (i, j) ≫ P.decOO s) ≫
        P.tensO s := by rw [e]
    _ = _ := by
      rw [tensO, Category.assoc, IsIso.hom_inv_id_assoc]
      exact Sigma.ι_desc _ (i, j)

/-- The all-rank unit object `B ⟶ O` (the rank-zero basepoint). -/
noncomputable def unitT : B ⟶ P.TO s := (P.pt 0 s).left ≫ P.ιO s 0

lemma tensO_pO : P.tensO s ≫ P.pO s = pullback.fst _ _ ≫ P.pO s := by
  refine P.decOO_ext s fun i j => ?_
  rw [ιOO_tensO_assoc, ι_pO, ιOO_fst_assoc, ι_pO]
  exact Over.w (P.tX i j s)

lemma eqToHom_ιO {a b : ℕ} (h : a = b) :
    (eqToHom (congrArg (fun r => P.Xs s r) h)).left ≫ P.ιO s b = P.ιO s a := by
  subst h; simp

end tensorObj

section tensorLaws

lemma unitT_pO : P.unitT s ≫ P.pO s = 𝟙 B := by
  rw [unitT, Category.assoc, ι_pO]; exact Over.w (P.pt 0 s)

lemma ιO_lift_unit_left (n : ℕ) :
    P.ιO s n ≫ pullback.lift (P.pO s ≫ P.unitT s) (𝟙 _) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) =
      (lift (toUnit _ ≫ P.pt 0 s) (𝟙 (P.Xs s n))).left ≫ P.ιOO s 0 n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, Over.comp_left, Over.toUnit_left, unitT, ← Category.assoc, ι_pO]
    rw [pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.id_left, Category.id_comp]

lemma ιO_lift_unit_right (n : ℕ) :
    P.ιO s n ≫ pullback.lift (𝟙 _) (P.pO s ≫ P.unitT s) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) =
      (lift (𝟙 (P.Xs s n)) (toUnit _ ≫ P.pt 0 s)).left ≫ P.ιOO s n 0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.id_left, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, Over.comp_left, Over.toUnit_left, unitT, ← Category.assoc, ι_pO]
    rw [pullback.lift_snd]

/-- The unit object is a strict left unit for the all-rank tensor. -/
theorem unitT_tensO : pullback.lift (P.pO s ≫ P.unitT s) (𝟙 _) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) ≫ P.tensO s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιO_lift_unit_left, Category.assoc, ιOO_tensO, ← Category.assoc,
    ← Over.comp_left, P.tX_unit_left, Category.id_comp, Category.comp_id]
  exact P.eqToHom_ιO s (Nat.zero_add n).symm

/-- The unit object is a strict right unit for the all-rank tensor. -/
theorem tensO_unitT : pullback.lift (𝟙 _) (P.pO s ≫ P.unitT s) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) ≫ P.tensO s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιO_lift_unit_right, Category.assoc, ιOO_tensO, ← Category.assoc,
    ← Over.comp_left, P.tX_unit_right, Over.id_left, Category.id_comp, Category.comp_id]
  rfl

end tensorLaws

section tensorAssoc

/-- The all-rank triple products `O ×_B O ×_B O`. -/
noncomputable abbrev TQ : Scheme.{0} := pullback (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s)

/-- The component inclusion of rank `(i, j, k)` triples of objects. -/
noncomputable def ιQ (i j k : ℕ) : ((P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k).left ⟶ P.TQ s :=
  pullback.map _ _ _ _ (P.ιOO s i j) (P.ιO s k) (𝟙 B)
    (by rw [Category.comp_id, ιOO_fst_assoc, ι_pO]; rfl)
    (by rw [Category.comp_id, ι_pO])

@[reassoc] lemma ιQ_fst (i j k : ℕ) : P.ιQ s i j k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιOO s i j :=
  pullback.lift_fst _ _ _

@[reassoc] lemma ιQ_snd (i j k : ℕ) : P.ιQ s i j k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιO s k :=
  pullback.lift_snd _ _ _

lemma TQ_ext {W : Scheme.{0}} {u w : P.TQ s ⟶ W}
    (h : ∀ i j k, P.ιQ s i j k ≫ u = P.ιQ s i j k ≫ w) : u = w := by
  let p : ∀ ij : ℕ × ℕ, pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom ⟶ B :=
    fun ij => pullback.fst _ _ ≫ (P.Xs s ij.1).hom
  have h1 := isIso_sigmaPbBase p (fun n => (P.Xs s n).hom)
  have hp : Sigma.desc p ≫ 𝟙 B = P.decOO s ≫ pullback.fst (P.pO s) (P.pO s) ≫ P.pO s := by
    apply Sigma.hom_ext
    rintro ⟨i, j⟩
    rw [Category.comp_id, Sigma.ι_desc, ← Category.assoc, P.ι_decOO s i j, ιOO_fst_assoc, ι_pO]
  let Ψ := pullback.map (Sigma.desc p) (Sigma.desc fun n => (P.Xs s n).hom)
    (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s) (P.decOO s) (𝟙 _) (𝟙 B) hp
    (by rw [Category.comp_id, Category.id_comp])
  have e : ∀ (i j k : ℕ), Sigma.ι _ ((i, j), k) ≫
      Sigma.desc (sigmaPbBase p (fun n => (P.Xs s n).hom)) ≫ Ψ = P.ιQ s i j k := by
    intro i j k
    rw [← Category.assoc, Sigma.ι_desc]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sigmaPbBase, pullback.lift_fst,
        Category.assoc, P.ι_decOO s i j, ιQ_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, sigmaPbBase, pullback.lift_snd,
        Category.comp_id, ιQ_snd]
      rfl
  have e' : ∀ (i j k : ℕ) (f : P.TQ s ⟶ W), Sigma.ι _ ((i, j), k) ≫
      Sigma.desc (sigmaPbBase p (fun n => (P.Xs s n).hom)) ≫ Ψ ≫ f = P.ιQ s i j k ≫ f := by
    intro i j k f
    rw [← e i j k]; simp only [Category.assoc]
  have hΨ : IsIso (Sigma.desc (sigmaPbBase p (fun n => (P.Xs s n).hom)) ≫ Ψ) := inferInstance
  rw [← cancel_epi (Sigma.desc (sigmaPbBase p (fun n => (P.Xs s n).hom)) ≫ Ψ)]
  apply Sigma.hom_ext
  rintro ⟨⟨i, j⟩, k⟩
  simp only [Category.assoc]
  rw [e', e', h]

lemma TQ_h1 : (pullback.fst (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s) ≫ P.tensO s) ≫ P.pO s =
    pullback.snd _ _ ≫ P.pO s := by
  rw [Category.assoc, tensO_pO]; exact pullback.condition

lemma TQ_h2 : (pullback.fst (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s) ≫
    pullback.snd (P.pO s) (P.pO s)) ≫ P.pO s = pullback.snd _ _ ≫ P.pO s := by
  rw [Category.assoc, ← pullback.condition (f := P.pO s) (g := P.pO s)]
  exact pullback.condition (f := pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (g := P.pO s)

lemma TQ_h3 : (pullback.fst (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s) ≫
    pullback.fst (P.pO s) (P.pO s)) ≫ P.pO s =
      (pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h2 s) ≫ P.tensO s) ≫ P.pO s := by
  rw [Category.assoc (pullback.lift _ _ _), tensO_pO, pullback.lift_fst_assoc, Category.assoc,
    Category.assoc, pullback.condition]

lemma ιQ_lift_left (i j k : ℕ) :
    P.ιQ s i j k ≫ pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h1 s) =
      (lift (fst _ _ ≫ P.tX i j s) (snd _ _) : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ _).left ≫
        P.ιOO s (i + j) k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQ_fst_assoc, ιOO_tensO, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιQ_snd, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.snd_left]

lemma ιQ_lift_mid (i j k : ℕ) :
    P.ιQ s i j k ≫ pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h2 s) =
      (lift (fst _ _ ≫ snd _ _) (snd _ _) : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ _).left ≫ P.ιOO s j k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQ_fst_assoc, ιOO_snd, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.snd_left, Over.fst_left,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιQ_snd, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.snd_left]

lemma ιQ_lift_right (i j k : ℕ) :
    P.ιQ s i j k ≫ pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h3 s) =
      (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ P.tX j k s) :
        (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ _).left ≫ P.ιOO s i (j + k) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQ_fst_assoc, ιOO_fst, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ιQ_lift_mid, Category.assoc, ιOO_tensO,
      Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Category.assoc]

/-- The all-rank tensor on objects is strictly
associative (after the rank transport inside each component). -/
theorem tensO_assoc : pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h1 s) ≫ P.tensO s =
    pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h3 s) ≫ P.tensO s := by
  refine P.TQ_ext s fun i j k => ?_
  rw [← Category.assoc, ιQ_lift_left, Category.assoc, ιOO_tensO, ← Category.assoc, ← Over.comp_left,
    ← Category.assoc (P.ιQ s i j k), ιQ_lift_right, Category.assoc, ιOO_tensO, ← Category.assoc,
    ← Over.comp_left]
  have H := P.tX_assoc i j k s (fst (P.Xs s i ⊗ P.Xs s j) (P.Xs s k) ≫ fst _ _)
    (fst (P.Xs s i ⊗ P.Xs s j) (P.Xs s k) ≫ snd _ _) (snd _ _)
  rw [lift_fst_snd_comp] at H
  rw [← H, ← P.eqToHom_ιO s (Nat.add_assoc i j k), ← Category.assoc, ← Over.comp_left]
  simp only [Category.assoc]

end tensorAssoc

section tensorMor

/-- The rank-pair decomposition of `M ×_B M`. -/
noncomputable def decMM : (∐ fun ij : ℕ × ℕ => pullback (P.Ms s ij.1).hom (P.Ms s ij.2).hom) ⟶
    pullback (P.pM s) (P.pM s) :=
  Sigma.desc (sigmaPbBase (fun n => (P.Ms s n).hom) (fun n => (P.Ms s n).hom))

instance : IsIso (P.decMM s) :=
  isIso_sigmaPbBase (fun n => (P.Ms s n).hom) (fun n => (P.Ms s n).hom)

/-- The component inclusion of rank `(i, j)` pairs of arrows. -/
noncomputable abbrev ιMM (i j : ℕ) : (P.Ms s i ⊗ P.Ms s j).left ⟶ pullback (P.pM s) (P.pM s) :=
  sigmaPbBase (fun n => (P.Ms s n).hom) (fun n => (P.Ms s n).hom) (i, j)

lemma ι_decMM (i j : ℕ) :
    Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Ms s ij.1).hom (P.Ms s ij.2).hom) (i, j) ≫ P.decMM s =
      P.ιMM s i j := Sigma.ι_desc _ _

lemma decMM_ext {W : Scheme.{0}} {u w : pullback (P.pM s) (P.pM s) ⟶ W}
    (h : ∀ i j, P.ιMM s i j ≫ u = P.ιMM s i j ≫ w) : u = w := by
  rw [← cancel_epi (P.decMM s)]
  apply Sigma.hom_ext
  rintro ⟨i, j⟩
  rw [← Category.assoc, ← Category.assoc, P.ι_decMM s i j]
  exact h i j

@[reassoc] lemma ιMM_fst (i j : ℕ) : P.ιMM s i j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιM s i :=
  pullback.lift_fst _ _ _

@[reassoc] lemma ιMM_snd (i j : ℕ) : P.ιMM s i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιM s j :=
  pullback.lift_snd _ _ _

/-- The fixed-rank tensor on arrows `((x, g), (y, h)) ↦ (x ⊗ y, g ⊗ h)`. -/
noncomputable def tensMs (i j : ℕ) : P.Ms s i ⊗ P.Ms s j ⟶ P.Ms s (i + j) :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ P.tX i j s)
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ P.tG i j)

/-- The fixed-rank tensor on arrows, as a scheme map. -/
noncomputable def tensMsL (i j : ℕ) : pullback (P.Ms s i).hom (P.Ms s j).hom ⟶ (P.Ms s (i + j)).left :=
  (P.tensMs s i j).left

/-- The components of the all-rank tensor on arrows. -/
noncomputable def tensComp (ij : ℕ × ℕ) : pullback (P.Ms s ij.1).hom (P.Ms s ij.2).hom ⟶ P.TM s :=
  P.tensMsL s ij.1 ij.2 ≫ P.ιM s (ij.1 + ij.2)

/-- The all-rank tensor on arrows. -/
noncomputable def tensM : pullback (P.pM s) (P.pM s) ⟶ P.TM s :=
  inv (P.decMM s) ≫ Sigma.desc (P.tensComp s)

@[reassoc] lemma ιMM_tensM (i j : ℕ) : P.ιMM s i j ≫ P.tensM s = P.tensMsL s i j ≫ P.ιM s (i + j) := by
  have e := P.ι_decMM s i j
  calc P.ιMM s i j ≫ P.tensM s =
      (Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Ms s ij.1).hom (P.Ms s ij.2).hom) (i, j) ≫ P.decMM s) ≫
        P.tensM s := by rw [e]
    _ = _ := by
      rw [tensM, Category.assoc, IsIso.hom_inv_id_assoc]
      exact Sigma.ι_desc _ (i, j)

/-- The fixed-rank symmetry arrow `(x ⊗ y, σ(x, y))`. -/
noncomputable def symMs (i j : ℕ) : P.Xs s i ⊗ P.Xs s j ⟶ P.Ms s (i + j) :=
  lift (P.tX i j s) (P.sig i j s)

/-- The fixed-rank symmetry arrow, as a scheme map. -/
noncomputable def symMsL (i j : ℕ) : pullback (P.Xs s i).hom (P.Xs s j).hom ⟶ (P.Ms s (i + j)).left :=
  (P.symMs s i j).left

/-- The components of the all-rank symmetry. -/
noncomputable def symComp (ij : ℕ × ℕ) : pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom ⟶ P.TM s :=
  P.symMsL s ij.1 ij.2 ≫ P.ιM s (ij.1 + ij.2)

/-- The all-rank symmetry `O ×_B O ⟶ M`. -/
noncomputable def symT : pullback (P.pO s) (P.pO s) ⟶ P.TM s :=
  inv (P.decOO s) ≫ Sigma.desc (P.symComp s)

@[reassoc] lemma ιOO_symT (i j : ℕ) : P.ιOO s i j ≫ P.symT s = P.symMsL s i j ≫ P.ιM s (i + j) := by
  have e := P.ι_decOO s i j
  calc P.ιOO s i j ≫ P.symT s =
      (Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Xs s ij.1).hom (P.Xs s ij.2).hom) (i, j) ≫ P.decOO s) ≫
        P.symT s := by rw [e]
    _ = _ := by
      rw [symT, Category.assoc, IsIso.hom_inv_id_assoc]
      exact Sigma.ι_desc _ (i, j)

/-- The braiding of `O ×_B O`. -/
noncomputable def braidOO : pullback (P.pO s) (P.pO s) ⟶ pullback (P.pO s) (P.pO s) :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

lemma ιOO_braidOO (i j : ℕ) :
    P.ιOO s i j ≫ P.braidOO s = (lift (snd _ _) (fst _ _) : P.Xs s i ⊗ P.Xs s j ⟶ _).left ≫ P.ιOO s j i := by
  apply pullback.hom_ext
  · rw [Category.assoc, braidOO, pullback.lift_fst, ιOO_snd, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.snd_left]
  · rw [Category.assoc, braidOO, pullback.lift_snd, ιOO_fst, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.fst_left]

lemma eqToHom_ιM {a b : ℕ} (h : a = b) :
    (eqToHom (congrArg (fun r => P.Ms s r) h)).left ≫ P.ιM s b = P.ιM s a := by
  subst h; simp

/-- The source of the symmetry is the tensor. -/
theorem symT_srcT : P.symT s ≫ P.srcT s = P.tensO s := by
  refine P.decOO_ext s fun i j => ?_
  rw [ιOO_symT_assoc, ι_srcT, ← Category.assoc, symMsL, ← Over.comp_left, symMs, lift_fst, ιOO_tensO]

/-- The target of the symmetry is the tensor of the swapped pair. -/
theorem symT_tgtT : P.symT s ≫ P.tgtT s = P.braidOO s ≫ P.tensO s := by
  refine P.decOO_ext s fun i j => ?_
  rw [ιOO_symT_assoc, ι_tgtT, ← Category.assoc, symMsL, ← Over.comp_left, symMs, ← Category.assoc,
    ιOO_braidOO, Category.assoc, ιOO_tensO, ← Category.assoc, ← Over.comp_left]
  have H := P.sig_tgt i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp, Category.id_comp] at H
  rw [H, ← P.eqToHom_ιO s (Nat.add_comm j i)]
  simp only [Over.comp_left, Category.assoc]

end tensorMor

section tensorMorLaws

lemma MM_src_cond : (pullback.fst (P.pM s) (P.pM s) ≫ P.srcT s) ≫ P.pO s =
    (pullback.snd (P.pM s) (P.pM s) ≫ P.srcT s) ≫ P.pO s := by
  rw [Category.assoc, Category.assoc, srcT_pO]; exact pullback.condition

lemma MM_tgt_cond : (pullback.fst (P.pM s) (P.pM s) ≫ P.tgtT s) ≫ P.pO s =
    (pullback.snd (P.pM s) (P.pM s) ≫ P.tgtT s) ≫ P.pO s := by
  rw [Category.assoc, Category.assoc, tgtT_pO]; exact pullback.condition

lemma OO_ident_cond : (pullback.fst (P.pO s) (P.pO s) ≫ P.identT s) ≫ P.pM s =
    (pullback.snd (P.pO s) (P.pO s) ≫ P.identT s) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, identT_pM]; exact pullback.condition

lemma ιMM_lift_src (i j : ℕ) :
    P.ιMM s i j ≫ pullback.lift _ _ (P.MM_src_cond s) =
      (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) : P.Ms s i ⊗ P.Ms s j ⟶ P.Xs s i ⊗ P.Xs s j).left ≫
        P.ιOO s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιMM_fst_assoc, ι_srcT, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιMM_snd_assoc, ι_srcT, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.fst_left, Over.snd_left,
      Category.assoc]

lemma ιMM_lift_tgt (i j : ℕ) :
    P.ιMM s i j ≫ pullback.lift _ _ (P.MM_tgt_cond s) =
      (lift (fst _ _ ≫ (P.act i s).act) (snd _ _ ≫ (P.act j s).act) :
        P.Ms s i ⊗ P.Ms s j ⟶ P.Xs s i ⊗ P.Xs s j).left ≫ P.ιOO s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιMM_fst_assoc, ι_tgtT, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιMM_snd_assoc, ι_tgtT, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

lemma ιOO_lift_ident (i j : ℕ) :
    P.ιOO s i j ≫ pullback.lift _ _ (P.OO_ident_cond s) =
      (lift (fst _ _ ≫ lift (𝟙 _) 1) (snd _ _ ≫ lift (𝟙 _) 1) :
        P.Xs s i ⊗ P.Xs s j ⟶ P.Ms s i ⊗ P.Ms s j).left ≫ P.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιOO_fst_assoc, ι_identT, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιOO_snd_assoc, ι_identT, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

/-- The source of a tensor of arrows is the tensor of the sources. -/
theorem tensM_srcT : P.tensM s ≫ P.srcT s = pullback.lift _ _ (P.MM_src_cond s) ≫ P.tensO s := by
  refine P.decMM_ext s fun i j => ?_
  rw [ιMM_tensM_assoc, ι_srcT, ← Category.assoc, tensMsL, ← Over.comp_left, tensMs, lift_fst,
    ← Category.assoc, ιMM_lift_src, Category.assoc, ιOO_tensO, ← Category.assoc, ← Over.comp_left]

/-- The target of a tensor of arrows is the tensor of the targets. -/
theorem tensM_tgtT : P.tensM s ≫ P.tgtT s = pullback.lift _ _ (P.MM_tgt_cond s) ≫ P.tensO s := by
  refine P.decMM_ext s fun i j => ?_
  rw [ιMM_tensM_assoc, ι_tgtT, ← Category.assoc, tensMsL, ← Over.comp_left, ← Category.assoc,
    ιMM_lift_tgt, Category.assoc, ιOO_tensO, ← Category.assoc, ← Over.comp_left]
  have H := P.tX_act i j s (fst (P.Ms s i) (P.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)
  rw [lift_fst_snd_comp, lift_fst_snd_comp] at H
  rw [H]; rfl

lemma ident_tensMs (i j : ℕ) :
    (lift (fst _ _ ≫ lift (𝟙 _) 1) (snd _ _ ≫ lift (𝟙 _) 1) : P.Xs s i ⊗ P.Xs s j ⟶ P.Ms s i ⊗ P.Ms s j) ≫
      P.tensMs s i j = P.tX i j s ≫ lift (𝟙 _) 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [tensMs, Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.comp_id, lift_fst_snd, Category.id_comp]
  · simp only [tensMs, Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      comp_one]
    exact P.tG_one i j

/-- The tensor of identities is the identity of the tensor. -/
theorem tensM_ident : pullback.lift _ _ (P.OO_ident_cond s) ≫ P.tensM s = P.tensO s ≫ P.identT s := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_lift_ident, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL,
    ← Over.comp_left, ident_tensMs, ιOO_tensO_assoc, ι_identT, ← Category.assoc, ← Over.comp_left]

end tensorMorLaws

section pairs

variable {W : Over B} {n : ℕ}

/-- A rank-`n` composable pair of arrows over `W`. -/
noncomputable def pairO (u v : W ⟶ P.Ms s n) (h : u ≫ (P.act n s).act = v ≫ fst _ _) : W ⟶ P.Cn s n :=
  Over.homMk (pullback.lift u.left v.left (by rw [← Over.comp_left, h, Over.comp_left]))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (P.Ms s n).hom = _
      rw [pullback.lift_fst_assoc]; exact Over.w u)

@[reassoc] lemma pairO_a1 (u v : W ⟶ P.Ms s n) (h) : P.pairO s u v h ≫ P.a1 s n = u := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

@[reassoc] lemma pairO_a2 (u v : W ⟶ P.Ms s n) (h) : P.pairO s u v h ≫ P.a2 s n = v := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd (f := (P.act n s).act.left) (g := (fst (P.Xs s n) (P.G n)).left) _ _ _

lemma pairO_comp (u v : W ⟶ P.Ms s n) (h) :
    P.pairO s u v h ≫ P.compRank s n = lift (u ≫ fst _ _) ((u ≫ snd _ _) * (v ≫ snd _ _)) := by
  rw [compRank, comp_lift, ← Category.assoc, pairO_a1, comp_mul, ← Category.assoc, pairO_a1,
    ← Category.assoc, pairO_a2]

lemma pairO_ιC (u v : W ⟶ P.Ms s n) (h) :
    (P.pairO s u v h).left ≫ P.ιC s n = pullback.lift (u.left ≫ P.ιM s n) (v.left ≫ P.ιM s n) (by
      rw [Category.assoc, ι_tgtT, ← Category.assoc, ← Over.comp_left, h, Over.comp_left,
        Category.assoc, Category.assoc, ι_srcT]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, ιC_fst, pullback.lift_fst, ← Category.assoc]
    change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
    rw [pullback.lift_fst]
  · rw [Category.assoc, ιC_snd, pullback.lift_snd, ← Category.assoc]
    change (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _ = _
    rw [pullback.lift_snd]

lemma pairO_compT (u v : W ⟶ P.Ms s n) (h) :
    (P.pairO s u v h).left ≫ P.ιC s n ≫ P.compT s =
      (lift (u ≫ fst _ _) ((u ≫ snd _ _) * (v ≫ snd _ _))).left ≫ P.ιM s n := by
  rw [ιC_compT, ← Category.assoc, compL, ← Over.comp_left, pairO_comp]

/-! Equality transport of arrows. -/

lemma Ms_cast_fst {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun r => P.Ms s r) h) ≫ fst _ _ = fst _ _ ≫ eqToHom (congrArg (fun r => P.Xs s r) h) := by
  subst h; simp

lemma Ms_cast_snd {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun r => P.Ms s r) h) ≫ snd _ _ = snd _ _ ≫ eqToHom (congrArg P.G h) := by
  subst h; simp

end pairs

section symLaws

lemma symsym_cond : P.symT s ≫ P.tgtT s = (P.braidOO s ≫ P.symT s) ≫ P.srcT s := by
  rw [symT_tgtT, Category.assoc, symT_srcT]

lemma symsym_hc (i j : ℕ) :
    P.symMs s i j ≫ (P.act (i + j) s).act =
      (lift (snd _ _) (fst _ _) ≫ P.symMs s j i ≫ eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_comm j i))) ≫
        fst _ _ := by
  have H := P.sig_tgt i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp, Category.id_comp] at H
  rw [symMs, H, Category.assoc, Category.assoc, P.Ms_cast_fst s (Nat.add_comm j i),
    ← Category.assoc (P.symMs s j i), symMs, lift_fst]

lemma ιOO_lift_symsym (i j : ℕ) :
    P.ιOO s i j ≫ pullback.lift _ _ (P.symsym_cond s) =
      (P.pairO s (P.symMs s i j) _ (P.symsym_hc s i j)).left ≫ P.ιC s (i + j) := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιOO_symT]; rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ιOO_braidOO,
      Category.assoc, ιOO_symT, ← P.eqToHom_ιM s (Nat.add_comm j i)]
    simp only [Over.comp_left, Category.assoc]
    rfl

/-- The symmetry is an involution: `σ(b, a) ∘ σ(a, b) = id`. -/
theorem symT_symT : pullback.lift _ _ (P.symsym_cond s) ≫ P.compT s = P.tensO s ≫ P.identT s := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_lift_symsym, Category.assoc, pairO_compT, ιOO_tensO_assoc, ι_identT]
  rw [← Category.assoc (P.tX i j s).left, ← Over.comp_left]
  congr 2
  have H := P.sig_sig i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  apply CartesianMonoidalCategory.hom_ext
  · simp only [symMs, lift_fst, Category.assoc, Category.comp_id]
  · have e1 : (P.symMs s j i ≫ eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_comm j i))) ≫ snd _ _ =
        P.sig j i s ≫ eqToHom (congrArg P.G (Nat.add_comm j i)) := by
      rw [Category.assoc, P.Ms_cast_snd s (Nat.add_comm j i), ← Category.assoc, symMs, lift_snd]
    have e2 : (P.tX i j s ≫ lift (𝟙 _) 1) ≫ snd _ _ = (1 : _ ⟶ P.G (i + j)) := by
      rw [Category.assoc, lift_snd, comp_one]
    have e3 : P.symMs s i j ≫ snd _ _ = P.sig i j s := lift_snd _ _
    rw [lift_snd, Category.assoc (lift _ _), e1, e2, e3]
    exact H

end symLaws

section symUnit

lemma lift_cast_one {a b : ℕ} (h : a = b) :
    (lift (eqToHom (congrArg (fun r => P.Xs s r) h)) 1 : P.Xs s a ⟶ P.Ms s b) =
      lift (𝟙 _) 1 ≫ eqToHom (congrArg (fun r => P.Ms s r) h) := by
  subst h; simp

/-- The symmetry with the unit on the left is the identity. -/
theorem unit_symT : pullback.lift (P.pO s ≫ P.unitT s) (𝟙 _) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) ≫ P.symT s = P.identT s := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιO_lift_unit_left, Category.assoc, ιOO_symT, ← Category.assoc, symMsL,
    ← Over.comp_left, symMs, comp_lift, P.tX_unit_left, P.sig_unit_left, Category.id_comp,
    P.lift_cast_one s (Nat.zero_add n).symm, Over.comp_left, Category.assoc,
    P.eqToHom_ιM s (Nat.zero_add n).symm, ι_identT]

/-- The symmetry with the unit on the right is the identity. -/
theorem symT_unit : pullback.lift (𝟙 _) (P.pO s ≫ P.unitT s) (by
      rw [Category.assoc, unitT_pO, Category.comp_id, Category.id_comp]) ≫ P.symT s = P.identT s := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιO_lift_unit_right, Category.assoc, ιOO_symT, ← Category.assoc, symMsL,
    ← Over.comp_left, symMs, comp_lift, P.tX_unit_right, P.sig_unit_right, ι_identT]
  rfl

end symUnit

section symNat

/-- The braiding of `M ×_B M`. -/
noncomputable def braidMM : pullback (P.pM s) (P.pM s) ⟶ pullback (P.pM s) (P.pM s) :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

lemma ιMM_braidMM (i j : ℕ) :
    P.ιMM s i j ≫ P.braidMM s = (lift (snd _ _) (fst _ _) : P.Ms s i ⊗ P.Ms s j ⟶ _).left ≫ P.ιMM s j i := by
  apply pullback.hom_ext
  · rw [Category.assoc, braidMM, pullback.lift_fst, ιMM_snd, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.snd_left]
  · rw [Category.assoc, braidMM, pullback.lift_snd, ιMM_fst, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.fst_left]

lemma tensMs_act (i j : ℕ) : P.tensMs s i j ≫ (P.act (i + j) s).act =
    lift (fst _ _ ≫ (P.act i s).act) (snd _ _ ≫ (P.act j s).act) ≫ P.tX i j s := by
  have H := P.tX_act i j s (fst (P.Ms s i) (P.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)
  rw [lift_fst_snd_comp, lift_fst_snd_comp] at H
  exact H.symm

lemma symMs_act (i j : ℕ) : P.symMs s i j ≫ (P.act (i + j) s).act =
    lift (snd _ _) (fst _ _) ≫ P.tX j i s ≫ eqToHom (congrArg (fun r => P.Xs s r) (Nat.add_comm j i)) := by
  have H := P.sig_tgt i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp, Category.id_comp] at H
  exact H

lemma nat_h1 : P.tensM s ≫ P.tgtT s = (pullback.lift _ _ (P.MM_tgt_cond s) ≫ P.symT s) ≫ P.srcT s := by
  rw [tensM_tgtT, Category.assoc, symT_srcT]

lemma lift_src_braid : pullback.lift _ _ (P.MM_src_cond s) ≫ P.braidOO s =
    P.braidMM s ≫ pullback.lift _ _ (P.MM_src_cond s) := by
  apply pullback.hom_ext
  · rw [Category.assoc, braidOO, pullback.lift_fst, pullback.lift_snd, Category.assoc,
      pullback.lift_fst, braidMM, pullback.lift_fst_assoc]
  · rw [Category.assoc, braidOO, pullback.lift_snd, pullback.lift_fst, Category.assoc,
      pullback.lift_snd, braidMM, pullback.lift_snd_assoc]

lemma nat_h2 : (pullback.lift _ _ (P.MM_src_cond s) ≫ P.symT s) ≫ P.tgtT s =
    (P.braidMM s ≫ P.tensM s) ≫ P.srcT s := by
  rw [Category.assoc, symT_tgtT, ← Category.assoc, lift_src_braid, Category.assoc, Category.assoc,
    tensM_srcT]

lemma natL_hc (i j : ℕ) : P.tensMs s i j ≫ (P.act (i + j) s).act =
    (lift (fst _ _ ≫ (P.act i s).act) (snd _ _ ≫ (P.act j s).act) ≫ P.symMs s i j) ≫ fst _ _ := by
  rw [tensMs_act, Category.assoc, symMs, lift_fst]

lemma natR_key (i j : ℕ) :
    (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) : P.Ms s i ⊗ P.Ms s j ⟶ P.Xs s i ⊗ P.Xs s j) ≫
        lift (snd _ _) (fst _ _) =
      lift (snd _ _) (fst _ _) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma natR_hc (i j : ℕ) :
    (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ P.symMs s i j : P.Ms s i ⊗ P.Ms s j ⟶ _) ≫
        (P.act (i + j) s).act =
      (lift (snd _ _) (fst _ _) ≫ P.tensMs s j i ≫
        eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_comm j i))) ≫ fst _ _ := by
  calc _ = (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ lift (snd _ _) (fst _ _)) ≫ P.tX j i s ≫
        eqToHom (congrArg (fun r => P.Xs s r) (Nat.add_comm j i)) := by
        rw [Category.assoc, symMs_act, Category.assoc]
    _ = (lift (snd _ _) (fst _ _) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) ≫ P.tX j i s ≫
        eqToHom (congrArg (fun r => P.Xs s r) (Nat.add_comm j i)) := by rw [natR_key]
    _ = _ := by
        simp only [Category.assoc]
        rw [P.Ms_cast_fst s (Nat.add_comm j i), ← Category.assoc (P.tensMs s j i), tensMs, lift_fst,
          Category.assoc]

lemma ιMM_natL (i j : ℕ) :
    P.ιMM s i j ≫ pullback.lift _ _ (P.nat_h1 s) =
      (P.pairO s _ _ (P.natL_hc s i j)).left ≫ P.ιC s (i + j) := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιMM_tensM]; rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ιMM_lift_tgt,
      Category.assoc, ιOO_symT, ← Category.assoc, symMsL, ← Over.comp_left]

lemma ιMM_natR (i j : ℕ) :
    P.ιMM s i j ≫ pullback.lift _ _ (P.nat_h2 s) =
      (P.pairO s _ _ (P.natR_hc s i j)).left ≫ P.ιC s (i + j) := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ιMM_lift_src,
      Category.assoc, ιOO_symT, ← Category.assoc, symMsL, ← Over.comp_left]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ιMM_braidMM,
      Category.assoc, ιMM_tensM, ← P.eqToHom_ιM s (Nat.add_comm j i), tensMsL]
    simp only [Over.comp_left, Category.assoc]

/-- Naturality of the all-rank symmetry. -/
theorem symT_natural : pullback.lift _ _ (P.nat_h1 s) ≫ P.compT s =
    pullback.lift _ _ (P.nat_h2 s) ≫ P.compT s := by
  refine P.decMM_ext s fun i j => ?_
  rw [← Category.assoc, ιMM_natL, Category.assoc, pairO_compT]
  conv_rhs => rw [← Category.assoc, ιMM_natR, Category.assoc, pairO_compT]
  congr 2
  have H := P.sig_natural i j s (fst (P.Ms s i) (P.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)
  rw [lift_fst_snd_comp, lift_fst_snd_comp] at H
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, tensMs, Category.assoc, symMs]
  · simp only [lift_snd]
    have e1 : P.tensMs s i j ≫ snd _ _ = lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ P.tG i j :=
      lift_snd _ _
    have e2 : (lift (fst _ _ ≫ (P.act i s).act) (snd _ _ ≫ (P.act j s).act) ≫ P.symMs s i j) ≫ snd _ _ =
        lift (fst _ _ ≫ (P.act i s).act) (snd _ _ ≫ (P.act j s).act) ≫ P.sig i j s := by
      rw [Category.assoc, symMs, lift_snd]
    have e3 : (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ P.symMs s i j : P.Ms s i ⊗ P.Ms s j ⟶ _) ≫
        snd _ _ = lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ P.sig i j s := by
      rw [Category.assoc, symMs, lift_snd]
    have e4 : (lift (snd _ _) (fst _ _) ≫ P.tensMs s j i ≫
        eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_comm j i))) ≫ snd _ _ =
        lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _) ≫ P.tG j i ≫ eqToHom (congrArg P.G (Nat.add_comm j i)) := by
      rw [Category.assoc, Category.assoc, P.Ms_cast_snd s (Nat.add_comm j i), ← Category.assoc (P.tensMs s j i),
        tensMs, lift_snd, ← Category.assoc, ← Category.assoc]
      have k : (lift (snd _ _) (fst _ _) : P.Ms s i ⊗ P.Ms s j ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
          lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [k]; simp only [Category.assoc]
    rw [e1, e2, e3, e4]
    exact H

end symNat

section hexagonLaw

variable (i j k : ℕ)

/-- The three projections of a rank `(i, j, k)` triple of objects. -/
noncomputable abbrev q1 : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ P.Xs s i := fst _ _ ≫ fst _ _
noncomputable abbrev q2 : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ P.Xs s j := fst _ _ ≫ snd _ _
noncomputable abbrev q3 : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ P.Xs s k := snd _ _

/-- `(ident a) ⊗ σ(b, c)` on a rank `(i, j, k)` triple. -/
noncomputable def uO : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ P.Ms s (i + (j + k)) :=
  lift (P.q1 s i j k ≫ lift (𝟙 _) 1) (lift (P.q2 s i j k) (P.q3 s i j k) ≫ P.symMs s j k) ≫
    P.tensMs s i (j + k)

/-- `σ(a, c) ⊗ (ident b)` on a rank `(i, j, k)` triple. -/
noncomputable def vO : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ P.Ms s (i + k + j) :=
  lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.symMs s i k) (P.q2 s i j k ≫ lift (𝟙 _) 1) ≫
    P.tensMs s (i + k) j

lemma tX_castR' {a b b' : ℕ} (h : b = b') {W : Over B} (x : W ⟶ P.Xs s a) (y : W ⟶ P.Xs s b) :
    lift x (y ≫ eqToHom (congrArg (fun r => P.Xs s r) h)) ≫ P.tX a b' s =
      (lift x y ≫ P.tX a b s) ≫ eqToHom (congrArg (fun r => P.Xs s r) (by rw [h] : a + b = a + b')) := by
  subst h; simp

lemma uO_act : P.uO s i j k ≫ (P.act (i + (j + k)) s).act =
    (lift (P.q1 s i j k) (lift (P.q3 s i j k) (P.q2 s i j k) ≫ P.tX k j s) ≫ P.tX i (k + j) s) ≫
      eqToHom (congrArg (fun r => P.Xs s r) (by omega : i + (k + j) = i + (j + k))) := by
  rw [uO, Category.assoc, tensMs_act, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc]
  rw [show (P.q1 s i j k ≫ lift (𝟙 _) 1) ≫ (P.act i s).act = P.q1 s i j k by
      rw [Category.assoc, (P.act i s).act_one, Category.comp_id],
    Category.assoc, symMs_act, ← Category.assoc,
    show lift (P.q2 s i j k) (P.q3 s i j k) ≫ lift (snd _ _) (fst _ _) =
      lift (P.q3 s i j k) (P.q2 s i j k) by apply CartesianMonoidalCategory.hom_ext <;> simp,
    ← Category.assoc, P.tX_castR' s (Nat.add_comm k j)]

lemma vO_fst : P.vO s i j k ≫ fst _ _ =
    lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.tX i k s) (P.q2 s i j k) ≫ P.tX (i + k) j s := by
  simp only [vO, tensMs, Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    symMs, Category.comp_id]

lemma hex_hc : P.uO s i j k ≫ (P.act (i + (j + k)) s).act =
    (P.vO s i j k ≫ eqToHom (congrArg (fun r => P.Ms s r) (rankHex i j k))) ≫ fst _ _ := by
  rw [uO_act]
  conv_rhs => rw [Category.assoc, P.Ms_cast_fst s (rankHex i j k), ← Category.assoc, vO_fst]
  have H := P.tX_assoc i k j s (P.q1 s i j k) (P.q3 s i j k) (P.q2 s i j k)
  have H' : lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.tX i k s) (P.q2 s i j k) ≫ P.tX (i + k) j s =
      (lift (P.q1 s i j k) (lift (P.q3 s i j k) (P.q2 s i j k) ≫ P.tX k j s) ≫ P.tX i (k + j) s) ≫
        eqToHom (congrArg (fun r => P.Xs s r) (Nat.add_assoc i k j)).symm := by
    rw [← H]; simp
  rw [H']; simp only [Category.assoc, eqToHom_trans]

end hexagonLaw

section hexagonGlue

lemma symT_pM : P.symT s ≫ P.pM s = pullback.fst _ _ ≫ P.pO s := by
  refine P.decOO_ext s fun i j => ?_
  rw [ιOO_symT_assoc, ι_pM, ιOO_fst_assoc, ι_pO, symMsL]
  exact Over.w (P.symMs s i j)

lemma tensM_pM : P.tensM s ≫ P.pM s = pullback.fst _ _ ≫ P.pM s := by
  refine P.decMM_ext s fun i j => ?_
  rw [ιMM_tensM_assoc, ι_pM, ιMM_fst_assoc, ι_pM, tensMsL]
  exact Over.w (P.tensMs s i j)

/-- The middle-and-last projection `(a, b, c) ↦ (b, c)`. -/
noncomputable abbrev liftMid : P.TQ s ⟶ pullback (P.pO s) (P.pO s) :=
  pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_h2 s)

lemma TQ_ac : (pullback.fst (pullback.fst (P.pO s) (P.pO s) ≫ P.pO s) (P.pO s) ≫
    pullback.fst (P.pO s) (P.pO s)) ≫ P.pO s = pullback.snd _ _ ≫ P.pO s := by
  rw [Category.assoc]; exact pullback.condition

/-- The first-and-last projection `(a, b, c) ↦ (a, c)`. -/
noncomputable abbrev liftAC : P.TQ s ⟶ pullback (P.pO s) (P.pO s) :=
  pullback.lift (f := P.pO s) (g := P.pO s) _ _ (P.TQ_ac s)

lemma A1cond : (pullback.fst _ _ ≫ pullback.fst _ _ ≫ P.identT s : P.TQ s ⟶ _) ≫ P.pM s =
    (P.liftMid s ≫ P.symT s) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, identT_pM, Category.assoc, symT_pM, pullback.lift_fst_assoc,
    Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) pullback.condition

lemma A2cond : (P.liftAC s ≫ P.symT s) ≫ P.pM s =
    (pullback.fst _ _ ≫ pullback.snd _ _ ≫ P.identT s : P.TQ s ⟶ _) ≫ P.pM s := by
  rw [Category.assoc, symT_pM, pullback.lift_fst_assoc]
  conv_rhs => rw [Category.assoc, Category.assoc, identT_pM]
  rw [Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) pullback.condition

/-- `(ident a) ⊗ σ(b, c)` on all-rank triples. -/
noncomputable def A1 : P.TQ s ⟶ P.TM s := pullback.lift _ _ (P.A1cond s) ≫ P.tensM s

/-- `σ(a, c) ⊗ (ident b)` on all-rank triples. -/
noncomputable def A2 : P.TQ s ⟶ P.TM s := pullback.lift _ _ (P.A2cond s) ≫ P.tensM s

lemma ιQ_liftAC (i j k : ℕ) :
    P.ιQ s i j k ≫ P.liftAC s = (lift (P.q1 s i j k) (P.q3 s i j k)).left ≫ P.ιOO s i k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQ_fst_assoc, ιOO_fst, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιQ_snd, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.snd_left]

lemma ιQ_A1 (i j k : ℕ) : P.ιQ s i j k ≫ P.A1 s = (P.uO s i j k).left ≫ P.ιM s (i + (j + k)) := by
  have e : P.ιQ s i j k ≫ pullback.lift _ _ (P.A1cond s) =
      (lift (P.q1 s i j k ≫ lift (𝟙 _) 1) (lift (P.q2 s i j k) (P.q3 s i j k) ≫ P.symMs s j k)).left ≫
        P.ιMM s i (j + k) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ιQ_fst_assoc, ιOO_fst_assoc, ι_identT, Category.assoc,
        ιMM_fst]
      simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ιQ_lift_mid, Category.assoc, ιOO_symT,
        Category.assoc, ιMM_snd, symMsL]
      simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Category.assoc]
  rw [A1, ← Category.assoc, e, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left]
  rfl

lemma ιQ_A2 (i j k : ℕ) : P.ιQ s i j k ≫ P.A2 s = (P.vO s i j k).left ≫ P.ιM s (i + k + j) := by
  have e : P.ιQ s i j k ≫ pullback.lift _ _ (P.A2cond s) =
      (lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.symMs s i k) (P.q2 s i j k ≫ lift (𝟙 _) 1)).left ≫
        P.ιMM s (i + k) j := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ιQ_liftAC, Category.assoc, ιOO_symT,
        Category.assoc, ιMM_fst, symMsL]
      simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ιQ_fst_assoc, ιOO_snd_assoc, ι_identT, Category.assoc,
        ιMM_snd]
      simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.fst_left, Over.snd_left,
        Category.assoc]
  rw [A2, ← Category.assoc, e, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left]
  rfl

lemma A_cond : P.A1 s ≫ P.tgtT s = P.A2 s ≫ P.srcT s := by
  refine P.TQ_ext s fun i j k => ?_
  have hL : P.ιQ s i j k ≫ P.A1 s ≫ P.tgtT s =
      (P.vO s i j k ≫ fst _ _ ≫ eqToHom (congrArg (fun r => P.Xs s r) (rankHex i j k))).left ≫
        P.ιO s (i + (j + k)) := by
    rw [← Category.assoc, ιQ_A1, Category.assoc, ι_tgtT, ← Category.assoc, ← Over.comp_left, hex_hc,
      Category.assoc, P.Ms_cast_fst s (rankHex i j k)]
  have hR : P.ιQ s i j k ≫ P.A2 s ≫ P.srcT s = (P.vO s i j k ≫ fst _ _).left ≫ P.ιO s (i + k + j) := by
    rw [← Category.assoc, ιQ_A2, Category.assoc, ι_srcT, ← Category.assoc, ← Over.comp_left]
  rw [hL, hR, ← P.eqToHom_ιO s (rankHex i j k)]
  simp only [Over.comp_left, Category.assoc]

lemma uO_fst (i j k : ℕ) : P.uO s i j k ≫ fst _ _ =
    lift (P.q1 s i j k) (lift (P.q2 s i j k) (P.q3 s i j k) ≫ P.tX j k s) ≫ P.tX i (j + k) s := by
  simp only [uO, tensMs, Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    symMs, Category.comp_id]

lemma uO_snd (i j k : ℕ) : P.uO s i j k ≫ snd _ _ =
    lift 1 (lift (P.q2 s i j k) (P.q3 s i j k) ≫ P.sig j k s) ≫ P.tG i (j + k) := by
  simp only [uO, tensMs, Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    symMs, comp_one]

lemma vO_snd (i j k : ℕ) : P.vO s i j k ≫ snd _ _ =
    lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.sig i k s) 1 ≫ P.tG (i + k) j := by
  simp only [vO, tensMs, Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    symMs, comp_one]

lemma ιQ_lift_A (i j k : ℕ) :
    P.ιQ s i j k ≫ pullback.lift _ _ (P.A_cond s) =
      (P.pairO s (P.uO s i j k) _ (P.hex_hc s i j k)).left ≫ P.ιC s (i + (j + k)) := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιQ_A1]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ιQ_A2,
      ← P.eqToHom_ιM s (rankHex i j k)]
    simp only [Over.comp_left, Category.assoc]

lemma hex_over (i j k : ℕ) :
    (lift (fst _ _ ≫ P.tX i j s) (snd _ _) ≫ P.symMs s (i + j) k : (P.Xs s i ⊗ P.Xs s j) ⊗ P.Xs s k ⟶ _) ≫
        eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_assoc i j k)) =
      lift (P.uO s i j k ≫ fst _ _) ((P.uO s i j k ≫ snd _ _) *
        ((P.vO s i j k ≫ eqToHom (congrArg (fun r => P.Ms s r) (rankHex i j k))) ≫ snd _ _)) := by
  apply CartesianMonoidalCategory.hom_ext
  · have H := P.tX_assoc i j k s (P.q1 s i j k) (P.q2 s i j k) (P.q3 s i j k)
    rw [lift_fst_snd_comp] at H
    calc _ = lift (fst _ _ ≫ P.tX i j s) (snd _ _) ≫ (P.symMs s (i + j) k ≫ fst _ _) ≫
          eqToHom (congrArg (fun r => P.Xs s r) (Nat.add_assoc i j k)) := by
          rw [Category.assoc, Category.assoc, P.Ms_cast_fst s (Nat.add_assoc i j k), Category.assoc]
      _ = _ := by rw [symMs, lift_fst, lift_fst, uO_fst, ← H]
  · have H := P.hexagon i j k s (P.q1 s i j k) (P.q2 s i j k) (P.q3 s i j k)
    rw [lift_fst_snd_comp] at H
    have e2 : (P.vO s i j k ≫ eqToHom (congrArg (fun r => P.Ms s r) (rankHex i j k))) ≫ snd _ _ =
        lift (lift (P.q1 s i j k) (P.q3 s i j k) ≫ P.sig i k s) 1 ≫ P.tG (i + k) j ≫
          eqToHom (congrArg P.G (rankHex i j k)) := by
      rw [Category.assoc, P.Ms_cast_snd s (rankHex i j k), ← Category.assoc, vO_snd, Category.assoc]
    calc _ = lift (fst _ _ ≫ P.tX i j s) (snd _ _) ≫ (P.symMs s (i + j) k ≫ snd _ _) ≫
          eqToHom (congrArg P.G (Nat.add_assoc i j k)) := by
          rw [Category.assoc, Category.assoc, P.Ms_cast_snd s (Nat.add_assoc i j k), Category.assoc]
      _ = _ := by rw [symMs, lift_snd, lift_snd, uO_snd, e2, H]

/-- The hexagon for the all-rank symmetry,
`σ(a ⊗ b, c) = (1_a ⊗ σ(b, c)) ∘ (σ(a, c) ⊗ 1_b)`. -/
theorem symT_hexagon : pullback.lift _ _ (P.TQ_h1 s) ≫ P.symT s =
    pullback.lift _ _ (P.A_cond s) ≫ P.compT s := by
  refine P.TQ_ext s fun i j k => ?_
  rw [← Category.assoc, ιQ_lift_left, Category.assoc, ιOO_symT, ← Category.assoc (P.ιQ s i j k),
    ιQ_lift_A, Category.assoc, pairO_compT, ← P.eqToHom_ιM s (Nat.add_assoc i j k), ← hex_over,
    symMsL]
  simp only [Over.comp_left, Category.assoc]

end hexagonGlue

section tensorMorUnit

lemma unitM_cond : (P.pM s ≫ P.unitT s ≫ P.identT s) ≫ P.pM s = 𝟙 _ ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, identT_pM, unitT_pO, Category.comp_id, Category.id_comp]

lemma unitM_cond' : 𝟙 _ ≫ P.pM s = (P.pM s ≫ P.unitT s ≫ P.identT s) ≫ P.pM s := (P.unitM_cond s).symm

lemma ιM_lift_unit_left (n : ℕ) :
    P.ιM s n ≫ pullback.lift _ _ (P.unitM_cond s) =
      (lift (toUnit _ ≫ P.pt 0 s ≫ lift (𝟙 _) 1) (𝟙 (P.Ms s n))).left ≫ P.ιMM s 0 n := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, ιMM_fst, ι_pM_assoc, unitT, Category.assoc,
      ι_identT]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.toUnit_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.id_left, Category.id_comp]

lemma ιM_lift_unit_right (n : ℕ) :
    P.ιM s n ≫ pullback.lift _ _ (P.unitM_cond' s) =
      (lift (𝟙 (P.Ms s n)) (toUnit _ ≫ P.pt 0 s ≫ lift (𝟙 _) 1)).left ≫ P.ιMM s n 0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.id_left, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, ιMM_snd, ι_pM_assoc, unitT, Category.assoc,
      ι_identT]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.toUnit_left, Category.assoc]

lemma lift_cast_cast {a b : ℕ} (h : a = b) {W : Over B} (x : W ⟶ P.Xs s a) (g : W ⟶ P.G a) :
    lift (x ≫ eqToHom (congrArg (fun r => P.Xs s r) h)) (g ≫ eqToHom (congrArg P.G h)) =
      lift x g ≫ eqToHom (congrArg (fun r => P.Ms s r) h) := by
  subst h; simp

/-- The identity of the unit is a strict left unit for the tensor of arrows. -/
theorem unit_tensM : pullback.lift _ _ (P.unitM_cond s) ≫ P.tensM s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιM_lift_unit_left, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL,
    ← Over.comp_left, Category.comp_id]
  have e : (lift (toUnit _ ≫ P.pt 0 s ≫ lift (𝟙 _) 1) (𝟙 (P.Ms s n))) ≫ P.tensMs s 0 n =
      eqToHom (congrArg (fun r => P.Ms s r) (Nat.zero_add n).symm) := by
    simp only [tensMs, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
      Category.assoc, Category.comp_id, Category.id_comp]
    rw [P.tX_unit_left, P.tG_unit_left, P.lift_cast_cast s (Nat.zero_add n).symm, lift_fst_snd,
      Category.id_comp]
  rw [e, P.eqToHom_ιM s (Nat.zero_add n).symm]

/-- The identity of the unit is a strict right unit for the tensor of arrows. -/
theorem tensM_unit : pullback.lift _ _ (P.unitM_cond' s) ≫ P.tensM s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ιM_lift_unit_right, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL,
    ← Over.comp_left, Category.comp_id]
  have e : (lift (𝟙 (P.Ms s n)) (toUnit _ ≫ P.pt 0 s ≫ lift (𝟙 _) 1)) ≫ P.tensMs s n 0 = 𝟙 _ := by
    simp only [tensMs, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
      Category.assoc, Category.comp_id, Category.id_comp]
    rw [P.tX_unit_right, P.tG_unit_right]
    exact lift_fst_snd
  rw [e, Over.id_left, Category.id_comp]
  rfl

end tensorMorUnit

section tensorMorAssoc

/-- All-rank triples of arrows. -/
noncomputable abbrev TQM : Scheme.{0} := pullback (pullback.fst (P.pM s) (P.pM s) ≫ P.pM s) (P.pM s)

lemma decMM_hα (ij : ℕ × ℕ) : Sigma.ι (fun ij : ℕ × ℕ => pullback (P.Ms s ij.1).hom (P.Ms s ij.2).hom) ij ≫
    P.decMM s ≫ pullback.fst (P.pM s) (P.pM s) ≫ P.pM s =
      pullback.fst (P.Ms s ij.1).hom (P.Ms s ij.2).hom ≫ (P.Ms s ij.1).hom := by
  obtain ⟨i, j⟩ := ij
  rw [← Category.assoc, P.ι_decMM s i j, ιMM_fst_assoc, ι_pM]

lemma idM_hβ (k : ℕ) : Sigma.ι (fun n => (P.Ms s n).left) k ≫ 𝟙 _ ≫ P.pM s = (P.Ms s k).hom := by
  rw [Category.id_comp, ι_pM]

/-- The component inclusion of rank `(i, j, k)` triples of arrows. -/
noncomputable abbrev ιQM (i j k : ℕ) : ((P.Ms s i ⊗ P.Ms s j) ⊗ P.Ms s k).left ⟶ P.TQM s :=
  pbComp (fun ij : ℕ × ℕ => pullback.fst (P.Ms s ij.1).hom (P.Ms s ij.2).hom ≫ (P.Ms s ij.1).hom)
    (fun n => (P.Ms s n).hom) (P.decMM s) (𝟙 _) (P.decMM_hα s) (P.idM_hβ s) (i, j) k

lemma TQM_ext {W : Scheme.{0}} {u w : P.TQM s ⟶ W} (h : ∀ i j k, P.ιQM s i j k ≫ u = P.ιQM s i j k ≫ w) :
    u = w :=
  pb_ext _ _ (P.decMM s) (𝟙 _) (P.decMM_hα s) (P.idM_hβ s) fun ij k => h ij.1 ij.2 k

@[reassoc] lemma ιQM_fst (i j k : ℕ) :
    P.ιQM s i j k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιMM s i j := by
  rw [pbComp_fst, P.ι_decMM s i j]; rfl

@[reassoc] lemma ιQM_snd (i j k : ℕ) :
    P.ιQM s i j k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιM s k := by
  rw [pbComp_snd, Category.comp_id]; rfl

lemma TQM_h1 : (pullback.fst (pullback.fst (P.pM s) (P.pM s) ≫ P.pM s) (P.pM s) ≫ P.tensM s) ≫ P.pM s =
    pullback.snd _ _ ≫ P.pM s := by
  rw [Category.assoc, tensM_pM]; exact pullback.condition

lemma TQM_h2 : (pullback.fst (pullback.fst (P.pM s) (P.pM s) ≫ P.pM s) (P.pM s) ≫
    pullback.snd (P.pM s) (P.pM s)) ≫ P.pM s = pullback.snd _ _ ≫ P.pM s := by
  rw [Category.assoc, ← pullback.condition (f := P.pM s) (g := P.pM s)]
  exact pullback.condition (f := pullback.fst (P.pM s) (P.pM s) ≫ P.pM s) (g := P.pM s)

lemma TQM_h3 : (pullback.fst (pullback.fst (P.pM s) (P.pM s) ≫ P.pM s) (P.pM s) ≫
    pullback.fst (P.pM s) (P.pM s)) ≫ P.pM s =
      (pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h2 s) ≫ P.tensM s) ≫ P.pM s := by
  rw [Category.assoc (pullback.lift _ _ _), tensM_pM, pullback.lift_fst_assoc, Category.assoc,
    Category.assoc, pullback.condition]

lemma ιQM_lift_left (i j k : ℕ) :
    P.ιQM s i j k ≫ pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h1 s) =
      (lift (fst _ _ ≫ P.tensMs s i j) (snd _ _) : (P.Ms s i ⊗ P.Ms s j) ⊗ P.Ms s k ⟶ _).left ≫
        P.ιMM s (i + j) k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQM_fst_assoc, ιMM_tensM, Category.assoc, ιMM_fst, tensMsL]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιQM_snd, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.snd_left]

lemma ιQM_lift_mid (i j k : ℕ) :
    P.ιQM s i j k ≫ pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h2 s) =
      (lift (fst _ _ ≫ snd _ _) (snd _ _) : (P.Ms s i ⊗ P.Ms s j) ⊗ P.Ms s k ⟶ _).left ≫ P.ιMM s j k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQM_fst_assoc, ιMM_snd, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.snd_left, Over.fst_left,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιQM_snd, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.snd_left]

lemma ιQM_lift_right (i j k : ℕ) :
    P.ιQM s i j k ≫ pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h3 s) =
      (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ P.tensMs s j k) :
        (P.Ms s i ⊗ P.Ms s j) ⊗ P.Ms s k ⟶ _).left ≫ P.ιMM s i (j + k) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιQM_fst_assoc, ιMM_fst, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ιQM_lift_mid, Category.assoc, ιMM_tensM,
      Category.assoc, ιMM_snd, tensMsL]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Category.assoc]

lemma tensMs_assoc (i j k : ℕ) :
    (lift (fst _ _ ≫ P.tensMs s i j) (snd _ _) ≫ P.tensMs s (i + j) k : (P.Ms s i ⊗ P.Ms s j) ⊗ P.Ms s k ⟶ _) ≫
        eqToHom (congrArg (fun r => P.Ms s r) (Nat.add_assoc i j k)) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ P.tensMs s j k) ≫ P.tensMs s i (j + k) := by
  apply CartesianMonoidalCategory.hom_ext
  · have H := P.tX_assoc i j k s (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (snd ((P.Ms s i ⊗ P.Ms s j)) (P.Ms s k) ≫ fst _ _)
    rw [Category.assoc, P.Ms_cast_fst s (Nat.add_assoc i j k)]
    simp only [tensMs, Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      comp_lift] at H ⊢
    exact H
  · have H := P.tG_assoc i j k (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)
      (snd ((P.Ms s i ⊗ P.Ms s j)) (P.Ms s k) ≫ snd _ _)
    rw [Category.assoc, P.Ms_cast_snd s (Nat.add_assoc i j k)]
    simp only [tensMs, Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      comp_lift] at H ⊢
    exact H

/-- The tensor of arrows is strictly
associative. -/
theorem tensM_assoc : pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h1 s) ≫ P.tensM s =
    pullback.lift (f := P.pM s) (g := P.pM s) _ _ (P.TQM_h3 s) ≫ P.tensM s := by
  refine P.TQM_ext s fun i j k => ?_
  rw [← Category.assoc, ιQM_lift_left, Category.assoc, ιMM_tensM, ← Category.assoc (P.ιQM s i j k),
    ιQM_lift_right, Category.assoc, ιMM_tensM, ← P.eqToHom_ιM s (Nat.add_assoc i j k), tensMsL,
    tensMsL]
  simp only [← Category.assoc, ← Over.comp_left]
  rw [tensMs_assoc]

end tensorMorAssoc

section interchange

/-- The structure map of composable pairs. -/
noncomputable abbrev pC : pullback (P.tgtT s) (P.srcT s) ⟶ B := pullback.fst _ _ ≫ P.pM s

/-- Pairs of composable pairs. -/
noncomputable abbrev DC : Scheme.{0} := pullback (P.pC s) (P.pC s)

lemma decC_hα (n : ℕ) : Sigma.ι (fun n => P.CL s n) n ≫ P.decC s ≫ P.pC s = (P.Cn s n).hom := by
  rw [← Category.assoc, P.ι_decC s n, ιC_fst_assoc, ι_pM]; rfl

/-- The component inclusion of rank `(i, j)` pairs of composable pairs. -/
noncomputable abbrev ιCC (i j : ℕ) : (P.Cn s i ⊗ P.Cn s j).left ⟶ P.DC s :=
  pbComp (fun n => (P.Cn s n).hom) (fun n => (P.Cn s n).hom) (P.decC s) (P.decC s) (P.decC_hα s)
    (P.decC_hα s) i j

lemma DC_ext {W : Scheme.{0}} {u w : P.DC s ⟶ W} (h : ∀ i j, P.ιCC s i j ≫ u = P.ιCC s i j ≫ w) :
    u = w :=
  pb_ext _ _ (P.decC s) (P.decC s) (P.decC_hα s) (P.decC_hα s) h

@[reassoc] lemma ιCC_fst (i j : ℕ) :
    P.ιCC s i j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.ιC s i := by
  rw [pbComp_fst]; exact congrArg (pullback.fst _ _ ≫ ·) (P.ι_decC s i)

@[reassoc] lemma ιCC_snd (i j : ℕ) :
    P.ιCC s i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ P.ιC s j := by
  rw [pbComp_snd]; exact congrArg (pullback.snd _ _ ≫ ·) (P.ι_decC s j)

lemma compT_pM : P.compT s ≫ P.pM s = pullback.fst _ _ ≫ P.pM s := by
  have h := congrArg (· ≫ P.pO s) (P.compT_srcT s)
  simpa only [Category.assoc, srcT_pO] using h

lemma sndC_pM : pullback.snd (P.tgtT s) (P.srcT s) ≫ P.pM s = pullback.fst _ _ ≫ P.pM s := by
  have h := congrArg (· ≫ P.pO s) (pullback.condition (f := P.tgtT s) (g := P.srcT s))
  simpa only [Category.assoc, srcT_pO, tgtT_pO] using h.symm

lemma IL_cond : (pullback.fst (P.pC s) (P.pC s) ≫ P.compT s) ≫ P.pM s =
    (pullback.snd (P.pC s) (P.pC s) ≫ P.compT s) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, compT_pM]; exact pullback.condition

lemma FF_cond : (pullback.fst (P.pC s) (P.pC s) ≫ pullback.fst _ _) ≫ P.pM s =
    (pullback.snd (P.pC s) (P.pC s) ≫ pullback.fst _ _) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc]; exact pullback.condition

lemma SS_cond : (pullback.fst (P.pC s) (P.pC s) ≫ pullback.snd _ _) ≫ P.pM s =
    (pullback.snd (P.pC s) (P.pC s) ≫ pullback.snd _ _) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, sndC_pM]; exact pullback.condition

/-- The pair of first arrows. -/
noncomputable abbrev FF : P.DC s ⟶ pullback (P.pM s) (P.pM s) := pullback.lift _ _ (P.FF_cond s)

/-- The pair of second arrows. -/
noncomputable abbrev SS : P.DC s ⟶ pullback (P.pM s) (P.pM s) := pullback.lift _ _ (P.SS_cond s)

lemma IR_cond : (P.FF s ≫ P.tensM s) ≫ P.tgtT s = (P.SS s ≫ P.tensM s) ≫ P.srcT s := by
  rw [Category.assoc, Category.assoc, tensM_tgtT, tensM_srcT, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [pullback.condition (f := P.tgtT s) (g := P.srcT s)]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [pullback.condition (f := P.tgtT s) (g := P.srcT s)]

lemma ιCC_IL (i j : ℕ) :
    P.ιCC s i j ≫ pullback.lift _ _ (P.IL_cond s) =
      (lift (fst _ _ ≫ P.compRank s i) (snd _ _ ≫ P.compRank s j) :
        P.Cn s i ⊗ P.Cn s j ⟶ P.Ms s i ⊗ P.Ms s j).left ≫ P.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιCC_fst_assoc, ιC_compT, Category.assoc, ιMM_fst, compL]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιCC_snd_assoc, ιC_compT, Category.assoc, ιMM_snd, compL]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

lemma ιCC_FF (i j : ℕ) :
    P.ιCC s i j ≫ P.FF s = (lift (fst _ _ ≫ P.a1 s i) (snd _ _ ≫ P.a1 s j) :
        P.Cn s i ⊗ P.Cn s j ⟶ P.Ms s i ⊗ P.Ms s j).left ≫ P.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιCC_fst_assoc, ιC_fst, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, a1,
      Over.homMk_left, Category.assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, ιCC_snd_assoc, ιC_fst, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, a1,
      Over.homMk_left, Category.assoc]

lemma ιCC_SS (i j : ℕ) :
    P.ιCC s i j ≫ P.SS s = (lift (fst _ _ ≫ P.a2 s i) (snd _ _ ≫ P.a2 s j) :
        P.Cn s i ⊗ P.Cn s j ⟶ P.Ms s i ⊗ P.Ms s j).left ≫ P.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιCC_fst_assoc, ιC_snd, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, a2,
      Over.homMk_left, Category.assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, ιCC_snd_assoc, ιC_snd, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, a2,
      Over.homMk_left, Category.assoc]

lemma IR_hc (i j : ℕ) :
    (lift (fst _ _ ≫ P.a1 s i) (snd _ _ ≫ P.a1 s j) ≫ P.tensMs s i j : P.Cn s i ⊗ P.Cn s j ⟶ _) ≫
        (P.act (i + j) s).act =
      (lift (fst _ _ ≫ P.a2 s i) (snd _ _ ≫ P.a2 s j) ≫ P.tensMs s i j) ≫ fst _ _ := by
  rw [Category.assoc, tensMs_act, Category.assoc, tensMs, lift_fst, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [lift_fst, lift_snd, comp_lift, lift_fst_assoc, lift_snd_assoc, Category.assoc, P.a1_act]

lemma ιCC_IR (i j : ℕ) :
    P.ιCC s i j ≫ pullback.lift _ _ (P.IR_cond s) =
      (P.pairO s _ _ (P.IR_hc s i j)).left ≫ P.ιC s (i + j) := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ιCC_FF, Category.assoc,
      ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ιCC_SS, Category.assoc,
      ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left]

lemma interchange_rank (i j : ℕ) :
    (lift (fst _ _ ≫ P.compRank s i) (snd _ _ ≫ P.compRank s j) : P.Cn s i ⊗ P.Cn s j ⟶ _) ≫
        P.tensMs s i j =
      lift ((lift (fst _ _ ≫ P.a1 s i) (snd _ _ ≫ P.a1 s j) ≫ P.tensMs s i j) ≫ fst _ _)
        (((lift (fst _ _ ≫ P.a1 s i) (snd _ _ ≫ P.a1 s j) ≫ P.tensMs s i j) ≫ snd _ _) *
          ((lift (fst _ _ ≫ P.a2 s i) (snd _ _ ≫ P.a2 s j) ≫ P.tensMs s i j) ≫ snd _ _)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [tensMs, compRank, Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, comp_lift]
  · simp only [tensMs, compRank, Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, comp_lift, comp_mul]
    exact P.tG_mul i j _ _ _ _

/-- The tensor of arrows preserves composition
(the interchange law). -/
theorem tensM_compT : pullback.lift _ _ (P.IL_cond s) ≫ P.tensM s =
    pullback.lift _ _ (P.IR_cond s) ≫ P.compT s := by
  refine P.DC_ext s fun i j => ?_
  rw [← Category.assoc, ιCC_IL, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left,
    ← Category.assoc, ιCC_IR, Category.assoc, pairO_compT, interchange_rank]

end interchange

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
