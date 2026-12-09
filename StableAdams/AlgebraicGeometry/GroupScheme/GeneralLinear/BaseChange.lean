module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.ConeProduct
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the general linear group schemes and of their actions
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' T : Scheme.{0}} (b : B' ⟶ B) (n : ℕ)

/-- The base-change map of matrix spaces. -/
noncomputable abbrev bcMat : MatSp B' n ⟶ MatSp B n := AffineSpace.map (Fin n × Fin n) b

lemma bcMat_isPullback : IsPullback (bcMat b n) (MatSp B' n ↘ B') (MatSp B n ↘ B) b :=
  AffineSpace.isPullback_map b

variable {b n} in
lemma matOf_bcMat (g : T ⟶ MatSp B' n) : matOf (g ≫ bcMat b n) = matOf g := by
  ext i j
  simp only [matOf, univMat, Matrix.map_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg _ (AffineSpace.map_appTop_coord b (i, j))

lemma bcMat_det : (bcMat b n).appTop (univMat B n).det = (univMat B' n).det := by
  rw [← matOf_det, ← Category.id_comp (bcMat b n), matOf_bcMat, matOf_det]
  rfl

lemma preimage_glOpens : bcMat b n ⁻¹ᵁ glOpens B n = glOpens B' n := by
  rw [glOpens, glOpens, Scheme.preimage_basicOpen]
  exact congrArg _ (bcMat_det b n)

/-- The base-change map of general linear groups. -/
noncomputable def bcGL : (glOpens B' n : Scheme.{0}) ⟶ (glOpens B n : Scheme.{0}) :=
  IsOpenImmersion.lift (glOpens B n).ι ((glOpens B' n).ι ≫ bcMat b n) (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    rintro _ ⟨x, hx, rfl⟩
    rw [← preimage_glOpens b n] at hx
    exact hx)

@[reassoc] lemma bcGL_ι : bcGL b n ≫ (glOpens B n).ι = (glOpens B' n).ι ≫ bcMat b n :=
  IsOpenImmersion.lift_fac _ _ _

lemma bcGL_str : bcGL b n ≫ glStr B n = glStr B' n ≫ b := by
  rw [glStr, glStr, ← Category.assoc, bcGL_ι, Category.assoc, AffineSpace.map_over, Category.assoc]

/-- `G_n` over `B'` is the base change of `G_n`
over `B`. -/
lemma bcGL_isPullback : IsPullback (bcGL b n) (glStr B' n) (glStr B n) b := by
  have h₁ : IsPullback (bcGL b n) (glOpens B' n).ι (glOpens B n).ι (bcMat b n) :=
    IsOpenImmersion.isPullback _ _ _ _ (bcGL_ι b n).symm (by
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, preimage_glOpens])
  exact h₁.paste_vert (bcMat_isPullback b n)

variable {b n}

/-- Maps into `G_n` are determined by their structure map and their matrix. -/
lemma gl_ext {u w : T ⟶ (glOpens B n : Scheme.{0})} (h₁ : u ≫ glStr B n = w ≫ glStr B n)
    (h₂ : matOf (u ≫ (glOpens B n).ι) = matOf (w ≫ (glOpens B n).ι)) : u = w := by
  rw [← cancel_mono (glOpens B n).ι]
  apply AffineSpace.hom_ext
  · simpa only [glStr, Category.assoc] using h₁
  · intro k
    have := congrFun (congrFun h₂ k.1) k.2
    simpa only [matOf, univMat, Matrix.map_apply] using this

/-- The matrix of a point of `G_n`. -/
lemma matOf_glEquiv {S : Over B} (g : S ⟶ GLn B n) :
    ((glEquiv S g : GL (Fin n) Γ(S.left, ⊤)) : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) =
      matOf (g.left ≫ (glOpens B n).ι) := rfl

/-- The unit of `G_n` is the identity matrix. -/
lemma matOf_glE : matOf (glE B n ≫ (glOpens B n).ι) = 1 := by
  have h := glEquiv_one (B := B) (n := n) (T := 𝟙_ (Over B))
  rw [Subsingleton.elim (toUnit (𝟙_ (Over B))) (𝟙 _), Category.id_comp] at h
  exact congrArg Units.val h

/-- Multiplication of `G_n` multiplies matrices. -/
lemma matOf_glM (u v : T ⟶ (glOpens B n : Scheme.{0})) (h : u ≫ glStr B n = v ≫ glStr B n) :
    matOf (pullback.lift u v h ≫ glM B n ≫ (glOpens B n).ι) =
      matOf (u ≫ (glOpens B n).ι) * matOf (v ≫ (glOpens B n).ι) := by
  have := glEquiv_mul (B := B) (n := n) (T := Over.mk (u ≫ glStr B n))
    (Over.homMk u rfl) (Over.homMk v h.symm)
  have e := congrArg Units.val this
  simp only [Units.val_mul, matOf_glEquiv, Over.comp_left, Over.homMk_left, Over.lift_left,
    Category.assoc] at e
  exact e

variable (b n)

/-- The unit section of `G_n` commutes with base
change. -/
lemma glE_bc : glE B' n ≫ bcGL b n = b ≫ glE B n := by
  apply gl_ext
  · rw [Category.assoc, bcGL_str, ← Category.assoc, glE_str, Category.id_comp, Category.assoc,
      glE_str, Category.comp_id]
  · rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat, matOf_glE, Category.assoc,
      matOf_comp, matOf_glE, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The multiplication of `G_n` commutes with base
change. -/
lemma glM_bc :
    glM B' n ≫ bcGL b n =
      pullback.map _ _ _ _ (bcGL b n) (bcGL b n) b (bcGL_str b n).symm (bcGL_str b n).symm ≫
        glM B n := by
  have hpb : pullback.map _ _ _ _ (bcGL b n) (bcGL b n) b (bcGL_str b n).symm (bcGL_str b n).symm =
      pullback.lift (pullback.fst _ _ ≫ bcGL b n) (pullback.snd _ _ ≫ bcGL b n)
        (by rw [Category.assoc, Category.assoc, bcGL_str, ← Category.assoc,
          pullback.condition, Category.assoc]) :=
    pullback.hom_ext (by simp only [pbMap_fst, pullback.lift_fst])
      (by simp only [pbMap_snd, pullback.lift_snd])
  rw [hpb]
  apply gl_ext
  · conv_lhs => rw [Category.assoc, bcGL_str, ← Category.assoc, glM_str, Category.assoc]
    conv_rhs => rw [Category.assoc, glM_str, pullback.lift_fst_assoc, Category.assoc, bcGL_str]
  · rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat, Category.assoc,
      matOf_glM, Category.assoc, Category.assoc, bcGL_ι, ← Category.assoc,
      ← Category.assoc (pullback.snd _ _), matOf_bcMat, matOf_bcMat]
    have e1 := matOf_glM (B := B') (n := n) (pullback.fst (glStr B' n) (glStr B' n))
      (pullback.snd _ _) pullback.condition
    rw [pullback.lift_fst_snd, Category.id_comp] at e1
    exact e1

variable {b n} in
/-- Coordinates of the row action through matrices. -/
lemma cd_actA_mat (V : T ⟶ AffA B n) (g : T ⟶ (GLn B n).left) (h : V ≫ pA B n = g ≫ glStr B n) :
    cd (pullback.lift V g h ≫ actA B n) = Matrix.vecMul (cd V) (matOf (g ≫ (glOpens B n).ι)) :=
  cd_actA V g h

/-- The row action of `G_n` on `A_n` commutes with base
change. -/
lemma actA_bc :
    actA B' n ≫ bcA b n =
      pullback.map _ _ _ _ (bcA b n) (bcGL b n) b (bcA_over b n).symm (bcGL_str b n).symm ≫
        actA B n := by
  have hpb : pullback.map _ _ _ _ (bcA b n) (bcGL b n) b (bcA_over b n).symm (bcGL_str b n).symm =
      pullback.lift (pullback.fst (pA B' n) (glStr B' n) ≫ bcA b n)
        (pullback.snd _ _ ≫ bcGL b n) (by
          rw [Category.assoc, Category.assoc, bcA_over, bcGL_str, ← Category.assoc,
            pullback.condition, Category.assoc]) :=
    pullback.hom_ext (by simp only [pbMap_fst, pullback.lift_fst])
      (by simp only [pbMap_snd, pullback.lift_snd])
  rw [hpb]
  apply aff_ext
  · conv_lhs => rw [Category.assoc, bcA_over, ← Category.assoc, actA_over, Category.assoc]
    conv_rhs => rw [Category.assoc, actA_over, pullback.lift_fst_assoc, Category.assoc, bcA_over]
  · have e1 := cd_actA_mat (B := B') (n := n) (pullback.fst (pA B' n) (glStr B' n))
      (pullback.snd _ _) pullback.condition
    rw [pullback.lift_fst_snd, Category.id_comp] at e1
    rw [cd_bcA, e1, cd_actA_mat, cd_bcA, Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat]

/-- The induced action on `U_n` commutes with base change. -/
lemma actU_bc :
    actU B' n ≫ bcU b n =
      pullback.map _ _ _ _ (bcU b n) (bcGL b n) b (bcU_over b n).symm (bcGL_str b n).symm ≫
        actU B n := by
  rw [← cancel_mono (puncturedOpens B n).ι]
  simp only [Category.assoc, bcU_ι, actU_ι]
  rw [← Category.assoc, actU_ι, Category.assoc, actA_bc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pbMap_fst, pbMap_fst_assoc, bcU_ι]
  · simp only [Category.assoc, pbMap_snd, pbMap_snd_assoc, Category.comp_id, Category.id_comp]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

section coneActBc

variable {B B' U V U' V' G G' T : Scheme.{0}} {pU : U ⟶ B} {pV : V ⟶ B} {pU' : U' ⟶ B'}
  {pV' : V' ⟶ B'} {pG : G ⟶ B} {pG' : G' ⟶ B'} {aU : pullback pU pG ⟶ U}
  {aV : pullback pV pG ⟶ V} {aU' : pullback pU' pG' ⟶ U'} {aV' : pullback pV' pG' ⟶ V'}
  {b : B' ⟶ B} {gU : U' ⟶ U} {gV : V' ⟶ V} {gG : G' ⟶ G}
  (hU : gU ≫ pU = pU' ≫ b) (hV : gV ≫ pV = pV' ≫ b) (hG : gG ≫ pG = pG' ≫ b)
  (haU : aU' ≫ gU = pullback.map _ _ _ _ gU gG b hU.symm hG.symm ≫ aU)
  (haV : aV' ≫ gV = pullback.map _ _ _ _ gV gG b hV.symm hG.symm ≫ aV)

include hU hV in
lemma coneStrApp_bc (s : SimplexCategory) :
    coneBcApp b gU gV s ≫ coneStrApp pU pV s = coneStrApp pU' pV' s ≫ b := by
  apply coprod.hom_ext
  · simp only [coneBcApp, coneStrApp, coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc,
      Category.comp_id, Category.id_comp]
  apply coprod.hom_ext
  · simp only [coneBcApp, coneStrApp, coprod.inr_map_assoc, coprod.inl_map_assoc, coprod.inr_desc,
      coprod.inl_desc, coprod.inr_desc_assoc, coprod.inl_desc_assoc, hV]
  · apply Sigma.hom_ext; intro a
    simp only [coneBcApp, coneStrApp, coprod.inr_map_assoc, Sigma.ι_map_assoc, coprod.inr_desc,
      Sigma.ι_desc, coprod.inr_desc_assoc, Sigma.ι_desc_assoc, hU]

include haU haV in
/-- Cone actions commute with base
change. -/
theorem coneAct_bc (s : SimplexCategory) :
    coneAct pU' pV' pG' aU' aV' s ≫ coneBcApp b gU gV s =
      pullback.map _ _ _ _ (coneBcApp b gU gV s) gG b (coneStrApp_bc hU hV s).symm hG.symm ≫
        coneAct pU pV pG aU aV s := by
  refine coneAct_pb_ext pU' pV' pG' (s := s) ?_ ?_ ?_
  · intro T x₀ k hk
    rw [reassoc_of% (coneAct_base pU' pV' pG' aU' aV' s x₀ k hk), lift_pbMap_assoc,
      liftEq (show (x₀ ≫ coprod.inl) ≫ coneBcApp b gU gV s = (x₀ ≫ b) ≫ coprod.inl by
        simp only [coneBcApp, Category.assoc, coprod.inl_map]) rfl,
      coneAct_base _ _ _ _ _ s _ _ (by rw [hk, Category.assoc, Category.assoc, hG])]
    simp only [coneBcApp, Category.assoc, coprod.inl_map]
  · intro T x k hx
    rw [reassoc_of% (coneAct_V pU' pV' pG' aU' aV' s x k hx), lift_pbMap_assoc,
      liftEq (show (x ≫ coprod.inl ≫ coprod.inr) ≫ coneBcApp b gU gV s =
        (x ≫ gV) ≫ coprod.inl ≫ coprod.inr by
          simp only [coneBcApp, Category.assoc, coprod.inr_map, coprod.inl_map_assoc]) rfl,
      coneAct_V _ _ _ _ _ s _ _ (by rw [Category.assoc, hV, ← Category.assoc, hx,
        Category.assoc, Category.assoc, hG])]
    simp only [coneBcApp, Category.assoc, coprod.inr_map, coprod.inl_map_assoc]
    rw [← Category.assoc aV', haV, Category.assoc, lift_pbMap_assoc]
  · intro T a x k hx
    rw [reassoc_of% (coneAct_U pU' pV' pG' aU' aV' s a x k hx), lift_pbMap_assoc,
      liftEq (show (x ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr ≫ coprod.inr) ≫
        coneBcApp b gU gV s = (x ≫ gU) ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫
          coprod.inr by
          simp only [coneBcApp, Category.assoc, coprod.inr_map, coprod.inr_map_assoc,
            Sigma.ι_map_assoc]) rfl,
      coneAct_U _ _ _ _ _ s a _ _ (by rw [Category.assoc, hU, ← Category.assoc, hx,
        Category.assoc, Category.assoc, hG])]
    simp only [coneBcApp, Category.assoc, coprod.inr_map, coprod.inr_map_assoc, Sigma.ι_map_assoc]
    rw [← Category.assoc aU', haU, Category.assoc, lift_pbMap_assoc]

end coneActBc

variable {B B' : Scheme.{0}} (b : B' ⟶ B) (n : ℕ)

/-- The coordinate action of `G_n` on
`D^n` commutes with base change, in every degree. -/
theorem actD_bc (s : SimplexCategory) :
    actD B' n s ≫ bcDT b s n =
      pullback.map _ _ _ _ (bcDT b s n) (bcGL b n) b
        (coneStrApp_bc (bcU_over b n) (bcA_over b n) s).symm (bcGL_str b n).symm ≫ actD B n s :=
  coneAct_bc (bcU_over b n) (bcA_over b n) (bcGL_str b n) (actU_bc b n) (actA_bc b n) s

end StableAdams.AlgebraicPermutativeCategories
