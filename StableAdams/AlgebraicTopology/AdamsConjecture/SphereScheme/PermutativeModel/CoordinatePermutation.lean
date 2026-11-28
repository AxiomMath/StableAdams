module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.PermutationMatrix
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.ConeAction
public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashQuotientAssociator
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedD
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate permutations of `Dⁿ` and permutation matrices

Support for the `(D, GL)` permutative model: the coordinate
permutation maps `permApp e` of `Dⁿ` compose as bijections, the identity bijection acts as the
identity, and the action of the permutation-matrix point `M_π` of `GL_n` is `permApp π`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}} {s : SimplexCategory}

lemma reA_refl (n : ℕ) : reA B (Equiv.refl (Fin n)) = 𝟙 _ := by
  refine aff_ext (by rw [reA_over, Category.id_comp]) ?_
  have := cd_reA (𝟙 (AffA B n)) (Equiv.refl (Fin n))
  rw [Category.id_comp] at this
  rw [this]; rfl

lemma reA_trans {m n p : ℕ} (e : Fin n ≃ Fin m) (e' : Fin p ≃ Fin n) :
    reA B (e'.trans e) = reA B e ≫ reA B e' := by
  refine aff_ext (by rw [reA_over, Category.assoc, reA_over, reA_over]) ?_
  have h1 := cd_reA (𝟙 (AffA B m)) (e'.trans e)
  have h2 := cd_reA (𝟙 (AffA B m)) e
  have h3 := cd_reA (reA B e) e'
  rw [Category.id_comp] at h1 h2
  rw [h1, h3, h2]; rfl

lemma reU_refl (n : ℕ) : reU B (Equiv.refl (Fin n)) = 𝟙 _ :=
  U_ext (by rw [reU_ι, reA_refl, Category.comp_id, Category.id_comp])

lemma reU_trans {m n p : ℕ} (e : Fin n ≃ Fin m) (e' : Fin p ≃ Fin n) :
    reU B (e'.trans e) = reU B e ≫ reU B e' :=
  U_ext (by rw [reU_ι, reA_trans, Category.assoc, reU_ι, reU_ι_assoc])

lemma permApp_ext {n : ℕ} {W : Scheme.{0}} {u w : DTarget B n s ⟶ W}
    (h₀ : coprod.inl ≫ u = coprod.inl ≫ w)
    (hA : ∀ {P : Scheme.{0}} (x : P ⟶ AffA B n), KA n s x ≫ u = KA n s x ≫ w)
    (hU : ∀ {P : Scheme.{0}} (a : Mixed s) (x : P ⟶ AffU B n), KU n a.1 x ≫ u = KU n a.1 x ≫ w) :
    u = w := by
  have := cone_pure_ext (𝟙 (DTarget B n s)) (u := u) (w := w)
    (fun q b hb => by rw [Category.comp_id] at hb; rw [hb, Category.assoc, Category.assoc, h₀])
    (fun q x hx => by
      rw [Category.comp_id] at hx
      have := hA x
      rw [hx]
      simpa only [KA, inA, Category.assoc] using this)
    (fun q a x hx => by
      rw [Category.comp_id] at hx
      have := hU a x
      rw [← inU_inr_KU] at this
      rw [hx]
      simpa only [inU, Category.assoc] using this)
  simpa using this

lemma permApp_refl (n : ℕ) (s : SimplexCategory) :
    permApp (B := B) (Equiv.refl (Fin n)) s = 𝟙 _ := by
  apply permApp_ext
  · rw [permApp, coneHomApp, coprod.inl_desc, Category.comp_id]
  · intro P x; rw [KA_permApp, reA_refl, Category.comp_id, Category.comp_id]
  · intro P a x; rw [KU_permApp, reU_refl, Category.comp_id, Category.comp_id]

lemma permApp_trans {m n p : ℕ} (e : Fin n ≃ Fin m) (e' : Fin p ≃ Fin n) (s : SimplexCategory) :
    permApp (B := B) e s ≫ permApp e' s = permApp (e'.trans e) s := by
  apply permApp_ext
  · simp only [permApp, coneHomApp, coprod.inl_desc_assoc, coprod.inl_desc]
  · intro P x; rw [KA_permApp_assoc, KA_permApp, KA_permApp, reA_trans, Category.assoc]
  · intro P a x; rw [KU_permApp_assoc, KU_permApp, KU_permApp, reU_trans, Category.assoc]

section permPt

variable {n : ℕ} (π : Equiv.Perm (Fin n))

lemma permPt_str : (permPt (B := B) π).left ≫ glStr B n = 𝟙 B := Over.w (permPt π)

lemma actA_permPt (x : T ⟶ AffA B n) :
    pullback.lift x ((x ≫ pA B n) ≫ (permPt π).left)
        (by rw [Category.assoc, permPt_str, Category.comp_id]) ≫ actA B n = x ≫ reA B π := by
  refine aff_ext (by rw [Category.assoc, actA_over, pullback.lift_fst_assoc, Category.assoc,
    reA_over]) ?_
  rw [cd_actA, cd_reA]
  have hw : ((x ≫ pA B n) ≫ (permPt π).left) ≫ (GLn B n).hom = (Over.mk (x ≫ pA B n)).hom := by
    rw [Category.assoc]
    exact (congrArg (fun f => (x ≫ pA B n) ≫ f) (permPt_str π)).trans (Category.comp_id _)
  have e : (Over.homMk ((x ≫ pA B n) ≫ (permPt π).left) hw : Over.mk (x ≫ pA B n) ⟶ GLn B n) =
      toUnit (Over.mk (x ≫ pA B n)) ≫ permPt π := by
    ext1; rw [Over.comp_left, Over.toUnit_left]; rfl
  rw [e, glEquiv_permPt, vecMul_monoMat_one]

lemma actU_permPt (x : T ⟶ AffU B n) :
    pullback.lift x ((x ≫ pU B n) ≫ (permPt π).left)
        (by rw [Category.assoc, permPt_str, Category.comp_id]) ≫ actU B n = x ≫ reU B π := by
  apply U_ext
  rw [Category.assoc, actU_ι, lift_pbMap_assoc]
  conv_rhs => rw [Category.assoc, reU_ι]
  have h := actA_permPt π (x ≫ (puncturedOpens B n).ι)
  refine (congrArg (· ≫ actA B n) (liftEq rfl ?_ _)).trans (h.trans (Category.assoc _ _ _))
  erw [Category.comp_id]

variable (s) in
/-- The action of the permutation point, as a function of the point. -/
noncomputable def actPermF {P : Scheme.{0}} (c : P ⟶ DTarget B n s) : P ⟶ DTarget B n s :=
  pullback.lift c ((c ≫ splitStr (σD B n s)) ≫ (permPt π).left)
    (by rw [Category.assoc, permPt_str, Category.comp_id]) ≫ actD B n s

lemma actPermF_congr {P : Scheme.{0}} {c c' : P ⟶ DTarget B n s} (h : c = c') :
    actPermF s π c = actPermF s π c' := by subst h; rfl

lemma actPermF_comp {P Q : Scheme.{0}} (q : Q ⟶ P) (c : P ⟶ DTarget B n s) :
    q ≫ actPermF s π c = actPermF s π (q ≫ c) := by
  rw [actPermF, actPermF, ← Category.assoc, comp_pullbackLift]
  exact congrArg (· ≫ actD B n s) (liftEq rfl (by simp only [Category.assoc]) _)

/-- The permutation-matrix point `M_π` acts on `Dⁿ` by the coordinate permutation `permApp π`. -/
theorem actD_permPt (c : T ⟶ DTarget B n s) : actPermF s π c = c ≫ permApp π s := by
  apply cone_pure_ext c
  · intro P q b hb
    rw [actPermF_comp, actPermF_congr π hb, ← Category.assoc, hb, Category.assoc,
      permApp, coneHomApp, coprod.inl_desc, actPermF]
    exact actD_inl b _ (by rw [Category.assoc, permPt_str, Category.comp_id, Category.assoc,
      inl_splitStr, Category.comp_id])
  · intro P q x hx
    have hx' : q ≫ c = KA n s x := hx
    rw [actPermF_comp, actPermF_congr π hx', ← Category.assoc, hx', KA_permApp, actPermF]
    rw [liftEq rfl (show (KA n s x ≫ splitStr (σD B n s)) ≫ (permPt π).left =
      (x ≫ pA B n) ≫ (permPt π).left by rw [KA_str]) _,
      actD_KA x _ (by rw [Category.assoc, permPt_str, Category.comp_id]), actA_permPt]
  · intro P q a x hx
    have hx' : q ≫ c = KU n a.1 x := by rw [hx, ← inU_inr_KU]; simp only [inU, Category.assoc]
    rw [actPermF_comp, actPermF_congr π hx', ← Category.assoc, hx', KU_permApp, actPermF]
    rw [liftEq rfl (show (KU n a.1 x ≫ splitStr (σD B n s)) ≫ (permPt π).left =
      (x ≫ pU B n) ≫ (permPt π).left by rw [KU_str]) _,
      actD_KU a.1 x _ (by rw [Category.assoc, permPt_str, Category.comp_id]), actU_permPt]

end permPt

section assoc

variable {i j k : ℕ}

lemma lift_fibAssocC' {P X' Y' Z' : Scheme.{0}} {pX : X' ⟶ B} {pY : Y' ⟶ B} {pZ : Z' ⟶ B}
    (x : P ⟶ B ⨿ X') (y : P ⟶ B ⨿ Y') (z : P ⟶ B ⨿ Z') (h₁ : x ≫ splitStr pX = y ≫ splitStr pY)
    (h₂ : y ≫ splitStr pY = z ≫ splitStr pZ) (h₃) (h₄) :
    pullback.lift (pullback.lift x y h₁) z h₃ ≫ fibAssocC pX pY pZ =
      pullback.lift x (pullback.lift y z h₂) h₄ := by
  apply pullback.hom_ext
  · erw [Category.assoc, fibAssocC_fst, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
  · apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, fibAssocC_snd_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst]
    · erw [Category.assoc, Category.assoc, fibAssocC_snd_snd, pullback.lift_snd,
        Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd]

/-- Associativity of the cone product on points. -/
lemma coneProd_assoc_pt (x : T ⟶ DTarget B i s) (y : T ⟶ DTarget B j s) (z : T ⟶ DTarget B k s)
    (hxy : x ≫ splitStr (σD B i s) = y ≫ splitStr (σD B j s))
    (hyz : y ≫ splitStr (σD B j s) = z ≫ splitStr (σD B k s)) (h₁) (h₂) :
    pullback.lift (f := splitStr (σD B (i + j) s)) (g := splitStr (σD B k s))
        (pullback.lift x y hxy ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) z h₁ ≫
      smashQ (σD B (i + j) s) (σD B k s) ≫ coneProdApp s =
    pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B (j + k) s)) x
        (pullback.lift y z hyz ≫ smashQ (σD B j s) (σD B k s) ≫ coneProdApp s) h₂ ≫
      smashQ (σD B i s) (σD B (j + k) s) ≫ coneProdApp s ≫ permApp (finCongr (Nat.add_assoc i j k)) s := by
  have H := pullback.lift (pullback.lift x y hxy) z (by erw [pullback.lift_fst_assoc]; exact hxy.trans hyz) ≫=
    coneProdFib_assoc_app (B := B) i j k s
  rw [lift_pbMap_assoc] at H
  conv_rhs at H => rw [← Category.assoc, lift_fibAssocC' x y z hxy hyz _ (by
    erw [pullback.lift_fst_assoc]; exact hxy), lift_pbMap_assoc]
  try simp only [Category.assoc] at H
  refine Eq.trans ?_ (H.trans ?_)
  · exact congrArg (· ≫ smashQ (σD B (i + j) s) (σD B k s) ≫ coneProdApp s)
      (liftEq rfl (Category.comp_id _).symm _)
  · exact congrArg (· ≫ smashQ (σD B i s) (σD B (j + k) s) ≫ coneProdApp s ≫
      permApp (finCongr (Nat.add_assoc i j k)) s) (liftEq (Category.comp_id _) rfl _)

/-- The symmetry of the cone product on points. -/
lemma coneProd_braid_pt (x : T ⟶ DTarget B i s) (y : T ⟶ DTarget B j s)
    (hxy : x ≫ splitStr (σD B i s) = y ≫ splitStr (σD B j s)) :
    pullback.lift (f := splitStr (σD B j s)) (g := splitStr (σD B i s)) y x hxy.symm ≫
        smashQ (σD B j s) (σD B i s) ≫ coneProdApp s =
      pullback.lift x y hxy ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s ≫
        permApp (finAddFlip : Fin (j + i) ≃ Fin (i + j)) s := by
  have H := pullback.lift x y hxy ≫= coneProdFib_braid_app (B := B) i j s
  rw [← Category.assoc] at H
  refine Eq.trans ?_ H
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc]; erw [braidC_fst, pullback.lift_fst, pullback.lift_snd]
  · rw [Category.assoc]; erw [braidC_snd, pullback.lift_snd, pullback.lift_fst]

end assoc

end StableAdams.AlgebraicPermutativeCategories
