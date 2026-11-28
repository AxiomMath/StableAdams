module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.BaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedEquivariance
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathActionBaseChange
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the tori, of the monomial groups `N_n` and of their actions
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' T : Scheme.{0}} (b : B' ⟶ B) (n : ℕ)

lemma bcA_prod_coord :
    (bcA b n).appTop (∏ j : Fin n, AffineSpace.coord B j) = ∏ j : Fin n, AffineSpace.coord B' j := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => AffineSpace.map_appTop_coord b j

lemma preimage_torOpens : bcA b n ⁻¹ᵁ torOpens B n = torOpens B' n := by
  rw [torOpens, torOpens, Scheme.preimage_basicOpen]
  exact congrArg _ (bcA_prod_coord b n)

/-- The base-change map of tori. -/
noncomputable def bcTor : (torOpens B' n : Scheme.{0}) ⟶ (torOpens B n : Scheme.{0}) :=
  IsOpenImmersion.lift (torOpens B n).ι ((torOpens B' n).ι ≫ bcA b n) (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    rintro _ ⟨x, hx, rfl⟩
    rw [← preimage_torOpens b n] at hx
    exact hx)

@[reassoc] lemma bcTor_ι : bcTor b n ≫ (torOpens B n).ι = (torOpens B' n).ι ≫ bcA b n :=
  IsOpenImmersion.lift_fac _ _ _

lemma bcTor_str : bcTor b n ≫ torStr B n = torStr B' n ≫ b := by
  rw [torStr, torStr, ← Category.assoc, bcTor_ι, Category.assoc, AffineSpace.map_over,
    Category.assoc]

/-- The torus over `B'` is the base change of the
torus over `B`. -/
lemma bcTor_isPullback : IsPullback (bcTor b n) (torStr B' n) (torStr B n) b := by
  have h₁ : IsPullback (bcTor b n) (torOpens B' n).ι (torOpens B n).ι (bcA b n) :=
    IsOpenImmersion.isPullback _ _ _ _ (bcTor_ι b n).symm (by
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, preimage_torOpens])
  exact h₁.paste_vert (bcA_isPullback b n)

variable {b n} in
lemma tv_bcTor (t : T ⟶ (torOpens B' n : Scheme.{0})) (j : Fin n) : tv (t ≫ bcTor b n) j = tv t j := by
  rw [tv, tv, Category.assoc, bcTor_ι, ← Category.assoc]
  exact congrFun (cd_bcA b (t ≫ (torOpens B' n).ι)) j

variable {b n}

/-- The matrix of a monomial component point. -/
lemma matOf_monoComp (t : T ⟶ (torOpens B n : Scheme.{0})) (σ : Equiv.Perm (Fin n)) :
    matOf ((t ≫ (monoComp σ).left) ≫ (glOpens B n).ι) = monoMat σ (fun j => tv t j) := by
  have := monoComp_points (B := B) (T := Over.mk (t ≫ torStr B n)) σ (Over.homMk t rfl)
  have e := congrArg Units.val this
  rw [matOf_glEquiv] at e
  simp only [Over.comp_left, Over.homMk_left] at e
  exact e

/-- The matrix of a torus coordinate point. -/
lemma matOf_torGL (t : T ⟶ (torOpens B n : Scheme.{0})) (j : Fin n) :
    matOf ((t ≫ (torGL j).left) ≫ (glOpens B 1).ι) = monoMat (1 : Equiv.Perm (Fin 1)) (fun _ => tv t j) := by
  have := torGL_points (B := B) (T := Over.mk (t ≫ torStr B n)) j (Over.homMk t rfl)
  have e := congrArg Units.val this
  rw [matOf_glEquiv] at e
  simp only [Over.comp_left, Over.homMk_left] at e
  exact e

variable (b n)

/-- The monomial components commute with base change. -/
lemma monoComp_bc (σ : Equiv.Perm (Fin n)) :
    bcTor b n ≫ (monoComp σ).left = (monoComp (B := B') σ).left ≫ bcGL b n := by
  apply gl_ext
  · rw [Category.assoc, Category.assoc, bcGL_str, ← Category.assoc ((monoComp σ).left)]
    have h1 := Over.w (monoComp (B := B) σ)
    have h2 := Over.w (monoComp (B := B') σ)
    simp only [GLn, TorOver, Over.mk_hom] at h1 h2
    rw [h1, h2, bcTor_str]
  · rw [matOf_monoComp, Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat,
      ← Category.id_comp ((monoComp σ).left), matOf_monoComp]
    congr 1
    funext j
    rw [← Category.id_comp (bcTor b n), tv_bcTor]
    rfl

/-- The torus coordinates commute with base change. -/
lemma torGL_bc (j : Fin n) :
    bcTor b n ≫ (torGL j).left = (torGL (B := B') j).left ≫ bcGL b 1 := by
  apply gl_ext
  · rw [Category.assoc, Category.assoc, bcGL_str, torGL_str, ← Category.assoc, torGL_str, bcTor_str]
  · rw [matOf_torGL, Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat,
      ← Category.id_comp ((torGL (B := B') j).left), matOf_torGL]
    congr 1
    funext _
    rw [← Category.id_comp (bcTor b n), tv_bcTor]
    rfl

/-- The base-change map of the monomial groups `N_n = ∐_σ T_n`. -/
noncomputable abbrev bcN : NSch B' n ⟶ NSch B n := Limits.Sigma.map fun _ => bcTor b n

lemma bcN_str : bcN b n ≫ NStr B n = NStr B' n ≫ b := by
  apply Sigma.hom_ext; intro σ
  rw [Sigma.ι_map_assoc, ι_NStr, bcTor_str, ← Category.assoc, ι_NStr]

/-- `N_n` over `B'` is the base change of `N_n` over
`B`. -/
lemma bcN_isPullback : IsPullback (bcN b n) (NStr B' n) (NStr B n) b :=
  isPullback_sigma fun _ => bcTor_isPullback b n

/-- The monomial embedding `N_n ⟶ G_n` commutes with base change. -/
lemma monoInc_bc :
    bcN b n ≫ (monoInc (B := B) (n := n)).left = (monoInc (B := B') (n := n)).left ≫ bcGL b n := by
  apply Sigma.hom_ext; intro σ
  rw [Sigma.ι_map_assoc, ι_monoInc_left, monoComp_bc, ← Category.assoc, ι_monoInc_left]

section complBc

variable {B B' U V U' V' G G' : Scheme.{0}} {pU : U ⟶ B} {pV : V ⟶ B} {pU' : U' ⟶ B'}
  {pV' : V' ⟶ B'} {pG : G ⟶ B} {pG' : G' ⟶ B'} {aU : pullback pU pG ⟶ U}
  {aV : pullback pV pG ⟶ V} {aU' : pullback pU' pG' ⟶ U'} {aV' : pullback pV' pG' ⟶ V'}
  {b : B' ⟶ B} {gU : U' ⟶ U} {gV : V' ⟶ V} {gG : G' ⟶ G}
  (hU : gU ≫ pU = pU' ≫ b) (hV : gV ≫ pV = pV' ≫ b) (hG : gG ≫ pG = pG' ≫ b)
  (haU : aU' ≫ gU = pullback.map _ _ _ _ gU gG b hU.symm hG.symm ≫ aU)
  (haV : aV' ≫ gV = pullback.map _ _ _ _ gV gG b hV.symm hG.symm ≫ aV)

/-- The complement base-change map of a cone. -/
noncomputable abbrev coneBcC (s : SimplexCategory) :
    (V' ⨿ ∐ fun _ : Mixed s => U') ⟶ (V ⨿ ∐ fun _ : Mixed s => U) :=
  coprod.map gV (Limits.Sigma.map fun _ => gU)

include hU hV in
lemma coneP_bc (s : SimplexCategory) :
    coneBcC (gU := gU) (gV := gV) s ≫ coneP pU pV s = coneP pU' pV' s ≫ b := by
  apply coprod.hom_ext
  · simp only [coneBcC, coneP, coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, hV]
  · apply Sigma.hom_ext; intro a
    simp only [coneBcC, coneP, coprod.inr_map_assoc, Sigma.ι_map_assoc, coprod.inr_desc,
      Sigma.ι_desc, coprod.inr_desc_assoc, Sigma.ι_desc_assoc, hU]

include haU haV in
/-- The complement cone actions commute
with base change. -/
theorem coneActCompl_bc (s : SimplexCategory) :
    coneActCompl pU' pV' pG' aU' aV' s ≫ coneBcC (gU := gU) (gV := gV) s =
      pullback.map _ _ _ _ (coneBcC s) gG b (coneP_bc hU hV s).symm hG.symm ≫
        coneActCompl pU pV pG aU aV s := by
  apply hom_ext_coprod (pullback.fst (coneP pU' pV' s) pG')
  · intro P q x hx
    have hq : q = pullback.lift (x ≫ coprod.inl) (q ≫ pullback.snd _ _)
        (by rw [← hx, Category.assoc, Category.assoc, pullback.condition]) :=
      pullback.hom_ext (by rw [pullback.lift_fst, hx]) (by rw [pullback.lift_snd])
    have hxg : x ≫ pV' = (q ≫ pullback.snd _ _) ≫ pG' := by
      have := q ≫= pullback.condition (f := coneP pU' pV' s) (g := pG')
      rw [reassoc_of% hx, coneP_V] at this
      rw [this, Category.assoc]
    rw [hq, reassoc_of% (coneActCompl_V pU' pV' pG' aU' aV' s x _ hxg), lift_pullbackMap_assoc,
      liftEq (show (x ≫ coprod.inl) ≫ coneBcC (gU := gU) (gV := gV) s = (x ≫ gV) ≫ coprod.inl by
        rw [Category.assoc, coprod.inl_map, Category.assoc]) rfl,
      coneActCompl_V pU pV pG aU aV s _ _ (by
        rw [Category.assoc, hV, ← Category.assoc, hxg]; simp only [Category.assoc, hG]),
      coprod.inl_map, ← Category.assoc aV', haV, ← Category.assoc, ← Category.assoc,
      lift_pullbackMap, Category.assoc]
  · intro P q y hy
    refine hom_ext_sigma y fun a P' r x hx => ?_
    have hfst : r ≫ q ≫ pullback.fst _ _ = x ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr := by
      rw [hy, ← Category.assoc, hx, Category.assoc]
    have hq : r ≫ q = pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr)
        (r ≫ q ≫ pullback.snd _ _) (by
          rw [← hfst]; simp only [Category.assoc, pullback.condition]) :=
      pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, hfst])
        (by rw [pullback.lift_snd, Category.assoc])
    have hxg : x ≫ pU' = (r ≫ q ≫ pullback.snd _ _) ≫ pG' := by
      calc x ≫ pU' = (x ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr) ≫ coneP pU' pV' s := by
            rw [Category.assoc, Category.assoc, coneP_U]
        _ = (r ≫ q ≫ pullback.fst _ _) ≫ coneP pU' pV' s := by rw [hfst]
        _ = _ := by simp only [Category.assoc, pullback.condition]
    conv_lhs => rw [← Category.assoc, ← Category.assoc, hq,
      coneActCompl_U pU' pV' pG' aU' aV' s a x _ hxg]
    conv_rhs => rw [← Category.assoc r q, hq, lift_pullbackMap_assoc,
      liftEq (show (x ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr) ≫
          coneBcC (gU := gU) (gV := gV) s = (x ≫ gU) ≫ Sigma.ι (fun _ : Mixed s => U) a ≫
            coprod.inr by
        rw [Category.assoc, Category.assoc, coprod.inr_map, Sigma.ι_map_assoc, Category.assoc]) rfl,
      coneActCompl_U pU pV pG aU aV s a _ _ (by
        rw [Category.assoc, hU, ← Category.assoc, hxg]; simp only [Category.assoc, hG])]
    simp only [Category.assoc, coprod.inr_map, Sigma.ι_map_assoc]
    rw [← Category.assoc aU', haU]
    simp only [Category.assoc, lift_pullbackMap_assoc]

end complBc

open SplitSimplicial

/-- The `G_1`-action on the complements of
`D^1` commutes with base change. -/
theorem DAct1_isBC : (DAct1 B).IsBC (bcDsplit b 1) (DAct1 B') (bcGL_str b 1) := fun s =>
  coneActCompl_bc (bcU_over b 1) (bcA_over b 1) (bcGL_str b 1) (actU_bc b 1) (actA_bc b 1) s

/-- The `G_1`-action on the complements of
`S` commutes with base change. -/
theorem SAct_isBC : (SAct B).IsBC (bcSsplit b) (SAct B') (bcGL_str b 1) := fun s =>
  coneActCompl_bc (gV := b) (pV := 𝟙 B) (pV' := 𝟙 B') (aV := triv1 B) (aV' := triv1 B')
    (bcU_over b 1) ((Category.comp_id b).trans (Category.id_comp b).symm)
    (bcGL_str b 1) (actU_bc b 1) (pbMap_fst _ _ _ _ _ _ _ _ _).symm s

section NAct

variable {K : SplitSimplicial B} {K' : SplitSimplicial B'} {F : SplitSimplicial.BC K' K b}
  {A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str}
  {A' : SplitAct K' (glE B' 1) (glM B' 1) glE_str glM_str} (hA : A.IsBC F A' (bcGL_str b 1))
include hA

/-- The `N_{m+1}`-action on
`K^{∧(m+1)}` commutes with base change. -/
theorem NActPow_bc (m : ℕ) (s : SimplexCategory) :
    NActPow A' m s ≫ coprod.map b ((F.pow m).φ s) =
      pullback.map _ _ _ _ (coprod.map b ((F.pow m).φ s)) (bcN b (m + 1)) b
        (splitStr_bc b _ ((F.pow m).over s)).symm (bcN_str b (m + 1)).symm ≫ NActPow A m s := by
  apply N_pb_ext
  intro σ P c t hc
  rw [reassoc_of% (NActPow_pt σ c t hc),
    hA.powAct (Γ' := torTuple B' m) (Γ := torTuple B m) (gΓ := bcTor b (m + 1))
      (bcTor_str b (m + 1)) (fun j => torGL_bc b (m + 1) j) σ,
    lift_pullbackMap_assoc, lift_pullbackMap_assoc]
  have e : (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B' (m + 1) : Scheme.{0})) σ) ≫
      bcN b (m + 1) = (t ≫ bcTor b (m + 1)) ≫
        Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B (m + 1) : Scheme.{0})) σ := by
    rw [Category.assoc, Sigma.ι_map, Category.assoc]
  rw [liftEqG rfl e, NActPow_pt σ _ _ (by rw [Category.assoc, splitStr_bc b _ ((F.pow m).over s),
    ← Category.assoc, hc, Category.assoc, Category.assoc, bcTor_str])]

end NAct

end StableAdams.AlgebraicPermutativeCategories
