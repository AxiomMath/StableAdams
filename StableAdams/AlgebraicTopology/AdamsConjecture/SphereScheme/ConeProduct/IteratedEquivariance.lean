module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.NormalizerAction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `N_n`-equivariance of the iterated cone product `E^n ⟶ D^n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {T : Scheme.{0}} {n : ℕ}

/-- The `k`-th torus coordinate of a scheme point of the torus. -/
noncomputable def tv (t : T ⟶ (torOpens B n : Scheme.{0})) (k : Fin n) : Γ(T, ⊤) :=
  (t ≫ (torOpens B n).ι).appTop (AffineSpace.coord B k)

lemma cd_actA_torGL (V : T ⟶ AffA B 1) (t : T ⟶ (torOpens B n : Scheme.{0})) (k : Fin n)
    (h : V ≫ pA B 1 = (t ≫ (torGL k).left) ≫ glStr B 1) :
    cd (pullback.lift V (t ≫ (torGL k).left) h ≫ actA B 1) 0 = tv t k * cd V 0 := by
  rw [cd_actA]
  have e : (Over.homMk (t ≫ (torGL k).left) h.symm : Over.mk (V ≫ pA B 1) ⟶ GLn B 1) =
      (Over.homMk t (by rw [h, Category.assoc, torGL_str]; rfl) : Over.mk (V ≫ pA B 1) ⟶ TorOver B n) ≫
        torGL k := by
    ext1; rfl
  rw [e, torGL_points]
  change Matrix.vecMul (cd V) (monoMat (1 : Equiv.Perm (Fin 1)) fun _ => _) 0 = _
  rw [vecMul_monoMat]
  rfl

lemma cd_actA_monoComp (W : T ⟶ AffA B n) (t : T ⟶ (torOpens B n : Scheme.{0}))
    (σ : Equiv.Perm (Fin n)) (h : W ≫ pA B n = (t ≫ (monoComp σ).left) ≫ glStr B n) (k : Fin n) :
    cd (pullback.lift W (t ≫ (monoComp σ).left) h ≫ actA B n) k = tv t k * cd W (σ k) := by
  rw [cd_actA]
  have e : (Over.homMk (t ≫ (monoComp σ).left) h.symm : Over.mk (W ≫ pA B n) ⟶ GLn B n) =
      (Over.homMk t (by rw [h, Category.assoc]; exact (congrArg (t ≫ ·) (Over.w (monoComp σ))).symm) :
        Over.mk (W ≫ pA B n) ⟶ TorOver B n) ≫ monoComp σ := by
    ext1; rfl
  rw [e, monoComp_points]
  change Matrix.vecMul (cd W) (monoMat σ fun _ => _) k = _
  rw [vecMul_monoMat]
  rfl

/-- Maps are determined on points all of whose finitely many `D^n`-complement coordinates are
pure. -/
lemma pure_extN {s : SimplexCategory} : ∀ (m : ℕ) {T W : Scheme.{0}}
    (c : Fin m → (T ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n)) {u w : T ⟶ W},
    (∀ {P : Scheme.{0}} (q : P ⟶ T), (∀ j, IsPure (q ≫ c j)) → q ≫ u = q ≫ w) → u = w
  | 0, T, W, c, u, w, h => by
    simpa only [Category.id_comp] using h (𝟙 T) (fun j => j.elim0)
  | m + 1, T, W, c, u, w, h => by
    refine pure_ext (c 0) fun q h₀ => pure_extN m (fun j => q ≫ c j.succ) fun q' hq' => ?_
    have := h (q' ≫ q) (fun j => by
      induction j using Fin.cases with
      | zero => simpa only [Category.assoc] using h₀.comp q'
      | succ i => simpa only [Category.assoc] using hq' i)
    simpa only [Category.assoc] using this

/-- The constant-one label. -/
def labelOne (s : SimplexCategory) : s ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk (OrderHom.const _ 1)

lemma labelOne_isConst1 (s : SimplexCategory) : IsConst1 (labelOne s) := fun _ => rfl

/-- A pure complement point of `D^n` is a labelled point. -/
lemma IsPure.ptD {s : SimplexCategory} {w : T ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n}
    (h : IsPure w) : ∃ (c : s ⟶ SimplexCategory.mk 1) (V : T ⟶ AffA B n),
      PtD n s c V (w ≫ coprod.inr) := by
  rcases h with ⟨x, rfl⟩ | ⟨a, x, rfl⟩
  · exact ⟨labelOne s, x, Or.inl ⟨labelOne_isConst1 s, (inA_inr_KA n x).symm.trans rfl⟩⟩
  · exact ⟨a.1, x ≫ (puncturedOpens B n).ι, Or.inr ⟨x, rfl, inU_inr_KU n a x⟩⟩

variable (B) in
/-- The coordinate action of `G_n` on `D^n_s`, typed with the split-simplicial complements. -/
noncomputable def actD' (n : ℕ) (s : SimplexCategory) :
    pullback (splitStr ((sphereSplitD B n).p s)) (glStr B n) ⟶ B ⨿ (sphereSplitD B n).obj' s :=
  actD B n s

lemma PtD.act' {s : SimplexCategory} {c : s ⟶ SimplexCategory.mk 1} {V : T ⟶ AffA B n}
    {y : T ⟶ B ⨿ (sphereSplitD B n).obj' s} (h : PtD n s c V y)
    (g : T ⟶ (GLn B n).left) (hg : V ≫ pA B n = g ≫ glStr B n)
    (hy : y ≫ splitStr ((sphereSplitD B n).p s) = g ≫ glStr B n) :
    PtD n s c (pullback.lift V g hg ≫ actA B n) (pullback.lift y g hy ≫ actD' B n s) :=
  h.act g hg

lemma actD'_base {s : SimplexCategory} (b : T ⟶ B) (g : T ⟶ (GLn B n).left) (h : b = g ≫ glStr B n)
    (hb : (b ≫ coprod.inl) ≫ splitStr ((sphereSplitD B n).p s) = g ≫ glStr B n) :
    pullback.lift (b ≫ coprod.inl) g hb ≫ actD' B n s = b ≫ coprod.inl :=
  actD_base B n s b g h

lemma ι_monoInc_left (σ : Equiv.Perm (Fin n)) :
    Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ ≫
      (monoInc (B := B) (n := n)).left = (monoComp σ).left :=
  congrArg CommaMorphism.left (NιOver_monoInc σ)

variable (B) in
/-- The right action of `N_n` on `D^n_s` through the
monomial embedding `N_n ⟶ G_n` and the coordinate action. -/
noncomputable def NActD (n : ℕ) (s : SimplexCategory) :
    pullback (splitStr ((sphereSplitD B n).p s)) (NStr B n) ⟶ B ⨿ (sphereSplitD B n).obj' s :=
  pullback.map _ _ (splitStr ((sphereSplitD B n).p s)) (glStr B n) (𝟙 _)
    (monoInc (B := B) (n := n)).left (𝟙 B)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Over.w monoInc).symm) ≫ actD' B n s

lemma NActD_pt {s : SimplexCategory} (σ : Equiv.Perm (Fin n))
    (c : T ⟶ B ⨿ (sphereSplitD B n).obj' s) (t : T ⟶ (torOpens B n : Scheme.{0}))
    (h : c ≫ splitStr ((sphereSplitD B n).p s) = t ≫ torStr B n) :
    pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ)
        (by rw [Category.assoc, ι_NStr, h]) ≫ NActD B n s =
      pullback.lift c (t ≫ (monoComp σ).left)
        (h.trans (congrArg (t ≫ ·) (Over.w (monoComp σ)).symm |>.trans (Category.assoc _ _ _).symm)) ≫
        actD' B n s := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ actD' B n s) ?_)
  apply pullback.hom_ext
  · rw [Category.assoc, pbMap_fst, pullback.lift_fst_assoc]
    exact (Category.comp_id c).trans (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, pbMap_snd, pullback.lift_snd_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (ι_monoInc_left σ)).trans
      (pullback.lift_snd _ _ _).symm)

lemma DAct1_actPt_inr {s : SimplexCategory} (w : T ⟶ (sphereSplitD B 1).obj' s)
    (g : T ⟶ (GLn B 1).left) (h : w ≫ (sphereSplitD B 1).p s = g ≫ glStr B 1) :
    (DAct1 B).actPt w g h ≫ coprod.inr =
      pullback.lift (w ≫ coprod.inr) g ((Category.assoc _ _ _).trans
        ((congrArg (w ≫ ·) (inr_splitStr _)).trans h)) ≫ actD B 1 s :=
  (Category.assoc _ _ _).trans
    (coneActCompl_inr (pU := pU B 1) (pV := pA B 1) (glStr B 1) (actU B 1) (actA B 1)
      (f := (puncturedOpens B 1).ι) rfl w g h)

variable (B) in
/-- The iterated product `τ̃^{(m+1)} : E^{m+1} ⟶
D^{m+1}` is `N_{m+1}`-equivariant, on every point of `E^{m+1} ×_B N_{m+1}` (including the
collapsed basepoint components and every factor permutation). -/
theorem iterTau_equivariant (m : ℕ) (s : SimplexCategory) :
    NActE B m s ≫ ((iterTau B m).app s).hom =
      pullback.map _ _ _ _ ((iterTau B m).app s).hom (𝟙 _) (𝟙 B)
        ((Category.comp_id _).trans ((iterTau B m).app s).comm.symm)
        (by rw [Category.comp_id, Category.id_comp]) ≫ NActD B (m + 1) s := by
  classical
  apply N_pb_ext
  intro σ P c t hc
  rw [reassoc_of% (NActPow_pt σ c t hc), lift_pbMap_gen_assoc,
    liftEqG rfl (Category.comp_id _),
    NActD_pt σ _ t (by rw [Category.assoc, SplitHom.comm, hc])]
  apply split_cases c
  · intro P₁ q b hb
    have hbt : b = (q ≫ t) ≫ (torTuple B m).pΓ := by
      have := q ≫= hc
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    have hb2 : q ≫ c ≫ ((iterTau B m).app s).hom = b ≫ coprod.inl := by
      rw [reassoc_of% hb, SplitHom.base]
    have hbg : b = (q ≫ t ≫ (monoComp σ).left) ≫ glStr B (m + 1) := by
      rw [hbt, Category.assoc, Category.assoc]
      exact congrArg (q ≫ t ≫ ·) (Over.w (monoComp σ)).symm
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hb rfl, liftEqG hb2 rfl]
    refine ((DAct1 B).powAct_base_assoc (Γ := torTuple B m) (σ := σ) b (q ≫ t) hbt
      ((iterTau B m).app s).hom).trans ?_
    refine (congrArg (b ≫ ·) ((iterTau B m).app s).base).trans ?_
    exact (actD'_base b _ hbg _).symm
  · intro P₁ q x hx
    have hxt : x ≫ ((sphereSplitD B 1).smashPow m).p s = (q ≫ t) ≫ (torTuple B m).pΓ := by
      have := q ≫= hc
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hx rfl]
    refine ((DAct1 B).powAct_inr_assoc (Γ := torTuple B m) (σ := σ) x (q ≫ t) hxt
      ((iterTau B m).app s).hom).trans ?_
    apply pure_extN (m + 1) (fun j => x ≫ (sphereSplitD B 1).prj s m j)
    intro P' q' hpure
    choose cl V hV using fun j => (hpure j).ptD
    have hV' : ∀ j, PtD 1 s (cl j) (V j) ((q' ≫ x) ≫ (sphereSplitD B 1).prj s m j ≫ coprod.inr) :=
      fun j => (hV j).of_eq (by
        simp only [Category.assoc]
        exact congrArg (q' ≫ ·) (Category.assoc _ _ _))
    obtain ⟨tt, htt⟩ : ∃ tt, tt = q' ≫ q ≫ t := ⟨_, rfl⟩
    have hxt' : (q' ≫ x) ≫ ((sphereSplitD B 1).smashPow m).p s = tt ≫ torStr B (m + 1) := by
      rw [Category.assoc, hxt, htt]; simp only [Category.assoc]
    have hVb : ∀ j, V j ≫ pA B 1 = tt ≫ torStr B (m + 1) := fun j => by
      rw [← (hV' j).str, ← hxt']
      exact (Category.assoc _ _ _).trans (congrArg ((q' ≫ x) ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((sphereSplitD B 1).prj s m j ≫ ·) (inr_splitStr _)).trans
          ((sphereSplitD B 1).prj_p s m j))))
    -- the left side
    refine ((DAct1 B).powActPt_comp_assoc q' σ x _ _ _).trans ?_
    have eg : (fun j => q' ≫ (q ≫ t) ≫ (torTuple B m).γ j) = fun j => tt ≫ (torGL j).left := by
      funext j; rw [htt]; simp only [Category.assoc]
    rw [(DAct1 B).powActPt_congr rfl eg]
    -- the right side
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    have htg : ∀ j, tt ≫ torStr B (m + 1) = (tt ≫ (torGL j).left) ≫ glStr B 1 := fun j =>
      (congrArg (tt ≫ ·) (torGL_str j).symm).trans (Category.assoc _ _ _).symm
    have hg : ∀ j, V (σ j) ≫ pA B 1 = (tt ≫ (torGL j).left) ≫ glStr B 1 := fun j =>
      (hVb _).trans (htg j)
    have hxg : ∀ j, (q' ≫ x) ≫ ((sphereSplitD B 1).smashPow m).p s =
        (tt ≫ (torGL j).left) ≫ glStr B 1 := fun j => hxt'.trans (htg j)
    set y := (DAct1 B).powActPt σ (q' ≫ x) (fun j => tt ≫ (torGL j).left) hxg with hy
    have H1 : ∀ j, PtD 1 s (cl (σ j)) (pullback.lift (V (σ j)) (tt ≫ (torGL j).left) (hg j) ≫ actA B 1)
        (y ≫ (sphereSplitD B 1).prj s m j ≫ coprod.inr) := fun j => by
      have e1 := (DAct1 B).powActPt_prj σ (q' ≫ x) (fun j => tt ≫ (torGL j).left) hxg j
      have e2 := DAct1_actPt_inr ((q' ≫ x) ≫ (sphereSplitD B 1).prj s m (σ j))
        (tt ≫ (torGL j).left) ((Category.assoc _ _ _).trans
          ((congrArg ((q' ≫ x) ≫ ·) ((sphereSplitD B 1).prj_p s m (σ j))).trans (hxg j)))
      refine ((hV' (σ j)).act (tt ≫ (torGL j).left) (hg j)).of_eq ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coprod.inr) e1).symm))
      refine Eq.trans ?_ e2.symm
      exact congrArg (· ≫ actD B 1 s) (liftEq (Category.assoc _ _ _).symm rfl _)
    obtain ⟨W₁, hW₁p, hW₁c, hW₁⟩ := iterTau_pt m y (cl ∘ σ) _ H1
    obtain ⟨W, hWp, hWc, hW⟩ := iterTau_pt m (q' ≫ x) cl V hV'
    rw [labelMinN_perm] at hW₁
    have hWg : W ≫ pA B (m + 1) = (tt ≫ (monoComp σ).left) ≫ glStr B (m + 1) := by
      rw [hWp, hxt', Category.assoc]
      exact congrArg (tt ≫ ·) (Over.w (monoComp σ)).symm
    have hR := hW.act' (tt ≫ (monoComp σ).left) hWg (hW.str.trans hWg)
    have hWW : W₁ = pullback.lift W (tt ≫ (monoComp σ).left) hWg ≫ actA B (m + 1) := by
      apply aff_ext
      · rw [hW₁p, Category.assoc, actA_over, pullback.lift_fst_assoc, hWp, hy,
          (DAct1 B).powActPt_p]
      · funext k
        rw [hW₁c, cd_actA_monoComp, hWc]
        exact cd_actA_torGL (V (σ k)) tt k (hg k)
    rw [hWW] at hW₁
    refine hW₁.unique (hR.of_eq ?_)
    refine congrArg (· ≫ actD' B (m + 1) s) (liftEq ?_ ?_ _)
    · rw [← Category.assoc q, hx]
      simp only [Category.assoc]
      rfl
    · rw [htt]; simp only [Category.assoc]

end StableAdams.AlgebraicPermutativeCategories
