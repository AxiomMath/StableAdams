module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.EndpointAction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.TwoSidedGrothendieck

@[expose] public section

/-!
# Relative functors on hammock categories and the endpoint actions

For a relative functor `F : (C, W) → (D, W')` (`W ≤ W'.inverseImage F`):

* `hamMap F hF : Z_w(C, W; x, y) ⥤ Z_w(D, W'; F x, F y)`, applying `F` to every entry; strictly
  functorial in `F` (`hamMap_id`, `hamMap_comp`);
* the endpoint actions are natural in `F`: `covLFun_hamMap`, `contraLFun_hamMap`,
  `covFFun_hamMap`, `contraFFun_hamMap` (equalities of functors
  `P(u) ⋙ F_* = F_* ⋙ P(F u)` etc.).
-/

open CategoryTheory Opposite

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type u'} [Category.{v'} D] {W' : MorphismProperty D} [W'.IsMultiplicative]
  (F : C ⥤ D) (hF : W ≤ W'.inverseImage F)

/-! ### Generic tools -/

omit [W'.IsMultiplicative] in
lemma heq_of_conj {A B A' B' : D} {f : A ⟶ B} {g : A' ⟶ B'} (hA : A = A') (hB : B = B')
    (h : f = eqToHom hA ≫ g ≫ eqToHom hB.symm) : HEq f g := by
  subst hA hB; simpa using h

/-- `mkPre` composed with a functor. -/
lemma mkPre_comp {w : SWord} (ob : Fin (w.n + 1) → C)
    (cf : ∀ p : Fin w.n, w.s p = true → (ob p.castSucc ⟶ ob p.succ))
    (cb : ∀ p : Fin w.n, w.s p = false → (ob p.succ ⟶ ob p.castSucc)) :
    mkPre ob cf cb ⋙q F.toPrefunctor =
      mkPre (fun i => F.obj (ob i)) (fun p h => F.map (cf p h)) (fun p h => F.map (cb p h)) := by
  refine pre_hext (fun i => ?_) (fun {i j} e => ?_)
  · rfl
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change HEq (F.map ((mkPre ob cf cb).map (fwdGen w p h))) ((mkPre _ _ _).map (fwdGen w p h))
    rw [mkPre_map_fwd, mkPre_map_fwd]; rfl
  · change HEq (F.map ((mkPre ob cf cb).map (bwdGen w p h))) ((mkPre _ _ _).map (bwdGen w p h))
    rw [mkPre_map_bwd, mkPre_map_bwd]; rfl

/-- `mkPre` is determined by pointwise equal objects and `HEq` columns. -/
lemma mkPre_hext {w : SWord} {ob ob' : Fin (w.n + 1) → D}
    {cf : ∀ p : Fin w.n, w.s p = true → (ob p.castSucc ⟶ ob p.succ)}
    {cb : ∀ p : Fin w.n, w.s p = false → (ob p.succ ⟶ ob p.castSucc)}
    {cf' : ∀ p : Fin w.n, w.s p = true → (ob' p.castSucc ⟶ ob' p.succ)}
    {cb' : ∀ p : Fin w.n, w.s p = false → (ob' p.succ ⟶ ob' p.castSucc)}
    (hob : ∀ i, ob i = ob' i) (hcf : ∀ p h, HEq (cf p h) (cf' p h))
    (hcb : ∀ p h, HEq (cb p h) (cb' p h)) : mkPre ob cf cb = mkPre ob' cf' cb' := by
  refine pre_hext (fun i => hob i) (fun {i j} e => ?_)
  obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
  · change HEq ((mkPre ob cf cb).map (fwdGen w p h)) ((mkPre ob' cf' cb').map (fwdGen w p h))
    rw [mkPre_map_fwd, mkPre_map_fwd]; exact hcf p h
  · change HEq ((mkPre ob cf cb).map (bwdGen w p h)) ((mkPre ob' cf' cb').map (bwdGen w p h))
    rw [mkPre_map_bwd, mkPre_map_bwd]; exact hcb p h

/-! ### The induced functor on hammock categories -/

/-- `F_* A`: apply `F` to every entry of a hammock. -/
def hamObj {w : SWord} {x y : C} (A : Ham W w x y) : Ham W' w (F.obj x) (F.obj y) where
  G := A.G ⋙q F.toPrefunctor
  src := congrArg F.obj A.src
  tgt := congrArg F.obj A.tgt
  bwd e he := hF _ (A.bwd e he)

/-- **`F_* : Z_w(C, W; x, y) ⥤ Z_w(D, W'; F x, F y)`.** -/
def hamMap (w : SWord) (x y : C) : Ham W w x y ⥤ Ham W' w (F.obj x) (F.obj y) where
  obj := hamObj F hF
  map {A B} f :=
    { v := fun i => F.map ((f : HamHom A B).v i)
      mem := fun i => hF _ ((f : HamHom A B).mem i)
      nat := fun e => by
        change F.map (A.G.map e) ≫ _ = _ ≫ F.map (B.G.map e)
        rw [← F.map_comp, (f : HamHom A B).nat e, F.map_comp]
      src := by rw [(f : HamHom A B).src, eqToHom_map]; rfl
      tgt := by rw [(f : HamHom A B).tgt, eqToHom_map]; rfl }
  map_id A := by ext i; exact F.map_id _
  map_comp f g := by ext i; exact F.map_comp _ _

@[simp] lemma hamMap_v {w : SWord} {x y : C} {A B : Ham W w x y} (f : A ⟶ B) (i : Vtx w) :
    ((hamMap F hF w x y).map f : HamHom _ _).v i = F.map ((f : HamHom A B).v i) := rfl

omit [W.IsMultiplicative] [W'.IsMultiplicative] in
lemma hamObj_G_map {w : SWord} {x y : C} (A : Ham W w x y) {i j : Vtx w} (e : i ⟶ j) :
    (hamObj (W' := W') F hF A).G.map e = F.map (A.G.map e) := rfl

theorem hamMap_id (w : SWord) (x y : C) :
    hamMap (𝟭 C) (fun _ _ _ h => h) w x y = 𝟭 (Ham W w x y) := rfl

theorem hamMap_comp {E : Type*} [Category E] {W'' : MorphismProperty E} [W''.IsMultiplicative]
    (G : D ⥤ E) (hG : W' ≤ W''.inverseImage G) (w : SWord) (x y : C) :
    hamMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) w x y =
      hamMap F hF w x y ⋙ hamMap G hG w (F.obj x) (F.obj y) := rfl

/-! ### Naturality of the endpoint actions: last endpoint -/

section Last

variable {s : SWord} (hs : 0 < s.n) {x z : C}

omit [W.IsMultiplicative] [W'.IsMultiplicative] in
lemma obL_hamObj (B : Ham W s x z) (z' : C) (i : Fin (s.n + 1)) :
    F.obj (obL B z' i) = obL (hamObj (W' := W') F hF B) (F.obj z') i := by
  unfold obL; split_ifs <;> rfl

section Cov

variable (hl : s.s (lp hs) = true) {z' : C} (u : z ⟶ z')

lemma covL_hamObj (B : Ham W s x z) :
    hamObj (W' := W') F hF (covL hs hl u B) = covL hs hl (F.map u) (hamObj F hF B) := by
  apply Ham.ext
  change mkPre (obL B z') (cfL hs u B) (cbL hs hl B) ⋙q F.toPrefunctor = _
  rw [mkPre_comp]
  refine mkPre_hext (fun i => obL_hamObj F hF B z' i) (fun p h => ?_) (fun p h => ?_)
  · refine heq_of_conj (obL_hamObj F hF B z' _) (obL_hamObj F hF B z' _) ?_
    by_cases hp : p = lp hs
    · subst hp
      rw [cfL_lp, cfL_lp]
      simp [eqToHom_map]; rfl
    · rw [cfL_ne hs u B h hp, cfL_ne hs _ _ h hp]
      simp [eqToHom_map]; rfl
  · refine heq_of_conj (obL_hamObj F hF B z' _) (obL_hamObj F hF B z' _) ?_
    unfold cbL
    simp [eqToHom_map]; rfl

theorem covLFun_hamMap :
    covLFun hs hl u ⋙ hamMap F hF s x z' = hamMap F hF s x z ⋙ covLFun hs hl (F.map u) := by
  refine CategoryTheory.Functor.hext (fun B => covL_hamObj F hF hs hl u B) fun B B' f => ?_
  refine hamHom_hext rfl rfl (heq_of_eq (covL_hamObj F hF hs hl u B))
    (heq_of_eq (covL_hamObj F hF hs hl u B')) _ _ fun i => ?_
  change HEq (F.map (vL f i)) (vL ((hamMap F hF s x z).map f) i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vL_lastE, vL_lastE, eqToHom_map]
    exact HammockTwoSidedGrothendieck.HamGr.heq_eqToHom_eqToHom _ _ (obL_hamObj F hF B z' _)
  · rw [vL_ne f hi, vL_ne _ hi]
    simp only [Functor.map_comp, eqToHom_map]
    exact (heq_conj_self _ _ _).trans (heq_conj_self _ _ _).symm

end Cov

section Contra

variable (hl : s.s (lp hs) = false) {z' : C} (u : z ⟶ z') (hu : W u)

lemma contraL_hamObj (B : Ham W s x z') :
    hamObj (W' := W') F hF (contraL hs hl u hu B) =
      contraL hs hl (F.map u) (hF _ hu) (hamObj F hF B) := by
  apply Ham.ext
  change mkPre (obL B z) (cfM hs hl B) (cbM hs u B) ⋙q F.toPrefunctor = _
  rw [mkPre_comp]
  refine mkPre_hext (fun i => obL_hamObj F hF B z i) (fun p h => ?_) (fun p h => ?_)
  · refine heq_of_conj (obL_hamObj F hF B z _) (obL_hamObj F hF B z _) ?_
    unfold cfM
    simp [eqToHom_map]; rfl
  · refine heq_of_conj (obL_hamObj F hF B z _) (obL_hamObj F hF B z _) ?_
    by_cases hp : p = lp hs
    · subst hp
      rw [cbM_lp, cbM_lp]
      simp [eqToHom_map]; rfl
    · rw [cbM_ne hs u B h hp, cbM_ne hs _ _ h hp]
      simp [eqToHom_map]; rfl

theorem contraLFun_hamMap :
    contraLFun hs hl u hu ⋙ hamMap F hF s x z =
      hamMap F hF s x z' ⋙ contraLFun hs hl (F.map u) (hF _ hu) := by
  refine CategoryTheory.Functor.hext (fun B => contraL_hamObj F hF hs hl u hu B) fun B B' f => ?_
  refine hamHom_hext rfl rfl (heq_of_eq (contraL_hamObj F hF hs hl u hu B))
    (heq_of_eq (contraL_hamObj F hF hs hl u hu B')) _ _ fun i => ?_
  change HEq (F.map (vL f i)) (vL ((hamMap F hF s x z').map f) i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vL_lastE, vL_lastE, eqToHom_map]
    exact HammockTwoSidedGrothendieck.HamGr.heq_eqToHom_eqToHom _ _ (obL_hamObj F hF B z _)
  · rw [vL_ne f hi, vL_ne _ hi]
    simp only [Functor.map_comp, eqToHom_map]
    exact (heq_conj_self _ _ _).trans (heq_conj_self _ _ _).symm

end Contra

end Last

/-! ### Naturality of the endpoint actions: first endpoint -/

section First

variable {t : SWord} (ht : 0 < t.n) {y z : C}

omit [W.IsMultiplicative] [W'.IsMultiplicative] in
lemma obF_hamObj (A : Ham W t z y) (z' : C) (i : Fin (t.n + 1)) :
    F.obj (obF A z' i) = obF (hamObj (W' := W') F hF A) (F.obj z') i := by
  unfold obF; split_ifs <;> rfl

section Cov

variable (hl : t.s (fp ht) = false) {z' : C} (u : z ⟶ z') (hu : W u)

lemma covF_hamObj (A : Ham W t z y) :
    hamObj (W' := W') F hF (covF ht hl u hu A) =
      covF ht hl (F.map u) (hF _ hu) (hamObj F hF A) := by
  apply Ham.ext
  change mkPre (obF A z') (cfQ ht hl A) (cbQ ht u A) ⋙q F.toPrefunctor = _
  rw [mkPre_comp]
  refine mkPre_hext (fun i => obF_hamObj F hF A z' i) (fun p h => ?_) (fun p h => ?_)
  · refine heq_of_conj (obF_hamObj F hF A z' _) (obF_hamObj F hF A z' _) ?_
    unfold cfQ
    simp [eqToHom_map]; rfl
  · refine heq_of_conj (obF_hamObj F hF A z' _) (obF_hamObj F hF A z' _) ?_
    by_cases hp : p = fp ht
    · subst hp
      rw [cbQ_fp, cbQ_fp]
      simp [eqToHom_map]; rfl
    · rw [cbQ_ne ht u A h hp, cbQ_ne ht _ _ h hp]
      simp [eqToHom_map]; rfl

theorem covFFun_hamMap :
    covFFun ht hl u hu ⋙ hamMap F hF t z' y =
      hamMap F hF t z y ⋙ covFFun ht hl (F.map u) (hF _ hu) := by
  refine CategoryTheory.Functor.hext (fun A => covF_hamObj F hF ht hl u hu A) fun A A' f => ?_
  refine hamHom_hext rfl rfl (heq_of_eq (covF_hamObj F hF ht hl u hu A))
    (heq_of_eq (covF_hamObj F hF ht hl u hu A')) _ _ fun i => ?_
  change HEq (F.map (vF f i)) (vF ((hamMap F hF t z y).map f) i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vF_zeroE, vF_zeroE, eqToHom_map]
    exact HammockTwoSidedGrothendieck.HamGr.heq_eqToHom_eqToHom _ _ (obF_hamObj F hF A z' _)
  · rw [vF_ne f hi, vF_ne _ hi]
    simp only [Functor.map_comp, eqToHom_map]
    exact (heq_conj_self _ _ _).trans (heq_conj_self _ _ _).symm

end Cov

section Contra

variable (hl : t.s (fp ht) = true) {z' : C} (u : z ⟶ z')

lemma contraF_hamObj (A : Ham W t z' y) :
    hamObj (W' := W') F hF (contraF ht hl u A) = contraF ht hl (F.map u) (hamObj F hF A) := by
  apply Ham.ext
  change mkPre (obF A z) (cfR ht u A) (cbR ht hl A) ⋙q F.toPrefunctor = _
  rw [mkPre_comp]
  refine mkPre_hext (fun i => obF_hamObj F hF A z i) (fun p h => ?_) (fun p h => ?_)
  · refine heq_of_conj (obF_hamObj F hF A z _) (obF_hamObj F hF A z _) ?_
    by_cases hp : p = fp ht
    · subst hp
      rw [cfR_fp, cfR_fp]
      simp [eqToHom_map]; rfl
    · rw [cfR_ne ht u A h hp, cfR_ne ht _ _ h hp]
      simp [eqToHom_map]; rfl
  · refine heq_of_conj (obF_hamObj F hF A z _) (obF_hamObj F hF A z _) ?_
    unfold cbR
    simp [eqToHom_map]; rfl

theorem contraFFun_hamMap :
    contraFFun ht hl u ⋙ hamMap F hF t z y = hamMap F hF t z' y ⋙ contraFFun ht hl (F.map u) := by
  refine CategoryTheory.Functor.hext (fun A => contraF_hamObj F hF ht hl u A) fun A A' f => ?_
  refine hamHom_hext rfl rfl (heq_of_eq (contraF_hamObj F hF ht hl u A))
    (heq_of_eq (contraF_hamObj F hF ht hl u A')) _ _ fun i => ?_
  change HEq (F.map (vF f i)) (vF ((hamMap F hF t z' y).map f) i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vF_zeroE, vF_zeroE, eqToHom_map]
    exact HammockTwoSidedGrothendieck.HamGr.heq_eqToHom_eqToHom _ _ (obF_hamObj F hF A z _)
  · rw [vF_ne f hi, vF_ne _ hi]
    simp only [Functor.map_comp, eqToHom_map]
    exact (heq_conj_self _ _ _).trans (heq_conj_self _ _ _).symm

end Contra

end First

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel
