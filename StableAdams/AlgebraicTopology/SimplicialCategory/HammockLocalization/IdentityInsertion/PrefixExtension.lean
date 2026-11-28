module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.SplitCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.EndpointAction
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.SuffixExtension
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending an insertion through a prefix

For an identity-column insertion `I : Ins t' t` at a position `m > 0` (not the first one) into a
word starting negatively, and a nonempty word `s`:

* `catInsR s I : Ins (cat s t') (cat s t)` is the same insertion in `s t'`;
* `sInsR`: the insertion on the right factor of the split categories (`insF_splitF_R`).

Weakness of `insF (catInsR s I)` is `UniverseGeneralHammockComparison.InsU.weak_insF_catRU`.
-/

open CategoryTheory Opposite MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
 StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

/-! ### The insertion in a concatenation -/

section Cat

variable (s : SWord) {t' t : SWord} (I : Ins t' t)

lemma cat_nR (s : SWord) (I : Ins t' t) : (cat s t).n = (cat s t').n + 1 := by
  change s.n + t.n = s.n + t'.n + 1; have := I.hn; omega

/-- **The insertion `I` inside `s t'`.** -/
def catInsR : Ins (cat s t') (cat s t) where
  m := s.n + I.m
  hm := by have := I.hm; change s.n + I.m ≤ s.n + t'.n; omega
  hn := cat_nR s I
  sgn j := by
    have := I.hn; have := I.hm
    by_cases hj : j.val < s.n
    · rw [cat_s_lt j hj, cat_s_lt _ (by split_ifs <;> simp <;> omega)]
      congr 1; apply Fin.ext; simp only; split_ifs <;> omega
    · rw [cat_s_ge j (by omega), cat_s_ge _ (by split_ifs <;> simp <;> omega)]
      rw [← I.sgn ⟨j.val - s.n, by have := j.isLt; change j.val < s.n + t'.n at this; omega⟩]
      congr 1; apply Fin.ext; simp only; split_ifs <;> omega

lemma catInsR_d_vl (a : Fin (s.n + 1)) : (catInsR s I).d (vl s t a) = vl s t' a :=
  Fin.ext (by
    change (if a.val ≤ s.n + I.m then a.val else a.val - 1) = a.val
    rw [ite_eq_left (by have := a.isLt; omega)])

lemma catInsR_d_vr (b : Fin (t.n + 1)) : (catInsR s I).d (vr s t b) = vr s t' (I.d b) :=
  Fin.ext (by
    change (if s.n + b.val ≤ s.n + I.m then s.n + b.val else s.n + b.val - 1) =
      s.n + (if b.val ≤ I.m then b.val else b.val - 1)
    by_cases hb : b.val ≤ I.m
    · rw [ite_eq_left (by omega), ite_eq_left hb]
    · rw [ite_eq_right (by omega), ite_eq_right hb]; omega)

lemma pl_ne_mR (hm : 0 < I.m) (p : Fin s.n) : (pl s t p).val ≠ (catInsR s I).m := by
  change p.val ≠ s.n + I.m; have := p.isLt; omega

lemma catInsR_pl (hm : 0 < I.m) (p : Fin s.n) :
    (catInsR s I).pos (pl s t p) (pl_ne_mR s I hm p) = pl s t' p :=
  Fin.ext (by
    change (if p.val < s.n + I.m then p.val else p.val - 1) = p.val
    rw [ite_eq_left (by have := p.isLt; omega)])

lemma pr_ne_mR (r : Fin t.n) (hr : r.val ≠ I.m) : (pr s t r).val ≠ (catInsR s I).m := by
  change s.n + r.val ≠ s.n + I.m; omega

lemma catInsR_pr (r : Fin t.n) (hr : r.val ≠ I.m) :
    (catInsR s I).pos (pr s t r) (pr_ne_mR s I r hr) = pr s t' (I.pos r hr) :=
  Fin.ext (by
    change (if s.n + r.val < s.n + I.m then s.n + r.val else s.n + r.val - 1) =
      s.n + (if r.val < I.m then r.val else r.val - 1)
    by_cases hb : r.val < I.m
    · rw [ite_eq_left (by omega), ite_eq_left hb]
    · rw [ite_eq_right (by omega), ite_eq_right hb]; omega)

end Cat

/-! ### The insertion on the right factor of split categories -/

section SIns

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]
  (s : SWord) {t' t : SWord} (I : Ins t' t) (x y : C)

/-- **Insertion on the right factor** `(z, B, A) ↦ (z, B, insF A)`. -/
def sInsR : SObj W s t' x y ⥤ SObj W s t x y where
  obj X := ⟨X.z, X.B, (insF I X.z y).obj X.A⟩
  map {X Y} f :=
    { u := (f : SHom X Y).u
      hu := f.hu
      vb := (f : SHom X Y).vb
      mb := f.mb
      nb := f.nb
      sb := f.sb
      tb := f.tb
      va := fun b => (f : SHom X Y).va (toV (I.d b))
      ma := fun _ => f.ma _
      na := fun e => insF_nb I (f : SHom X Y).va f.na e
      sa := by
        rw [vb_congr (G := X.A.G) (G' := Y.A.G) (f : SHom X Y).va (show (toV (I.d (toV 0)) : Vtx t') =
          toV 0 from I.d_zero), f.sa]
        simp
      ta := by
        rw [vb_congr (G := X.A.G) (G' := Y.A.G) (f : SHom X Y).va
          (show (toV (I.d (toV (Fin.last t.n))) : Vtx t') = toV (Fin.last t'.n) from I.d_last), f.ta]
        simp }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Splitting intertwines the insertion in `s t'` with the insertion on the right factor.** -/
theorem insF_splitF_R (hm : 0 < I.m) :
    insF (catInsR s I) x y ⋙ splitF W s t x y = splitF W s t' x y ⋙ sInsR s I x y := by
  have hz : ∀ X : Ham W (cat s t') x y,
      ((insF (catInsR s I) x y).obj X).G.obj (vl s t (Fin.last s.n)) =
        X.G.obj (vl s t' (Fin.last s.n)) := fun X =>
    congrArg X.G.obj (catInsR_d_vl s I _)
  have hB : ∀ X : Ham W (cat s t') x y,
      HEq (resS s t ((insF (catInsR s I) x y).obj X)) (resS s t' X) := by
    intro X
    refine ham_heq rfl (hz X) (pre_hext' (fun k => congrArg X.G.obj (catInsR_d_vl s I k))
      (fun p h => ?_) (fun p h => ?_))
    · change HEq (((insF (catInsR s I) x y).obj X).G.map (fwdGen _ (pl s t p) (by simpa using h)))
        (X.G.map (fwdGen _ (pl s t' p) (by simpa using h)))
      exact (insF_fwd_ne _ X _ _ (pl_ne_mR s I hm p)).trans (hfwd _ (catInsR_pl s I hm p) _ _)
    · change HEq (((insF (catInsR s I) x y).obj X).G.map (bwdGen _ (pl s t p) (by simpa using h)))
        (X.G.map (bwdGen _ (pl s t' p) (by simpa using h)))
      exact (insF_bwd_ne _ X _ _ (pl_ne_mR s I hm p)).trans (hbwd _ (catInsR_pl s I hm p) _ _)
  have hA : ∀ X : Ham W (cat s t') x y,
      HEq (resT s t ((insF (catInsR s I) x y).obj X)) ((insF I _ y).obj (resT s t' X)) := by
    intro X
    refine ham_heq (hz X) rfl (pre_hext' (fun k => congrArg X.G.obj (catInsR_d_vr s I k))
      (fun r h => ?_) (fun r h => ?_))
    · change HEq (((insF (catInsR s I) x y).obj X).G.map (fwdGen _ (pr s t r) (by simpa using h))) _
      by_cases hr : r.val = I.m
      · refine (insF_fwd_eq _ X _ _ (by change s.n + r.val = s.n + I.m; omega)).trans
          ((hid' ?_).trans (insF_fwd_eq I _ r h hr).symm)
        exact congrArg X.G.obj (catInsR_d_vr s I r.castSucc)
      · have e : (resT s t' X).G.map (fwdGen t' (I.pos r hr) ((I.sgn_pos r hr).trans h)) =
            X.G.map (fwdGen (cat s t') (pr s t' (I.pos r hr))
              (by simpa using (I.sgn_pos r hr).trans h)) := rfl
        exact (insF_fwd_ne _ X _ _ (pr_ne_mR s I r hr)).trans
          ((hfwd _ (catInsR_pr s I r hr) _ _).trans
          ((heq_of_eq e).symm.trans (insF_fwd_ne I (resT s t' X) r h hr).symm))
    · change HEq (((insF (catInsR s I) x y).obj X).G.map (bwdGen _ (pr s t r) (by simpa using h))) _
      by_cases hr : r.val = I.m
      · refine (insF_bwd_eq _ X _ _ (by change s.n + r.val = s.n + I.m; omega)).trans
          ((hid' ?_).trans (insF_bwd_eq I _ r h hr).symm)
        exact congrArg X.G.obj (catInsR_d_vr s I r.castSucc)
      · have e : (resT s t' X).G.map (bwdGen t' (I.pos r hr) ((I.sgn_pos r hr).trans h)) =
            X.G.map (bwdGen (cat s t') (pr s t' (I.pos r hr))
              (by simpa using (I.sgn_pos r hr).trans h)) := rfl
        exact (insF_bwd_ne _ X _ _ (pr_ne_mR s I r hr)).trans
          ((hbwd _ (catInsR_pr s I r hr) _ _).trans
          ((heq_of_eq e).symm.trans (insF_bwd_ne I (resT s t' X) r h hr).symm))
  have hobj : ∀ X : Ham W (cat s t') x y,
      (splitF W s t x y).obj ((insF (catInsR s I) x y).obj X) =
        (sInsR s I x y).obj ((splitF W s t' x y).obj X) := fun X =>
    SObj.ext' (hz X) (hB X) (hA X)
  refine CategoryTheory.Functor.hext hobj fun X Y f => ?_
  refine shom_hext (hobj X) (hobj Y) _ _ ?_ (fun a => ?_) (fun b => ?_)
  · exact v_heq (f : HamHom X Y) (catInsR_d_vl s I _)
  · exact v_heq (f : HamHom X Y) (catInsR_d_vl s I a)
  · exact v_heq (f : HamHom X Y) (catInsR_d_vr s I b)

end SIns

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins
