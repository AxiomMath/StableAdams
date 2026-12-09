module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.ColumnInsertion
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.EndpointAction
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity-column insertion commutes with the endpoint actions

For a word map
`I : FixedWordRoofCompression.HD.Ins s' s` missing exactly the position `m`:

* `insF I x y : Z_{s'}(x, y) ⥤ Z_s(x, y)` inserts an identity column at `m`
  (`FixedWordRoofCompression.HD.insDat` of the identity functor); it is joined to the actual word-map functor
  `wordMap I.map` by an `eqToHom` natural transformation (`insNat`), so their nerve maps are
  homotopic;
* if `m` is not the first position, `insF` commutes strictly with the covariant endpoint action
  `Q(u) = covFFun u` of a word starting negatively (`covFFun_insF`).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

/-! ### Heterogeneous-equality tools -/

section Tools

variable {C : Type u} [Category.{v} C]

lemma hl {P P' Q : C} (a : P' = P) (f : P ⟶ Q) : HEq (eqToHom a ≫ f) f := by subst a; simp

lemma hr {P Q Q' : C} (f : P ⟶ Q) (b : Q = Q') : HEq (f ≫ eqToHom b) f := by subst b; simp

lemma hlr {P P' Q Q' : C} (a : P' = P) (f : P ⟶ Q) (b : Q = Q') :
    HEq (eqToHom a ≫ f ≫ eqToHom b) f := by subst a b; simp

lemma hc {A B D A' B' D' : C} (hA : A = A') (hB : B = B') (hD : D = D') {f : A ⟶ B}
    {f' : A' ⟶ B'} {g : B ⟶ D} {g' : B' ⟶ D'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hA hB hD; cases hf; cases hg; rfl

lemma he {A B A' B' : C} (h : A = B) (h' : A' = B') (hA : A = A') :
    HEq (eqToHom h) (eqToHom h') := by subst hA h h'; rfl

lemma hid {A B A' : C} (h : A = B) (hA : A = A') : HEq (eqToHom h) (𝟙 A') := by
  subst h hA; rfl

lemma hfwd {w : SWord} (G : Vtx w ⥤q C) {p p' : Fin w.n} (hp : p = p') (h : w.s p = true)
    (h' : w.s p' = true) : HEq (G.map (fwdGen w p h)) (G.map (fwdGen w p' h')) := by
  subst hp; rfl

lemma hbwd {w : SWord} (G : Vtx w ⥤q C) {p p' : Fin w.n} (hp : p = p') (h : w.s p = false)
    (h' : w.s p' = false) : HEq (G.map (bwdGen w p h)) (G.map (bwdGen w p' h')) := by
  subst hp; rfl

/-- Prefunctors on `Vtx w` agree when their objects agree and their generator columns are
`HEq`. -/
lemma pre_hext' {w : SWord} {G G' : Vtx w ⥤q C} (hob : ∀ i, G.obj i = G'.obj i)
    (hf : ∀ p (h : w.s p = true), HEq (G.map (fwdGen w p h)) (G'.map (fwdGen w p h)))
    (hb : ∀ p (h : w.s p = false), HEq (G.map (bwdGen w p h)) (G'.map (bwdGen w p h))) :
    G = G' :=
  pre_hext hob (gen_cases (P := fun {i j} (e : i ⟶ j) => HEq (G.map e) (G'.map e)) hf hb)

end Tools

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### The insertion functor -/

section InsF

variable {s' s : SWord} (I : Ins s' s)

/-- **Insert an identity column at `I.m`.** -/
def insF (x y : C) : Ham W s' x y ⥤ Ham W s x y :=
  mkF (insDat I (dataOf (𝟭 (Ham W s' x y))))

variable {x y : C}

@[simp] lemma insF_obj (B : Ham W s' x y) (k : Vtx s) :
    ((insF I x y).obj B).G.obj k = B.G.obj (toV (I.d k)) := rfl

@[simp] lemma insF_map_v {B B' : Ham W s' x y} (f : B ⟶ B') (k : Vtx s) :
    ((insF I x y).map f : HamHom _ _).v k = (f : HamHom B B').v (toV (I.d k)) := rfl

lemma insF_fwd_ne (B : Ham W s' x y) (p : Fin s.n) (h : s.s p = true) (hp : p.val ≠ I.m) :
    HEq (((insF I x y).obj B).G.map (fwdGen s p h))
      (B.G.map (fwdGen s' (I.pos p hp) ((I.sgn_pos p hp).trans h))) := by
  change HEq ((mkH (insDat I (dataOf (𝟭 (Ham W s' x y)))) B).G.map (fwdGen s p h)) _
  rw [mkH_map_fwd, insDat_cf_ne _ _ _ _ _ hp]
  exact hlr _ _ _

lemma insF_fwd_eq (B : Ham W s' x y) (p : Fin s.n) (h : s.s p = true) (hp : p.val = I.m) :
    HEq (((insF I x y).obj B).G.map (fwdGen s p h)) (𝟙 (B.G.obj (toV (I.d p.castSucc)))) := by
  change HEq ((mkH (insDat I (dataOf (𝟭 (Ham W s' x y)))) B).G.map (fwdGen s p h)) _
  rw [mkH_map_fwd, insDat_cf_eq _ _ _ _ _ hp]
  exact hid _ rfl

lemma insF_bwd_ne (B : Ham W s' x y) (p : Fin s.n) (h : s.s p = false) (hp : p.val ≠ I.m) :
    HEq (((insF I x y).obj B).G.map (bwdGen s p h))
      (B.G.map (bwdGen s' (I.pos p hp) ((I.sgn_pos p hp).trans h))) := by
  change HEq ((mkH (insDat I (dataOf (𝟭 (Ham W s' x y)))) B).G.map (bwdGen s p h)) _
  rw [mkH_map_bwd, insDat_cb_ne _ _ _ _ _ hp]
  exact hlr _ _ _

lemma insF_bwd_eq (B : Ham W s' x y) (p : Fin s.n) (h : s.s p = false) (hp : p.val = I.m) :
    HEq (((insF I x y).obj B).G.map (bwdGen s p h)) (𝟙 (B.G.obj (toV (I.d p.castSucc)))) := by
  change HEq ((mkH (insDat I (dataOf (𝟭 (Ham W s' x y)))) B).G.map (bwdGen s p h)) _
  rw [mkH_map_bwd, insDat_cb_eq _ _ _ _ _ hp]
  exact hid _ (congrArg B.G.obj (I.d_eq p hp).symm)

/-- **The comparison with the actual word-map functor.** -/
noncomputable def insNat (x y : C) : wordMap W I.map x y ⟶ insF I x y :=
  eqToHom (by rw [mkF_dataOf]; rfl) ≫ insHom I (dataOf (𝟭 (Ham W s' x y)))

end InsF

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### The covariant action at the first position -/

section CovF

variable {t' t : SWord} (I : Ins t' t) (hm : 0 < I.m) (ht' : 0 < t'.n) (ht : 0 < t.n)

include hm in
lemma fp_ne_m : (fp ht).val ≠ I.m := by
  change 0 ≠ I.m; omega

include hm in
lemma pos_fp : I.pos (fp ht) (fp_ne_m I hm ht) = fp ht' := by
  apply Fin.ext; rw [Ins.posv]
  change (if 0 < I.m then 0 else 0 - 1) = 0
  rw [ite_eq_left hm]

include hm in
lemma d_zero_iff (k : Fin (t.n + 1)) : I.d k = 0 ↔ k = 0 := by
  constructor
  · intro h; have h := congrArg Fin.val h; rw [Ins.dv] at h
    apply Fin.ext
    change (if k.val ≤ I.m then k.val else k.val - 1) = 0 at h
    change k.val = 0
    by_cases hc : k.val ≤ I.m
    · rw [ite_eq_left hc] at h; omega
    · rw [ite_eq_right hc] at h; omega
  · rintro rfl; exact I.d_zero

include hm in
lemma d_fp_succ : I.d (fp ht).succ = (fp ht').succ := by
  apply Fin.ext; rw [Ins.dv]
  change (if 1 ≤ I.m then 1 else 1 - 1) = 1
  rw [ite_eq_left (show 1 ≤ I.m from hm)]

include hm in
lemma d_fp_castSucc : I.d (fp ht).castSucc = (fp ht').castSucc := by
  rw [fp_castSucc, fp_castSucc]; exact I.d_zero

variable (hl' : t'.s (fp ht') = false) (hl : t.s (fp ht) = false) {y z z' : C} (u : z ⟶ z')
  (hu : W u)

include hm in
lemma obF_insF (A : Ham W t' z y) (k : Fin (t.n + 1)) :
    obF ((insF I z y).obj A) z' k = obF A z' (I.d k) := by
  unfold obF
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left ((d_zero_iff I hm k).2 hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk ((d_zero_iff I hm k).1 h))]; rfl

include hm in
lemma A_obF_d (A : Ham W t' z y) (p : Fin t.n) (hp : p.val = I.m) :
    A.G.obj (toV (I.d p.castSucc)) = obF A z' (I.d p.castSucc) := by
  unfold obF
  rw [ite_eq_right]; · rfl
  intro h; have h := congrArg Fin.val h; rw [Ins.dv] at h
  change (if p.val ≤ I.m then p.val else p.val - 1) = 0 at h
  rw [ite_eq_left hp.le] at h; omega

include hm hl hl' in
/-- **Insertion commutes with the covariant action on objects.** -/
theorem covF_insF (A : Ham W t' z y) :
    covF ht hl u hu ((insF I z y).obj A) = (insF I z' y).obj (covF ht' hl' u hu A) := by
  apply Ham.ext
  refine pre_hext' (fun k => obF_insF I hm A k) (fun p h => ?_) (fun p h => ?_)
  · change HEq ((mkPre _ (cfQ ht hl ((insF I z y).obj A)) (cbQ ht u _)).map (fwdGen t p h)) _
    rw [mkPre_map_fwd]
    refine (hlr _ _ _).trans ?_
    by_cases hp : p.val = I.m
    · refine (insF_fwd_eq I A p h hp).trans ?_
      refine HEq.trans ?_ (insF_fwd_eq I (covF ht' hl' u hu A) p h hp).symm
      rw [A_obF_d I hm A p hp]; rfl
    · refine (insF_fwd_ne I A p h hp).trans ?_
      refine HEq.trans ?_ (insF_fwd_ne I (covF ht' hl' u hu A) p h hp).symm
      change _ ≍ (mkPre _ (cfQ ht' hl' A) (cbQ ht' u A)).map _
      rw [mkPre_map_fwd]
      exact (hlr _ _ _).symm
  · change HEq ((mkPre _ (cfQ ht hl ((insF I z y).obj A)) (cbQ ht u _)).map (bwdGen t p h)) _
    rw [mkPre_map_bwd]
    by_cases hfp : p = fp ht
    · subst hfp
      rw [cbQ_fp]
      refine (hlr _ _ _).trans ?_
      refine HEq.trans ?_ (insF_bwd_ne I (covF ht' hl' u hu A) _ h (fp_ne_m I hm ht)).symm
      refine HEq.trans ?_ (hbwd _ (pos_fp I hm ht' ht) _ hl').symm
      change _ ≍ (mkPre _ (cfQ ht' hl' A) (cbQ ht' u A)).map _
      rw [mkPre_map_bwd, cbQ_fp]
      refine HEq.trans ?_ (hlr _ _ _).symm
      refine hc (congrArg A.G.obj (d_fp_succ I hm ht' ht))
        (congrArg A.G.obj (d_fp_castSucc I hm ht' ht)) rfl ?_
        (hc (congrArg A.G.obj (d_fp_castSucc I hm ht' ht)) rfl rfl
          (he _ _ (congrArg A.G.obj (d_fp_castSucc I hm ht' ht))) HEq.rfl)
      exact (insF_bwd_ne I A _ h (fp_ne_m I hm ht)).trans (hbwd _ (pos_fp I hm ht' ht) _ hl')
    · rw [cbQ_ne ht u _ h hfp]
      refine (hlr _ _ _).trans ?_
      by_cases hp : p.val = I.m
      · refine (insF_bwd_eq I A p h hp).trans ?_
        refine HEq.trans ?_ (insF_bwd_eq I (covF ht' hl' u hu A) p h hp).symm
        rw [A_obF_d I hm A p hp]; rfl
      · refine (insF_bwd_ne I A p h hp).trans ?_
        refine HEq.trans ?_ (insF_bwd_ne I (covF ht' hl' u hu A) p h hp).symm
        change _ ≍ (mkPre _ (cfQ ht' hl' A) (cbQ ht' u A)).map _
        rw [mkPre_map_bwd]
        have hne : I.pos p hp ≠ fp ht' := fun he => hfp (by
          apply Fin.ext; have h1 := congrArg Fin.val he; rw [Ins.posv] at h1
          change _ = 0 at h1
          change p.val = 0
          by_cases hc : p.val < I.m
          · rw [ite_eq_left hc] at h1; omega
          · rw [ite_eq_right hc] at h1; omega)
        rw [cbQ_ne ht' u A _ hne]
        exact (hlr _ _ _).symm

include hm hl hl' in
/-- **Insertion commutes with the covariant action.** -/
theorem covFFun_insF :
    insF I z y ⋙ covFFun ht hl u hu = covFFun ht' hl' u hu ⋙ insF I z' y := by
  refine CategoryTheory.Functor.hext (fun A => covF_insF I hm ht' ht hl' hl u hu A)
    fun A A' f => ?_
  refine hamHom_hext rfl rfl (heq_of_eq (covF_insF I hm ht' ht hl' hl u hu A))
    (heq_of_eq (covF_insF I hm ht' ht hl' hl u hu A')) _ _ fun k => ?_
  change vF ((insF I z y).map f) k ≍ vF f (I.d k)
  by_cases hk : (show Fin (t.n + 1) from k) = 0
  · obtain rfl : k = (0 : Fin (t.n + 1)) := hk
    rw [vF_zeroE, show I.d 0 = 0 from I.d_zero, vF_zeroE]
    exact he _ _ (by rw [obF_zero, obF_zero])
  · have hk' : I.d k ≠ 0 := fun h => hk ((d_zero_iff I hm k).1 h)
    rw [vF_ne _ hk, vF_ne _ hk']
    exact (hlr _ _ _).trans (hlr _ _ _).symm

end CovF

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins
