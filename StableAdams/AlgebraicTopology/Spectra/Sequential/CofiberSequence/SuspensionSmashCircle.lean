module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.Suspension
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential suspension is the smash with the circle: `Σ E ≅ E ∧ S¹`

* `xOf j`: the threshold `1`-simplex `t ↦ [t ≥ j]`; `cc x`: its circle coordinate (the Gamma circle action
  `Circle.act x 1`, the number of vertices sent to `0`), `cc_xOf`, `xOf_cc`, `map_xOf_lt/ge`;
* `toCirc : I ⟶ S¹`, the collapse of the based interval onto the retained circle `ptCircle`
  (`Circle.act_comp`);
* `ι E : E ⊗ Δ[1] ⟶ Σ E`, `fwd E : Σ E ⟶ E ∧ S¹` (`pushout.desc`), and the explicit levelwise inverse
  `inv E` (`e ∧ j ↦ ι(e, xOf j)`), a map of strict sequential spectra;
* **`suspIso E : Σ E ≅ E ∧ S¹`**.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Finset

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SuspSmash

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone
open StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofReflect StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The threshold `1`-simplex. -/
def xOf {k : SimplexCategoryᵒᵖ} (j : Fin (k.unop.len + 1)) : (Δ[1] : SSet.{0}).obj k :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun t => if t.val < j.val then 0 else 1, fun a b h => by
      have hab : a.val ≤ b.val := h
      show (if a.val < j.val then (0 : Fin 2) else 1) ≤ (if b.val < j.val then 0 else 1)
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact Fin.zero_le _
      · exact absurd (lt_of_le_of_lt hab h2) h1
      · exact le_refl _⟩)

lemma xOf_apply {k : SimplexCategoryᵒᵖ} (j : Fin (k.unop.len + 1)) (t : Fin (k.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (xOf j)).toOrderHom t = if t.val < j.val then 0 else 1 := by
  simp [xOf]

/-- The circle coordinate. -/
def cc {k : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{0}).obj k) : Fin (k.unop.len + 1) :=
  Circle.act (SSet.stdSimplex.objEquiv x).toOrderHom 1

lemma lt_one_iff (a : Fin 2) : a < 1 ↔ a = 0 := by fin_cases a <;> decide

lemma cnt_xOf {k : SimplexCategoryᵒᵖ} (j : Fin (k.unop.len + 1)) :
    Circle.cnt (SSet.stdSimplex.objEquiv (xOf j)).toOrderHom 1 = j.val := by
  unfold Circle.cnt
  rw [show (univ.filter fun t => (SSet.stdSimplex.objEquiv (xOf j)).toOrderHom t < 1) = Iio j by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_Iio, xOf_apply]
    split_ifs with h <;> simp [Fin.lt_def, h]]
  exact Fin.card_Iio j

lemma cc_xOf {k : SimplexCategoryᵒᵖ} (j : Fin (k.unop.len + 1)) : cc (xOf j) = j := by
  unfold cc Circle.act
  rw [dite_eq_left (by rw [cnt_xOf]; exact j.isLt)]
  exact Fin.ext (cnt_xOf j)

lemma ext1 {k : SimplexCategoryᵒᵖ} {x y : (Δ[1] : SSet.{0}).obj k}
    (h : ∀ t, (SSet.stdSimplex.objEquiv x).toOrderHom t = (SSet.stdSimplex.objEquiv y).toOrderHom t) :
    x = y :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

lemma const_apply (k : SimplexCategoryᵒᵖ) (i : Fin 2) (t : Fin (k.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 i k)).toOrderHom t = i := rfl

lemma xOf_zero (k : SimplexCategoryᵒᵖ) : xOf (0 : Fin (k.unop.len + 1)) = SSet.stdSimplex.const 1 1 k :=
  ext1 fun t => by rw [xOf_apply, const_apply]; simp

lemma map_apply {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (Δ[1] : SSet.{0}).obj k) (t) :
    (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ x)).toOrderHom t =
      (SSet.stdSimplex.objEquiv x).toOrderHom (θ.unop.toOrderHom t) := rfl

lemma map_xOf_lt {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (j : Fin (k.unop.len + 1))
    (h : Circle.cnt θ.unop.toOrderHom j < k'.unop.len + 1) :
    (Δ[1] : SSet.{0}).map θ (xOf j) = xOf (Circle.act θ.unop.toOrderHom j) := by
  have ha : Circle.act θ.unop.toOrderHom j = ⟨_, h⟩ := dite_eq_left h
  refine ext1 fun t => ?_
  rw [map_apply, xOf_apply, xOf_apply, ha]
  have := Circle.lt_iff_lt_cnt θ.unop.toOrderHom.monotone j t
  rw [Fin.lt_def] at this
  simp only [this]

lemma map_xOf_ge {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (j : Fin (k.unop.len + 1))
    (h : ¬ Circle.cnt θ.unop.toOrderHom j < k'.unop.len + 1) :
    (Δ[1] : SSet.{0}).map θ (xOf j) = SSet.stdSimplex.const 1 0 k' := by
  refine ext1 fun t => ?_
  rw [map_apply, xOf_apply, const_apply]
  have := (Circle.lt_iff_lt_cnt θ.unop.toOrderHom.monotone j t).2 (by have := t.isLt; omega)
  rw [Fin.lt_def] at this
  simp [this]

lemma act_ge {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) (j : Fin (k + 1)) (h : ¬ Circle.cnt θ j < l + 1) :
    Circle.act θ j = 0 := dite_eq_right h

lemma xOf_cc {k : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{0}).obj k)
    (h : Circle.cnt (SSet.stdSimplex.objEquiv x).toOrderHom 1 < k.unop.len + 1) : xOf (cc x) = x := by
  have ha : cc x = ⟨_, h⟩ := dite_eq_left h
  refine ext1 fun t => ?_
  rw [xOf_apply, ha]
  have := Circle.lt_iff_lt_cnt (SSet.stdSimplex.objEquiv x).toOrderHom.monotone 1 t
  dsimp only
  by_cases ht : t.val < Circle.cnt (SSet.stdSimplex.objEquiv x).toOrderHom 1
  · rw [ite_eq_left ht]; have h2 := this.2 ht; rw [lt_one_iff] at h2; exact h2.symm
  · rw [ite_eq_right ht]
    have h2 : ¬ (SSet.stdSimplex.objEquiv x).toOrderHom t < 1 := fun h' => ht (this.1 h')
    rw [lt_one_iff] at h2
    generalize (SSet.stdSimplex.objEquiv x).toOrderHom t = a at h2 ⊢
    fin_cases a <;> simp_all

lemma eq_c0 {k : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{0}).obj k)
    (h : ¬ Circle.cnt (SSet.stdSimplex.objEquiv x).toOrderHom 1 < k.unop.len + 1) :
    x = SSet.stdSimplex.const 1 0 k := by
  refine ext1 fun t => ?_
  rw [const_apply]
  have := (Circle.lt_iff_lt_cnt (SSet.stdSimplex.objEquiv x).toOrderHom.monotone 1 t).2
    (by have := t.isLt; omega)
  exact (lt_one_iff _).1 this

lemma cc_c0 (k : SimplexCategoryᵒᵖ) : cc (SSet.stdSimplex.const 1 0 k) = 0 := by
  unfold cc
  apply act_ge
  unfold Circle.cnt
  rw [filter_true_of_mem (fun t _ => by rw [const_apply]; decide)]
  simp

/-- `I ⟶ S¹`: the circle coordinate. -/
def toCirc : ptI ⟶ ptCircle.{0} where
  app k := ⟨fun x => (⟨cc x⟩ : ULift _), by
    change (⟨cc (SSet.stdSimplex.const 1 1 k)⟩ : ULift _) = ⟨0⟩
    rw [← xOf_zero, cc_xOf]⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x => by
    change (⟨cc ((Δ[1] : SSet.{0}).map θ x)⟩ : ULift _) = ⟨Circle.act θ.unop.toOrderHom (cc x)⟩
    congr 1
    unfold cc
    rw [Circle.act_comp (SSet.stdSimplex.objEquiv x).toOrderHom.monotone]
    rfl)

/-! ### The comparison maps -/

/-- A simplex as an element of `K₊`. -/
abbrev pl {K : SSet.{0}} {k : SimplexCategoryᵒᵖ} (x : K.obj k) : ((plus.obj K).obj k : Type) := some x

/-- A circle coordinate as an element of `S¹`. -/
abbrev cpt {k : SimplexCategoryᵒᵖ} (j : Fin (k.unop.len + 1)) : (ptCircle.{0}.obj k : Type) := ⟨j⟩

/-- The circle coordinate of an element of `S¹`. -/
abbrev dn {k : SimplexCategoryᵒᵖ} (j : (ptCircle.{0}.obj k : Type)) : Fin (k.unop.len + 1) := ULift.down j

/-- An element `e ∧ y` of `(E ⊗ K)ₙ`. -/
abbrev tmk (E : Spectrum.{0}) {K : SSet.{0}} {n : ℕ} {k : SimplexCategoryᵒᵖ} (e : (E.E n).obj k)
    (y : (plus.obj K).obj k) : (((tensor E K).E n).obj k : Type) := PointedSmash.mk e y

/-- Evaluation of a map of spectra on an element. -/
abbrev ev {X Y : Spectrum.{0}} (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.E n).obj k) :
    (Y.E n).obj k :=
  ((f.f n).app k).toFun x

lemma ev_comp {X Y Z : Spectrum.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.E n).obj k) : ev (f ≫ g) n k x = ev g n k (ev f n k x) := rfl

lemma ev_congr {X Y : Spectrum.{0}} {f g : X ⟶ Y} (h : f = g) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.E n).obj k) : ev f n k x = ev g n k x := by rw [h]

lemma ev_point {X Y : Spectrum.{0}} (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ev f n k ((X.E n).obj k).point = ((Y.E n).obj k).point := ((f.f n).app k).map_point

lemma ev_nat {X Y : Spectrum.{0}} (f : X ⟶ Y) (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (X.E n).obj k) : ev f n k' (((X.E n).map θ).toFun x) = (((Y.E n).map θ).toFun (ev f n k x)) :=
  app_naturality_toFun (f.f n) θ x

lemma ev_zero {Y : Spectrum.{0}} (f : Spectrum.zero ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((Spectrum.zero : Spectrum.{0}).E n).obj k) : ev f n k x = ((Y.E n).obj k).point := by
  have hs : ∀ a b : (PtSSet.pt.{0}.obj k), a = b := fun a b => Subsingleton.elim a b
  obtain rfl : x = (((Spectrum.zero : Spectrum.{0}).E n).obj k).point := hs _ _
  exact ev_point f n k

/-- The inclusion `E ⊗ Δ[1] ⟶ Σ E`. -/
abbrev ι (E : Spectrum.{0}) : tensor E Δ[1] ⟶ susp E :=
  pushout.inr (toZ E) (endIncl E) ≫ pushout.inr (toZ E) (coneIncl E)

lemma vtx_app (k : SimplexCategoryᵒᵖ) (u : (𝟙_ SSet.{0}).obj k) :
    (StablePushoutMayerVietoris.vtx 1).app k u = xOf (0 : Fin (k.unop.len + 1)) :=
  ext1 fun t => by rw [xOf_apply]; simp; rfl

lemma v0_app (k : SimplexCategoryᵒᵖ) (u : (𝟙_ SSet.{0}).obj k) :
    v0.app k u = SSet.stdSimplex.const 1 0 k :=
  ext1 fun t => rfl

lemma ι_xOf_zero (E : Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) (e : (E.E n).obj k) :
    ev (ι E) n k (tmk E e (pl (xOf (0 : Fin (k.unop.len + 1))))) =
      (((susp E).E n).obj k).point := by
  obtain ⟨u⟩ : Nonempty ((𝟙_ SSet.{0}).obj k) := ⟨PUnit.unit⟩
  have h := ev_congr (congrArg (· ≫ pushout.inr (toZ E) (coneIncl E))
    (pushout.condition (f := toZ E) (g := endIncl E))) n k (tmk E e (pl u))
  simp only [Category.assoc] at h
  rw [ev_comp, ev_zero] at h
  change _ = ev (ι E) n k (tmk E e (pl ((StablePushoutMayerVietoris.vtx 1).app k u))) at h
  rw [vtx_app] at h
  exact h.symm

lemma ι_c0 (E : Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) (e : (E.E n).obj k) :
    ev (ι E) n k (tmk E e (pl (SSet.stdSimplex.const 1 0 k))) =
      (((susp E).E n).obj k).point := by
  obtain ⟨u⟩ : Nonempty ((𝟙_ SSet.{0}).obj k) := ⟨PUnit.unit⟩
  have h := ev_congr (pushout.condition (f := toZ E) (g := coneIncl E)) n k (tmk E e (pl u))
  rw [ev_comp, ev_zero] at h
  change _ = ev (ι E) n k (tmk E e (pl (v0.app k u))) at h
  rw [v0_app] at h
  exact h.symm

lemma toCirc_apply (k : SimplexCategoryᵒᵖ) (x : (Δ[1] : SSet.{0}).obj k) :
    (toCirc.app k).toFun x = cpt (cc x) := rfl

lemma coneIncl_toCirc (E : Spectrum.{0}) :
    coneIncl E ≫ coneToSmash E ≫ smashRMapRight E toCirc = toZ E ≫ Spectrum.fromZero _ := by
  rw [← Category.assoc, coneIncl_coneToSmash]
  refine hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun e y => ?_
  change ev (smR E (plus.map v0 ≫ collapse) ≫ smashRMapRight E toCirc) n k (tmk E e y) =
    ev (toZ E ≫ Spectrum.fromZero _) n k (tmk E e y)
  rw [ev_comp (toZ E), ev_zero]
  cases y with
  | none =>
    have hp : tmk E e (none : Option ((𝟙_ SSet.{0}).obj k)) =
        (((tensor E (𝟙_ SSet.{0})).E n).obj k).point := PointedSmash.mk_point_right e
    rw [hp, ev_point]
  | some u =>
    change PointedSmash.mk e ((toCirc.app k).toFun (v0.app k u)) = _
    rw [toCirc_apply, v0_app, cc_c0]
    exact PointedSmash.mk_point_right _

/-- `Σ E ⟶ E ∧ S¹`. -/
def fwd (E : Spectrum.{0}) : susp E ⟶ smashR E ptCircle :=
  pushout.desc (Spectrum.fromZero _) (coneToSmash E ≫ smashRMapRight E toCirc) (coneIncl_toCirc E).symm

lemma ι_fwd (E : Spectrum.{0}) : ι E ≫ fwd E = smR E (collapse ≫ toCirc) := by
  rw [ι, Category.assoc, fwd, pushout.inr_desc, coneToSmash, ← Category.assoc, pushout.inr_desc]
  exact hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

lemma ev_ι_fwd (E : Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) (e : (E.E n).obj k)
    (x : (Δ[1] : SSet.{0}).obj k) :
    ev (fwd E) n k (ev (ι E) n k (tmk E e (pl x))) = PointedSmash.mk e (cpt (cc x)) :=
  ev_congr (ι_fwd E) n k (tmk E e (pl x))

/-- The levelwise inverse `e ∧ j ↦ ι(e, xOf j)`. -/
def invF (E : Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    PointedSmash.obj ((E.E n).obj k) (ptCircle.obj k) ⟶ ((susp E).E n).obj k :=
  PointedSmash.lift (fun e j => ev (ι E) n k (tmk E e (pl (xOf (dn j)))))
    (fun j => by
      change ev (ι E) n k (tmk E ((E.E n).obj k).point (pl (xOf (dn j)))) = _
      have hp : tmk E ((E.E n).obj k).point (pl (xOf (dn j))) = (((tensor E Δ[1]).E n).obj k).point :=
        PointedSmash.mk_point_left _
      rw [hp]
      exact ev_point (ι E) n k)
    (fun e => ι_xOf_zero E n k e)

lemma invF_mk (E : Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) (e : (E.E n).obj k)
    (j : ptCircle.obj k) :
    (invF E n k).toFun (PointedSmash.mk e j) = ev (ι E) n k (tmk E e (pl (xOf (dn j)))) :=
  rfl

/-- The levelwise inverse as a map of pointed simplicial sets. -/
def invP (E : Spectrum.{0}) (n : ℕ) : (smashR E ptCircle).E n ⟶ (susp E).E n where
  app k := invF E n k
  naturality k k' θ := PointedSmash.hom_ext fun e j => by
    change (invF E n k').toFun (PointedSmash.mk ((E.E n).map θ |>.toFun e) ((ptCircle.map θ).toFun j)) =
      ((susp E).E n |>.map θ).toFun ((invF E n k).toFun (PointedSmash.mk e j))
    rw [invF_mk, invF_mk]
    refine Eq.trans ?_ (ev_nat (ι E) n θ (tmk E e (pl (xOf (dn j)))))
    change ev (ι E) n k' (tmk E ((E.E n).map θ |>.toFun e) (pl (xOf (dn ((ptCircle.map θ).toFun j))))) =
      ev (ι E) n k' (tmk E ((E.E n).map θ |>.toFun e) (pl ((Δ[1] : SSet.{0}).map θ (xOf (dn j)))))
    by_cases h : Circle.cnt θ.unop.toOrderHom (dn j) < k'.unop.len + 1
    · rw [map_xOf_lt θ _ h]; rfl
    · rw [map_xOf_ge θ _ h, ι_c0]
      change ev (ι E) n k' (tmk E _ (pl (xOf (Circle.act θ.unop.toOrderHom (dn j))))) = _
      rw [act_ge _ _ h, ι_xOf_zero]

/-- **The inverse** `E ∧ S¹ ⟶ Σ E`. -/
def inv (E : Spectrum.{0}) : smashR E ptCircle ⟶ susp E :=
  ⟨invP E, fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c e j => by
    change (invF E (n + 1) k).toFun (PointedSmash.mk (((E.σ n).app k).toFun (PointedSmash.mk c e)) j) =
      (((susp E).σ n).app k).toFun (PointedSmash.mk c ((invF E n k).toFun (PointedSmash.mk e j)))
    rw [invF_mk, invF_mk]
    exact Hom.comm_apply (ι E) n k c (tmk E e (pl (xOf (dn j))))⟩

lemma fwd_inv (E : Spectrum.{0}) : fwd E ≫ inv E = 𝟙 _ := by
  refine pushout.hom_ext (Spectrum.fromZero_ext _ |>.trans (Spectrum.fromZero_ext _).symm) ?_
  refine pushout.hom_ext (Spectrum.fromZero_ext _ |>.trans (Spectrum.fromZero_ext _).symm) ?_
  rw [Category.comp_id, ← Category.assoc, ← Category.assoc]
  change ι E ≫ fwd E ≫ inv E = ι E
  refine hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun e y => ?_
  change (invF E n k).toFun (ev (fwd E) n k (ev (ι E) n k (tmk E e y))) =
    ev (ι E) n k (tmk E e y)
  cases y with
  | none =>
    have hp : tmk E e (none : Option ((Δ[1] : SSet.{0}).obj k)) =
        (((tensor E Δ[1]).E n).obj k).point := PointedSmash.mk_point_right e
    rw [hp, ev_point, ev_point]
    exact (invF E n k).map_point
  | some x =>
    change (invF E n k).toFun (ev (fwd E) n k (ev (ι E) n k (tmk E e (pl x)))) =
      ev (ι E) n k (tmk E e (pl x))
    rw [ev_ι_fwd, invF_mk]
    by_cases h : Circle.cnt (SSet.stdSimplex.objEquiv x).toOrderHom 1 < k.unop.len + 1
    · change ev (ι E) n k (tmk E e (pl (xOf (cc x)))) = _
      rw [xOf_cc x h]
    · obtain rfl := eq_c0 x h
      change ev (ι E) n k (tmk E e (pl (xOf (cc (SSet.stdSimplex.const 1 0 k))))) = _
      rw [cc_c0, ι_xOf_zero, ι_c0]

lemma inv_fwd (E : Spectrum.{0}) : inv E ≫ fwd E = 𝟙 _ :=
  hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun e j => by
    change ev (fwd E) n k ((invF E n k).toFun (PointedSmash.mk e j)) = PointedSmash.mk e j
    rw [invF_mk, ev_ι_fwd, cc_xOf]
    rfl

/-- **`Σ E ≅ E ∧ S¹`.** -/
def suspIso (E : Spectrum.{0}) : susp E ≅ smashR E ptCircle where
  hom := fwd E
  inv := inv E
  hom_inv_id := fwd_inv E
  inv_hom_id := inv_fwd E

end StableAdams.ConnectiveComplexKTheory.SymStab.SuspSmash
