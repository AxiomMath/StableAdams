module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TensorCotensor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SequentialMappingCone.SequentialCone

open PtSSet PointedSmash CircleQuotient

abbrev interval : SSet.{u} := Δ[1]

def endpoint (i : Fin 2) (k : SimplexCategoryᵒᵖ) : interval.obj k :=
  ofMono ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩

@[simp] theorem interval_map_endpoint (i : Fin 2) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    interval.map θ (endpoint i k) = endpoint i l := rfl

def maxInterval {k : SimplexCategoryᵒᵖ} (t s : interval.obj k) : interval.obj k :=
  ofMono ⟨fun j ↦ max (toMono t j) (toMono s j), fun _ _ h ↦
    max_le_max ((toMono t).monotone h) ((toMono s).monotone h)⟩

@[simp] theorem maxInterval_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (t s : interval.obj k) :
    maxInterval (interval.map θ t) (interval.map θ s) = interval.map θ (maxInterval t s) := rfl

@[simp] theorem maxInterval_zero {k : SimplexCategoryᵒᵖ} (t : interval.obj k) :
    maxInterval t (endpoint 0 k) = t := by
  calc
    _ = ofMono (toMono t) := congrArg ofMono (by ext j; exact max_eq_left (Fin.zero_le _))
    _ = t := ofMono_toMono t

@[simp] theorem maxInterval_one {k : SimplexCategoryᵒᵖ} (t : interval.obj k) :
    maxInterval t (endpoint 1 k) = endpoint 1 k := by
  apply congrArg ofMono
  ext j
  exact max_eq_right (Fin.le_last _)

@[simp] theorem maxInterval_one_left {k : SimplexCategoryᵒᵖ} (t : interval.obj k) :
    maxInterval (endpoint 1 k) t = endpoint 1 k := by
  apply congrArg ofMono
  ext j
  exact max_eq_left (Fin.le_last _)

abbrev pointedInterval : PtSSet.{u} where
  obj k := ⟨interval.obj k, endpoint 1 k⟩
  map θ := ⟨interval.map θ, interval_map_endpoint 1 θ⟩
  map_id k := Pointed.Hom.ext (funext fun x ↦ congrArg (fun f : interval.obj k ⟶ interval.obj k ↦ f x) (CategoryTheory.Functor.map_id interval k))
  map_comp θ ψ := Pointed.Hom.ext (funext fun x ↦ congrArg (fun f : interval.obj _ ⟶ interval.obj _ ↦ f x) (CategoryTheory.Functor.map_comp interval θ ψ))

abbrev external (E : Spectrum.{u}) (K : PtSSet.{u}) : Spectrum.{u} where
  E n := smash (E.E n) K
  σ n := PtSSet.assocInv _ _ _ ≫ smashMap (E.σ n) (𝟙 K)

@[simp] theorem external_structure (E : Spectrum.{u}) (K : PtSSet.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (u : ptCircle.obj k) (a : (E.E n).obj k) (t : K.obj k) :
    (((external E K).σ n).app k).toFun (mk u (mk a t)) =
      mk (((E.σ n).app k).toFun (mk u a)) t := rfl

def externalMap {E F : Spectrum.{u}} (f : E ⟶ F) {K L : PtSSet.{u}} (g : K ⟶ L) :
    external E K ⟶ external F L :=
  ⟨fun n ↦ smashMap (f.f n) g, fun n ↦ NatTrans.ext <| funext fun k ↦
    PointedSmash.hom_ext_right fun u a t ↦ congrArg (fun z ↦ mk z ((g.app k).toFun t))
      (Spectrum.Hom.comm_apply f n k u a)⟩

abbrev cone (E : Spectrum.{u}) : Spectrum.{u} := external E pointedInterval
abbrev suspension (E : Spectrum.{u}) : Spectrum.{u} := external E ptCircle

def inclusion (E : Spectrum.{u}) : E ⟶ cone E :=
  ⟨fun _ ↦ {
    app k := ⟨fun a ↦ mk a (endpoint 0 k), mk_point_left _⟩
    naturality _ _ _ := Pointed.Hom.ext (funext fun _ ↦ rfl) },
   fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl⟩

@[simp] theorem inclusion_apply (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) : ((inclusion E).f n |>.app k).toFun a = mk a (endpoint 0 k) := rfl

def intervalQuot : pointedInterval.{u} ⟶ ptCircle where
  app k := ⟨quot.app k, quot_eq_of_const _ (fun _ _ ↦ rfl)⟩
  naturality k l θ := by
    apply Pointed.Hom.ext
    funext t
    exact NatTrans.naturality_apply quot θ t

def quotient (E : Spectrum.{u}) : cone E ⟶ suspension E := externalMap (𝟙 E) intervalQuot

@[simp] theorem quotient_apply (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) (t : interval.obj k) :
    ((quotient E).f n |>.app k).toFun (mk a t) = mk a (quot.app k t) := rfl

@[simp] theorem quotient_inclusion (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) :
    ((quotient E).f n |>.app k).toFun (((inclusion E).f n |>.app k).toFun a) =
      ((suspension E).E n |>.obj k).point := by
  change mk a (quot.app k (endpoint 0 k)) = _
  rw [quot_eq_of_const _ (fun _ _ ↦ rfl), mk_point_right]

def contraction (E : Spectrum.{u}) : Spectrum.tensor (cone E) interval ⟶ cone E :=
  ⟨fun n ↦ {
    app k := PointedSmash.lift (fun z s ↦ Option.elim s ((cone E).E n |>.obj k).point
      (fun s ↦ (PointedSmash.lift (fun a t ↦ mk a (maxInterval t s))
        (fun _ ↦ mk_point_left _) (fun a ↦ by change mk (Y := pointedInterval.obj k) a (maxInterval (endpoint 1 k) s) = _; rw [maxInterval_one_left, mk_point_right])).toFun z))
      (fun s ↦ by
        cases s with
        | none => rfl
        | some s => exact (PointedSmash.lift _ _ _).map_point) (fun _ ↦ rfl)
    naturality k l θ := by
      apply PointedSmash.hom_ext
      intro z s
      obtain ⟨a,t,rfl⟩ := mk_surjective z
      cases s with
      | none => exact ((cone E).E n |>.map θ).map_point.symm
      | some s => rfl },
   fun n ↦ NatTrans.ext <| funext fun k ↦ PointedSmash.hom_ext_right fun u z s ↦ by
     obtain ⟨a,t,rfl⟩ := mk_surjective z
     cases s with
     | none =>
       exact (((cone E).σ n).app k).map_point.symm.trans
         (congrArg (((cone E).σ n).app k).toFun (mk_point_right u).symm)
     | some s => rfl⟩

@[simp] theorem contraction_apply (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) (t s : interval.obj k) :
    ((contraction E).f n |>.app k).toFun (mk (mk a t) (some s)) = mk a (maxInterval t s) := rfl

@[simp] theorem contraction_zero (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : ((cone E).E n).obj k) :
    ((contraction E).f n |>.app k).toFun (mk z (some (endpoint 0 k))) = z := by
  obtain ⟨a,t,rfl⟩ := mk_surjective z
  change mk a (maxInterval t (endpoint 0 k)) = mk a t
  rw [maxInterval_zero]

@[simp] theorem contraction_one (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : ((cone E).E n).obj k) :
    ((contraction E).f n |>.app k).toFun (mk z (some (endpoint 1 k))) =
      ((cone E).E n |>.obj k).point := by
  obtain ⟨a,t,rfl⟩ := mk_surjective z
  change mk (Y := pointedInterval.obj k) a (maxInterval t (endpoint 1 k)) = _
  rw [maxInterval_one, mk_point_right]



theorem endpoint_ne (k : SimplexCategoryᵒᵖ) : endpoint (0 : Fin 2) k ≠ endpoint 1 k := by
  intro h
  have := congrArg (fun t ↦ toMono t 0) h
  exact Fin.zero_ne_one this

theorem inclusion_injective (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (((inclusion E).f n).app k).toFun := by
  intro a b h
  rcases (PointedSmash.mk_eq_mk_iff _ _ _ _).1 h with h | h
  · exact h.1
  · have ha : a = ((E.E n).obj k).point := h.1.resolve_right (endpoint_ne k)
    have hb : b = ((E.E n).obj k).point := h.2.resolve_right (endpoint_ne k)
    exact ha.trans hb.symm

instance inclusion_mono (E : Spectrum.{u}) (n : ℕ) : Mono ((inclusion E).f n) :=
  (PtSSet.mono_iff_injective _).2 (inclusion_injective E n)

def tensorEndpoint (E : Spectrum.{u}) (i : Fin 2) : E ⟶ Spectrum.tensor E interval :=
  ⟨fun _ ↦ {
    app k := ⟨fun a ↦ mk a (some (endpoint i k)), mk_point_left _⟩
    naturality _ _ _ := Pointed.Hom.ext (funext fun _ ↦ rfl) },
   fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl⟩

def tensorQuot (E : Spectrum.{u}) : Spectrum.tensor E interval ⟶ cone E :=
  externalMap (𝟙 E) (PtSSet.plusLift (𝟙 interval))

@[simp] theorem tensorQuot_apply (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) (t : interval.obj k) :
    (((tensorQuot E).f n).app k).toFun (mk a (some t)) = mk a t := rfl

@[simp] theorem tensorEndpoint_zero_quot (E : Spectrum.{u}) :
    tensorEndpoint E 0 ≫ tensorQuot E = inclusion E := rfl

@[simp] theorem tensorEndpoint_one_quot (E : Spectrum.{u}) :
    tensorEndpoint E 1 ≫ tensorQuot E = Spectrum.toZero E ≫ Spectrum.fromZero (cone E) := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext a
  exact mk_point_right a

private theorem kill_endpoint {E F : Spectrum.{u}} (f : Spectrum.tensor E interval ⟶ F)
    (h : tensorEndpoint E 1 ≫ f = Spectrum.toZero E ≫ Spectrum.fromZero F)
    (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : (E.E n).obj k) :
    ((f.f n).app k).toFun (mk a (some (endpoint 1 k))) = ((F.E n).obj k).point :=
  congrArg (fun g : E ⟶ F ↦ ((g.f n).app k).toFun a) h

def coneDesc {E F : Spectrum.{u}} (f : Spectrum.tensor E interval ⟶ F)
    (h : tensorEndpoint E 1 ≫ f = Spectrum.toZero E ≫ Spectrum.fromZero F) : cone E ⟶ F :=
  ⟨fun n ↦ {
    app k := PointedSmash.lift (fun a t ↦ ((f.f n).app k).toFun (mk a (some t)))
      (fun t ↦ by rw [mk_point_left]; exact ((f.f n).app k).map_point)
      (fun a ↦ kill_endpoint f h n k a)
    naturality k l θ := PointedSmash.hom_ext fun a t ↦
      PtSSet.app_naturality_toFun (f.f n) θ (mk a (some t)) },
   fun n ↦ NatTrans.ext <| funext fun k ↦ PointedSmash.hom_ext_right fun u a t ↦
     Spectrum.Hom.comm_apply f n k u (mk a (some t))⟩

@[simp] theorem coneDesc_apply {E F : Spectrum.{u}} (f : Spectrum.tensor E interval ⟶ F) (h)
    (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : (E.E n).obj k) (t : interval.obj k) :
    (((coneDesc f h).f n).app k).toFun (mk a t) =
      ((f.f n).app k).toFun (mk a (some t)) := rfl

@[simp] theorem tensorQuot_coneDesc {E F : Spectrum.{u}} (f : Spectrum.tensor E interval ⟶ F) (h) :
    tensorQuot E ≫ coneDesc f h = f := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a t
  cases t with
  | none =>
    change (((coneDesc f h).f n).app k).toFun (mk a (pointedInterval.obj k).point) =
      ((f.f n).app k).toFun (mk a ((plus.obj interval).obj k).point)
    rw [mk_point_right, mk_point_right]
    exact (((coneDesc f h).f n).app k).map_point.trans ((f.f n).app k).map_point.symm
  | some t => rfl

theorem tensorQuot_hom_ext {E F : Spectrum.{u}} {f g : cone E ⟶ F}
    (h : tensorQuot E ≫ f = tensorQuot E ≫ g) : f = g := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a t
  exact congrArg (fun v : Spectrum.tensor E interval ⟶ F ↦
    ((v.f n).app k).toFun (mk a (some t))) h

def cut (k : SimplexCategoryᵒᵖ) (j : ptCircle.obj k) : interval.obj k :=
  ofMono (Circle.uncut j.down)

@[simp] theorem cut_point (k : SimplexCategoryᵒᵖ) :
    cut k (ptCircle.obj k).point = endpoint 1 k := by
  apply congrArg ofMono
  ext t
  change (if t.val < 0 then (0 : Fin 2) else 1).val = 1
  simp

@[simp] theorem quot_cut (k : SimplexCategoryᵒᵖ) (j : ptCircle.obj k) : quot.app k (cut k j) = j := by
  change ULift.up (Circle.act (Circle.uncut j.down) 1) = j
  rw [Circle.act_uncut]
  rfl

private theorem cut_quot_cases (k : SimplexCategoryᵒᵖ) (t : interval.obj k) :
    cut k (quot.app k t) = t ∨ t = endpoint 0 k := by
  by_cases h : ∃ j, toMono t j ≠ 0
  · left
    change ofMono (Circle.uncut (Circle.act (toMono t) 1)) = t
    rw [Circle.uncut_act _ h, ofMono_toMono]
  · right
    push Not at h
    rw [← ofMono_toMono t]
    apply congrArg ofMono
    ext j
    exact congrArg Fin.val (h j)

private theorem descApp_quot {A Z : Pointed.{u}} (k : SimplexCategoryᵒᵖ)
    (f : PointedSmash.obj A (pointedInterval.obj k) ⟶ Z)
    (h : ∀ a, f.toFun (mk a (endpoint 0 k)) = Z.point) (a : A) (t : interval.obj k) :
    f.toFun (mk a (cut k (quot.app k t))) = f.toFun (mk a t) := by
  rcases cut_quot_cases k t with he | he
  · rw [he]
  · rw [he, quot_eq_of_const _ (fun _ _ ↦ rfl), cut_point]
    change f.toFun (mk a (pointedInterval.obj k).point) = _
    rw [mk_point_right, f.map_point, h a]

private theorem kill_inclusion {E F : Spectrum.{u}} (f : cone E ⟶ F)
    (h : inclusion E ≫ f = Spectrum.toZero E ≫ Spectrum.fromZero F)
    (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : (E.E n).obj k) :
    ((f.f n).app k).toFun (mk a (endpoint 0 k)) = ((F.E n).obj k).point :=
  congrArg (fun g : E ⟶ F ↦ ((g.f n).app k).toFun a) h

def suspensionDesc {E F : Spectrum.{u}} (f : cone E ⟶ F)
    (h : inclusion E ≫ f = Spectrum.toZero E ≫ Spectrum.fromZero F) : suspension E ⟶ F :=
  ⟨fun n ↦ {
    app k := PointedSmash.lift (fun a j ↦ ((f.f n).app k).toFun (mk a (cut k j)))
      (fun j ↦ by rw [mk_point_left]; exact ((f.f n).app k).map_point)
      (fun a ↦ by rw [cut_point]; change ((f.f n).app k).toFun (mk a (pointedInterval.obj k).point) = _
                  rw [mk_point_right]; exact ((f.f n).app k).map_point)
    naturality k l θ := by
      apply PointedSmash.hom_ext
      intro a j
      change ((f.f n).app l).toFun (mk (((E.E n).map θ).toFun a)
        (cut l ((ptCircle.map θ).toFun j))) =
        ((F.E n).map θ).toFun (((f.f n).app k).toFun (mk a (cut k j)))
      have hj : (ptCircle.map θ).toFun j = quot.app l (interval.map θ (cut k j)) := by
        rw [NatTrans.naturality_apply, quot_cut]
        rfl
      rw [hj, descApp_quot l ((f.f n).app l) (kill_inclusion f h n l)]
      exact PtSSet.app_naturality_toFun (f.f n) θ (mk a (cut k j)) },
   fun n ↦ NatTrans.ext <| funext fun k ↦ PointedSmash.hom_ext_right fun u a j ↦
     Spectrum.Hom.comm_apply f n k u (mk a (cut k j))⟩

@[simp] theorem quotient_suspensionDesc {E F : Spectrum.{u}} (f : cone E ⟶ F) (h) :
    quotient E ≫ suspensionDesc f h = f := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a t
  exact descApp_quot k ((f.f n).app k) (kill_inclusion f h n k) a t

theorem quotient_hom_ext {E F : Spectrum.{u}} {f g : suspension E ⟶ F}
    (h : quotient E ≫ f = quotient E ≫ g) : f = g := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a j
  have := congrArg (fun v : cone E ⟶ F ↦ ((v.f n).app k).toFun (mk a (cut k j))) h
  change ((f.f n).app k).toFun (mk a (quot.app k (cut k j))) =
    ((g.f n).app k).toFun (mk a (quot.app k (cut k j))) at this
  simpa only [quot_cut] using this

@[simp] theorem inclusion_quotient (E : Spectrum.{u}) :
    inclusion E ≫ quotient E = Spectrum.toZero E ≫ Spectrum.fromZero (suspension E) := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  exact Pointed.Hom.ext (funext (quotient_inclusion E n k))

def suspensionPushoutCocone (E : Spectrum.{u}) :
    PushoutCocone (inclusion E) (Spectrum.toZero E) :=
  PushoutCocone.mk (quotient E) (Spectrum.fromZero (suspension E)) (inclusion_quotient E)

def suspensionPushoutIsColimit (E : Spectrum.{u}) : IsColimit (suspensionPushoutCocone E) := by
  apply PushoutCocone.isColimitAux'
  intro s
  refine ⟨suspensionDesc s.inl (s.condition.trans (by rw [Spectrum.fromZero_ext s.inr])), ?_, ?_, ?_⟩
  · exact quotient_suspensionDesc _ _
  · exact (Spectrum.fromZero_ext _).trans (Spectrum.fromZero_ext _).symm
  · intro m hm₁ _
    apply quotient_hom_ext
    exact hm₁.trans (quotient_suspensionDesc _ _).symm

def coneFunctor : Spectrum.{u} ⥤ Spectrum.{u} where
  obj := cone
  map f := externalMap f (𝟙 pointedInterval)
  map_id _ := Spectrum.hom_ext fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl
  map_comp _ _ := Spectrum.hom_ext fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl

def suspensionFunctor : Spectrum.{u} ⥤ Spectrum.{u} where
  obj := suspension
  map f := externalMap f (𝟙 ptCircle)
  map_id _ := Spectrum.hom_ext fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl
  map_comp _ _ := Spectrum.hom_ext fun _ ↦ NatTrans.ext <| funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl

theorem inclusion_natural {E F : Spectrum.{u}} (f : E ⟶ F) :
    f ≫ inclusion F = inclusion E ≫ coneFunctor.map f := rfl

theorem quotient_natural {E F : Spectrum.{u}} (f : E ⟶ F) :
    coneFunctor.map f ≫ quotient F = quotient E ≫ suspensionFunctor.map f := by
  apply Spectrum.hom_ext
  intro n
  exact NatTrans.ext <| funext fun k ↦ PointedSmash.hom_ext fun _ _ ↦ rfl

open MonoidalCategory in
def contractionSSet (E : Spectrum.{u}) (n : ℕ) :
    toSSet.obj ((cone E).E n) ⊗ interval ⟶ toSSet.obj ((cone E).E n) where
  app k := TypeCat.ofHom fun z ↦ ((contraction E).f n |>.app k).toFun (mk z.1 (some z.2))
  naturality k l θ := by
    ext z
    exact PtSSet.app_naturality_toFun ((contraction E).f n) θ (mk z.1 (some z.2))

theorem contractionSSet_zero (E : Spectrum.{u}) (n : ℕ) :
    SSet.ι₀ ≫ contractionSSet E n = 𝟙 _ := by
  ext k z
  exact contraction_zero E n k z

theorem contractionSSet_one (E : Spectrum.{u}) (n : ℕ) :
    SSet.ι₁ ≫ contractionSSet E n =
      toSSet.map (PtSSet.toPt ((cone E).E n) ≫ PtSSet.fromPt ((cone E).E n)) := by
  ext k z
  exact contraction_one E n k z

theorem cone_level_weak (E : Spectrum.{u}) : Spectrum.IsLevelWeakEquivalence (Spectrum.toZero (cone E)) := by
  intro n
  refine RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_of_deformation _
    (toSSet.map (PtSSet.fromPt ((cone E).E n))) ?_ (contractionSSet E n)
    (contractionSSet_zero E n) ?_
  · ext k z
    exact Subsingleton.elim (α := PUnit) _ _
  · exact contractionSSet_one E n

noncomputable def doubleCone (E : Spectrum.{u}) : Spectrum.{u} := pushout (inclusion E) (inclusion E)

noncomputable def doubleConeCollapse (E : Spectrum.{u}) : doubleCone E ⟶ suspension E :=
  pushout.desc (Spectrum.toZero (cone E) ≫ Spectrum.fromZero (suspension E)) (quotient E)
    (by
      rw [inclusion_quotient, ← Category.assoc]
      exact congrArg (fun g ↦ g ≫ Spectrum.fromZero (suspension E))
        (Spectrum.toZero_ext (inclusion E ≫ Spectrum.toZero (cone E))))

noncomputable def mappingCone {A B : Spectrum.{u}} (i : A ⟶ B) : Spectrum.{u} := pushout i (inclusion A)

noncomputable def mappingConeCollapse {A B : Spectrum.{u}} (i : A ⟶ B) : mappingCone i ⟶ suspension A :=
  pushout.desc (Spectrum.toZero B ≫ Spectrum.fromZero (suspension A)) (quotient A)
    (by
      rw [inclusion_quotient, ← Category.assoc]
      exact congrArg (fun g ↦ g ≫ Spectrum.fromZero (suspension A))
        (Spectrum.toZero_ext (i ≫ Spectrum.toZero B)))


abbrev endpointPair : SSet.{u} := (Functor.const _).obj (ULift.{u} (Fin 2))

def endpointPairIncl : endpointPair.{u} ⟶ interval where
  app k := TypeCat.ofHom fun i ↦ endpoint i.down k
  naturality _ _ _ := rfl

instance endpointPairIncl_mono : Mono endpointPairIncl.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  apply ULift.ext
  exact congrArg (fun t ↦ toMono t 0) h

def endpointFold (E : Spectrum.{u}) : Spectrum.tensor E endpointPair ⟶ E :=
  ⟨fun n ↦ {
    app k := PointedSmash.lift (fun a t ↦ Option.elim t ((E.E n).obj k).point
      (fun t ↦ if t.down = 0 then a else ((E.E n).obj k).point))
      (fun t ↦ by cases t <;> simp) (fun _ ↦ rfl)
    naturality k l θ := by
      apply PointedSmash.hom_ext
      intro a t
      cases t with
      | none => exact ((E.E n).map θ).map_point.symm
      | some t =>
        change (if t.down = 0 then ((E.E n).map θ).toFun a else ((E.E n).obj l).point) =
          ((E.E n).map θ).toFun (if t.down = 0 then a else ((E.E n).obj k).point)
        split_ifs <;> simp [Pointed.Hom.map_point] },
   fun n ↦ NatTrans.ext <| funext fun k ↦ PointedSmash.hom_ext_right fun u a t ↦ by
     cases t with
     | none =>
       exact ((E.σ n).app k).map_point.symm.trans
         (congrArg ((E.σ n).app k).toFun (mk_point_right u).symm)
     | some t =>
       change (if t.down = 0 then ((E.σ n).app k).toFun (mk u a) else _) =
         ((E.σ n).app k).toFun (mk u (if t.down = 0 then a else _))
       split_ifs
       · rfl
       · rw [mk_point_right]; exact ((E.σ n).app k).map_point.symm⟩

private theorem tensorZeroHom_ext {K : SSet.{u}} {F : Spectrum.{u}}
    (f g : Spectrum.tensor Spectrum.zero K ⟶ F) : f = g := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a t
  have ha : a = ((Spectrum.zero.E n).obj k).point := Subsingleton.elim (α := PUnit) _ _
  have hz : (mk a t : ((Spectrum.tensor Spectrum.zero K).E n).obj k) =
      ((Spectrum.tensor Spectrum.zero K).E n |>.obj k).point :=
    (congrArg (fun x ↦ mk x t) ha).trans (mk_point_left t)
  rw [hz]
  exact ((f.f n).app k).map_point.trans ((g.f n).app k).map_point.symm

def initialTensorPushout (E : Spectrum.{u}) :
    SignedWordHammockDiagram.StrictSimplicial.tensorBif.PushoutObjObj (Spectrum.fromZero E) endpointPairIncl where
  pt := Spectrum.tensor E endpointPair
  inl := 𝟙 _
  inr := Spectrum.toZero _ ≫ Spectrum.fromZero _
  isPushout := by
    let c : PushoutCocone (Spectrum.tensorMapLeft (Spectrum.fromZero E) endpointPair)
        (Spectrum.tensorMapRight Spectrum.zero endpointPairIncl) :=
      PushoutCocone.mk (𝟙 (Spectrum.tensor E endpointPair))
        (Spectrum.toZero (Spectrum.tensor Spectrum.zero interval) ≫ Spectrum.fromZero _)
        (tensorZeroHom_ext _ _)
    refine IsPushout.of_isColimit (c := c) ?_
    apply PushoutCocone.isColimitAux' 
    intro s
    refine ⟨s.inl, Category.id_comp _, tensorZeroHom_ext _ _, ?_⟩
    intro m hm _
    exact (Category.id_comp m).symm.trans hm
  ι := Spectrum.tensorMapRight E endpointPairIncl
  inl_ι := Category.id_comp _
  inr_ι := tensorZeroHom_ext _ _

theorem tensorBoundary_strict_cofibration (E : Spectrum.{u})
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) :
    Spectrum.IsStrictCofibration (Spectrum.tensorMapRight E endpointPairIncl) :=
  (SignedWordHammockDiagram.StrictSimplicial.pushoutProduct (Spectrum.fromZero E) hE
    endpointPairIncl (initialTensorPushout E)).1

theorem boundary_cone_comm (E : Spectrum.{u}) :
    Spectrum.tensorMapRight E endpointPairIncl ≫ tensorQuot E = endpointFold E ≫ inclusion E := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro a t
  cases t with
  | none =>
    change mk a (pointedInterval.obj k).point = mk ((E.E n).obj k).point (endpoint 0 k)
    rw [mk_point_left, mk_point_right]
  | some t =>
    rcases t with ⟨t⟩
    fin_cases t
    · rfl
    · change mk a (pointedInterval.obj k).point = mk ((E.E n).obj k).point (endpoint 0 k)
      rw [mk_point_left, mk_point_right]

def boundaryConeCocone (E : Spectrum.{u}) :
    PushoutCocone (Spectrum.tensorMapRight E endpointPairIncl) (endpointFold E) :=
  PushoutCocone.mk (tensorQuot E) (inclusion E) (boundary_cone_comm E)

def boundaryConeIsColimit (E : Spectrum.{u}) : IsColimit (boundaryConeCocone E) := by
  apply PushoutCocone.isColimitAux'
  intro s
  have h : tensorEndpoint E 1 ≫ s.inl = Spectrum.toZero E ≫ Spectrum.fromZero s.pt := by
    apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext a
    have hs := congrArg (fun g : Spectrum.tensor E endpointPair ⟶ s.pt ↦
      ((g.f n).app k).toFun (mk a (some ⟨1⟩))) s.condition
    exact hs.trans ((s.inr.f n).app k).map_point
  refine ⟨coneDesc s.inl h, tensorQuot_coneDesc _ _, ?_, ?_⟩
  · apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext a
    exact congrArg (fun g : Spectrum.tensor E endpointPair ⟶ s.pt ↦
      ((g.f n).app k).toFun (mk a (some ⟨0⟩))) s.condition
  · intro m hm _
    apply tensorQuot_hom_ext
    exact hm.trans (tensorQuot_coneDesc _ _).symm

theorem boundaryCone_isPushout (E : Spectrum.{u}) :
    IsPushout (Spectrum.tensorMapRight E endpointPairIncl) (endpointFold E)
      (tensorQuot E) (inclusion E) := IsPushout.of_isColimit (boundaryConeIsColimit E)

section Strict

open HomotopicalAlgebra MorphismProperty

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations
  StrictSequentialSpectrumModel.StrictModel.strictModel

theorem inclusion_strict_cofibration (E : Spectrum.{u})
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) :
    Spectrum.IsStrictCofibration (inclusion E) :=
  (cofibrations Spectrum).of_isPushout (boundaryCone_isPushout E).flip
    (tensorBoundary_strict_cofibration E hE)

theorem cone_strict_cofibrant (E : Spectrum.{u})
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) :
    Spectrum.IsStrictCofibration (Spectrum.fromZero (cone E)) := by
  have h := (cofibrations Spectrum).comp_mem _ _ hE (inclusion_strict_cofibration E hE)
  rwa [Spectrum.fromZero_ext (Spectrum.fromZero E ≫ inclusion E)] at h

end Strict



theorem cone_stable_groups_zero (E : Spectrum.{u}) (q : ℤ) :
    IsZero ((cone E).stableHomotopyGroup q) :=
  (StableHomotopyFiniteProducts.isStableWeakEquivalence_toZero_iff (cone E)).1
    (RelativeCategoryHammocks.levelWeak_le_stableWeak (cone_level_weak E)) q

end StableAdams.SequentialMappingCone.SequentialCone
