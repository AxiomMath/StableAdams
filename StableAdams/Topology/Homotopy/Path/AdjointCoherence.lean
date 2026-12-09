module

public import StableAdams.Topology.Homotopy.Path.Naturality
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Adjoint coherence for homotopy equivalences
-/

open unitInterval Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {P Q Y A B : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B]

namespace PathFamily

theorem trans_ev_congr {y₀ y₁ y₂ w₀ w₁ w₂ : Q → Y} {α : PathFamily Q Y y₀ y₁}
    {β : PathFamily Q Y y₁ y₂} {α' : PathFamily Q Y w₀ w₁} {β' : PathFamily Q Y w₁ w₂}
    (hα : ∀ z t, α.ev (z, t) = α'.ev (z, t)) (hβ : ∀ z t, β.ev (z, t) = β'.ev (z, t)) (z : Q)
    (t : I) : (α.trans β).ev (z, t) = (α'.trans β').ev (z, t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, trans_ev_of_le _ _ _ h, hα]
  · rw [trans_ev_of_ge _ _ _ (by linarith), trans_ev_of_ge _ _ _ (by linarith), hβ]

end PathFamily

namespace PathFamilyHomotopy

/-- Retype a homotopy along pointwise equalities of the evaluations of its two ends (the endpoint
functions are then automatically equal). -/
def ofEv {y₀ y₁ w₀ w₁ : Q → Y} {α β : PathFamily Q Y y₀ y₁} {α' β' : PathFamily Q Y w₀ w₁}
    (H : PathFamilyHomotopy α β) (hα : ∀ z t, α'.ev (z, t) = α.ev (z, t))
    (hβ : ∀ z t, β'.ev (z, t) = β.ev (z, t)) : PathFamilyHomotopy α' β' where
  ev := H.ev
  start z t := by rw [H.start, hα]
  finish z t := by rw [H.finish, hβ]
  source z s := by rw [H.source, ← α.source, ← hα, α'.source]
  target z s := by rw [H.target, ← α.target, ← hα, α'.target]

theorem ConstOn.ofEv {y₀ y₁ w₀ w₁ : Q → Y} {α β : PathFamily Q Y y₀ y₁}
    {α' β' : PathFamily Q Y w₀ w₁} {H : PathFamilyHomotopy α β} {L : Set Q} {c : Q → Y}
    (hH : H.ConstOn L c) (hα hβ) : (ofEv (α' := α') (β' := β') H hα hβ).ConstOn L c := hH

/-- Parameterized postcomposition `z ↦ F_z ∘ H_z` of a homotopy of path families. -/
def compMap {a b : Q → A} {α β : PathFamily Q A a b} (H : PathFamilyHomotopy α β)
    (F : C(Q × A, B)) : PathFamilyHomotopy (α.compMap F) (β.compMap F) where
  ev := ⟨fun w => F (w.1, H.ev w), by fun_prop⟩
  start z t := by simp [PathFamily.compMap, H.start]
  finish z t := by simp [PathFamily.compMap, H.finish]
  source z s := by simp [H.source]
  target z s := by simp [H.target]

theorem ConstOn.compMap {a b : Q → A} {α β : PathFamily Q A a b} {H : PathFamilyHomotopy α β}
    {L : Set Q} {c : Q → A} (hH : H.ConstOn L c) (F : C(Q × A, B)) :
    (H.compMap F).ConstOn L (fun z => F (z, c z)) := by
  intro z hz t s
  change F (z, H.ev (z, t, s)) = _
  rw [hH z hz]

end PathFamilyHomotopy

/-- Homotopy-equivalence data continuously parameterized by `P` on the fixed spaces `A`, `B`:
`η_p : c_p e_p ≃ 1_A` and `ε_p : e_p c_p ≃ 1_B`, jointly continuous in all variables. -/
structure ParamHtpyEquivData (P A B : Type*) [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] where
  e : C(P × A, B)
  c : C(P × B, A)
  η : C(P × A × I, A)
  ε : C(P × B × I, B)
  η_zero : ∀ p a, η (p, a, 0) = c (p, e (p, a))
  η_one : ∀ p a, η (p, a, 1) = a
  ε_zero : ∀ p b, ε (p, b, 0) = e (p, c (p, b))
  ε_one : ∀ p b, ε (p, b, 1) = b

namespace ParamHtpyEquivData

open PathFamily PathFamilyHomotopy

variable (D : ParamHtpyEquivData P A B)

/-- Relative data on `A₀ ⊆ A`, `B₀ ⊆ B`: the maps preserve the subspaces and both homotopies are
constant there, for every parameter. -/
structure IsRel (A₀ : Set A) (B₀ : Set B) : Prop where
  e_mem : ∀ p, ∀ a ∈ A₀, D.e (p, a) ∈ B₀
  c_mem : ∀ p, ∀ b ∈ B₀, D.c (p, b) ∈ A₀
  η_const : ∀ p, ∀ a ∈ A₀, ∀ t, D.η (p, a, t) = a
  ε_const : ∀ p, ∀ b ∈ B₀, ∀ t, D.ε (p, b, t) = b

variable (p : Q → P) (hp : Continuous p)

/-- The counit track `ε_{y}` from `e c y` to `y`. -/
def εAt (y : Q → B) (hy : Continuous y) :
    PathFamily Q B (fun z => D.e (p z, D.c (p z, y z))) y where
  ev := ⟨fun w => D.ε (p w.1, y w.1, w.2), by fun_prop⟩
  source _ := D.ε_zero _ _
  target _ := D.ε_one _ _

/-- The unit track `η_x` from `c e x` to `x`. -/
def ηAt (x : Q → A) (hx : Continuous x) :
    PathFamily Q A (fun z => D.c (p z, D.e (p z, x z))) x where
  ev := ⟨fun w => D.η (p w.1, x w.1, w.2), by fun_prop⟩
  source _ := D.η_zero _ _
  target _ := D.η_one _ _

/-- The track `e η_x` from `e c e x` to `e x`. -/
def eηAt (x : Q → A) (hx : Continuous x) :
    PathFamily Q B (fun z => D.e (p z, D.c (p z, D.e (p z, x z)))) (fun z => D.e (p z, x z)) where
  ev := ⟨fun w => D.e (p w.1, D.η (p w.1, x w.1, w.2)), by fun_prop⟩
  source _ := by simp [D.η_zero]
  target _ := by simp [D.η_one]

/-- The track `c e η_x` from `c e c e x` to `c e x`. -/
def ceηAt (x : Q → A) (hx : Continuous x) :
    PathFamily Q A (fun z => D.c (p z, D.e (p z, D.c (p z, D.e (p z, x z)))))
      (fun z => D.c (p z, D.e (p z, x z))) where
  ev := ⟨fun w => D.c (p w.1, D.e (p w.1, D.η (p w.1, x w.1, w.2))), by fun_prop⟩
  source _ := by simp [D.η_zero]
  target _ := by simp [D.η_one]

/-- The track `e c e η_x` from `e c e c e x` to `e c e x`. -/
def eceηAt (x : Q → A) (hx : Continuous x) :
    PathFamily Q B (fun z => D.e (p z, D.c (p z, D.e (p z, D.c (p z, D.e (p z, x z))))))
      (fun z => D.e (p z, D.c (p z, D.e (p z, x z)))) where
  ev := ⟨fun w => D.e (p w.1, D.c (p w.1, D.e (p w.1, D.η (p w.1, x w.1, w.2)))), by fun_prop⟩
  source _ := by simp [D.η_zero]
  target _ := by simp [D.η_one]

/-- The improved counit track `ε'_y = (ε̄_{ecy} * (e η_{cy})) * ε_y` from `e c y` to `y`. -/
def ε'At (y : Q → B) (hy : Continuous y) :
    PathFamily Q B (fun z => D.e (p z, D.c (p z, y z))) y :=
  ((D.εAt p hp (fun z => D.e (p z, D.c (p z, y z))) (by fun_prop)).symm.trans
    (D.eηAt p hp (fun z => D.c (p z, y z)) (by fun_prop))).trans (D.εAt p hp y hy)

/-- The improved counit `ε' : P × B × I → B`. -/
def improvedCounit : C(P × B × I, B) :=
  ⟨fun w => (D.ε'At Prod.fst continuous_fst Prod.snd continuous_snd).ev ((w.1, w.2.1), w.2.2),
    by fun_prop⟩

theorem ε'At_ev (y : Q → B) (hy : Continuous y) (z : Q) (t : I) :
    (D.ε'At p hp y hy).ev (z, t) = D.improvedCounit (p z, y z, t) :=
  trans_ev_congr (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl)) (fun _ _ => rfl) z t

theorem improvedCounit_zero (q : P) (b : B) : D.improvedCounit (q, b, 0) = D.e (q, D.c (q, b)) :=
  (D.ε'At Prod.fst continuous_fst Prod.snd continuous_snd).source (q, b)

theorem improvedCounit_one (q : P) (b : B) : D.improvedCounit (q, b, 1) = b :=
  (D.ε'At Prod.fst continuous_fst Prod.snd continuous_snd).target (q, b)

variable (x : Q → A) (hx : Continuous x)

/-- The `η`-naturality homotopy `(c e η_x) * η_x ≃ η_{cex} * η_x`. -/
def unitSquare :
    PathFamilyHomotopy ((D.ceηAt p hp x hx).trans (D.ηAt p hp x hx))
      ((D.ηAt p hp (fun z => D.c (p z, D.e (p z, x z))) (by fun_prop)).trans
        (D.ηAt p hp x hx)) :=
  ofEv (naturality (F := ⟨fun w => D.c (p w.1, D.e (p w.1, w.2)), by fun_prop⟩)
      (G := ⟨fun w => w.2, by fun_prop⟩) ⟨fun w => D.η (p w.1, w.2.1, w.2.2), by fun_prop⟩
      (fun _ _ => D.η_zero _ _) (fun _ _ => D.η_one _ _) (D.ηAt p hp x hx))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))

/-- `e η_{cex} ≃ e c e η_x`, from cancelling `η_x` in `unitSquare`, postcomposing with `e` and
reversing. -/
def unitCancel : PathFamilyHomotopy (D.eηAt p hp (fun z => D.c (p z, D.e (p z, x z))) (by fun_prop))
    (D.eceηAt p hp x hx) :=
  (ofEv (((cancelRight (D.ηAt p hp x hx) (D.unitSquare p hp x hx)).compMap
      ⟨fun w => D.e (p w.1, w.2), by fun_prop⟩)) (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- The `ε`-naturality homotopy `(e c e η_x) * ε_{ex} ≃ ε_{ecex} * (e η_x)`. -/
def counitSquare :
    PathFamilyHomotopy ((D.eceηAt p hp x hx).trans (D.εAt p hp (fun z => D.e (p z, x z))
        (by fun_prop)))
      ((D.εAt p hp (fun z => D.e (p z, D.c (p z, D.e (p z, x z)))) (by fun_prop)).trans
        (D.eηAt p hp x hx)) :=
  ofEv (naturality (F := ⟨fun w => D.e (p w.1, D.c (p w.1, w.2)), by fun_prop⟩)
      (G := ⟨fun w => w.2, by fun_prop⟩) ⟨fun w => D.ε (p w.1, w.2.1, w.2.2), by fun_prop⟩
      (fun _ _ => D.ε_zero _ _) (fun _ _ => D.ε_one _ _) (D.eηAt p hp x hx))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))

/-- The triangle homotopy `ε'_{ex} ≃ e η_x`, endpoint-fixed and jointly continuous. -/
def triangle :
    PathFamilyHomotopy (D.ε'At p hp (fun z => D.e (p z, x z)) (by fun_prop)) (D.eηAt p hp x hx) :=
  ((((PathFamilyHomotopy.refl _).transCongr (D.unitCancel p hp x hx)).transCongr
      (PathFamilyHomotopy.refl _)).trans <|
    (assoc _ _ _).trans <|
    ((PathFamilyHomotopy.refl _).transCongr (D.counitSquare p hp x hx)).trans <|
    (assoc _ _ _).symm.trans <|
    ((symmTrans _).transCongr (PathFamilyHomotopy.refl _)).trans (leftUnitor _))

/-! ### Relative data -/

variable {A₀ : Set A} {B₀ : Set B}

section

variable {D}

theorem IsRel.ec_eq (hD : D.IsRel A₀ B₀) {q : P} {b : B} (hb : b ∈ B₀) :
    D.e (q, D.c (q, b)) = b := by
  rw [← D.ε_zero, hD.ε_const q b hb]

theorem IsRel.ce_eq (hD : D.IsRel A₀ B₀) {q : P} {a : A} (ha : a ∈ A₀) :
    D.c (q, D.e (q, a)) = a := by
  rw [← D.η_zero, hD.η_const q a ha]

end

theorem ε'At_constOn (hD : D.IsRel A₀ B₀) (y : Q → B) (hy : Continuous y) :
    (D.ε'At p hp y hy).ConstOn {z | y z ∈ B₀} y := by
  have h1 : (D.εAt p hp y hy).ConstOn {z | y z ∈ B₀} y :=
    fun z hz t => hD.ε_const _ _ hz t
  refine (PathFamily.ConstOn.trans (PathFamily.ConstOn.symm ?_) ?_).trans h1
  · intro z hz t
    change D.ε (p z, D.e (p z, D.c (p z, y z)), t) = y z
    rw [hD.ec_eq hz, hD.ε_const _ _ hz]
  · intro z hz t
    change D.e (p z, D.η (p z, D.c (p z, y z), t)) = y z
    rw [hD.η_const _ _ (hD.c_mem _ _ hz), hD.ec_eq hz]

theorem improvedCounit_const (hD : D.IsRel A₀ B₀) (q : P) {b : B} (hb : b ∈ B₀) (t : I) :
    D.improvedCounit (q, b, t) = b :=
  D.ε'At_constOn Prod.fst continuous_fst hD Prod.snd continuous_snd (q, b) hb t

theorem triangle_constOn (hD : D.IsRel A₀ B₀) :
    (D.triangle p hp x hx).ConstOn {z | x z ∈ A₀} (fun z => D.e (p z, x z)) := by
  set L := {z | x z ∈ A₀}
  have hcex : ∀ z ∈ L, D.c (p z, D.e (p z, x z)) = x z := fun z hz => hD.ce_eq hz
  have hρ : (D.ηAt p hp x hx).ConstOn L x := fun z hz t => hD.η_const _ _ hz t
  have hceη : (D.ceηAt p hp x hx).ConstOn L x := by
    intro z hz t
    change D.c (p z, D.e (p z, D.η (p z, x z, t))) = x z
    rw [hD.η_const _ _ hz, hcex z hz]
  have hηc : (D.ηAt p hp (fun z => D.c (p z, D.e (p z, x z))) (by fun_prop)).ConstOn L x := by
    intro z hz t
    change D.η (p z, D.c (p z, D.e (p z, x z)), t) = x z
    rw [hcex z hz, hD.η_const _ _ hz]
  have hsq : (D.unitSquare p hp x hx).ConstOn L x := by
    intro z hz t s
    change D.η (p z, D.η (p z, x z, _), _) = x z
    rw [hD.η_const _ _ hz, hD.η_const _ _ hz]
  have hcancel : (D.unitCancel p hp x hx).ConstOn L (fun z => D.e (p z, x z)) :=
    ((ConstOn.cancelRight hceη hηc hρ hsq).compMap _).symm
  have hεex : (D.εAt p hp (fun z => D.e (p z, x z)) (by fun_prop)).ConstOn L
      (fun z => D.e (p z, x z)) := fun z hz t => hD.ε_const _ _ (hD.e_mem _ _ hz) t
  have hεecex : (D.εAt p hp (fun z => D.e (p z, D.c (p z, D.e (p z, x z))))
      (by fun_prop)).ConstOn L (fun z => D.e (p z, x z)) := by
    intro z hz t
    change D.ε (p z, D.e (p z, D.c (p z, D.e (p z, x z))), t) = D.e (p z, x z)
    rw [hcex z hz, hD.ε_const _ _ (hD.e_mem _ _ hz)]
  have heη : (D.eηAt p hp x hx).ConstOn L (fun z => D.e (p z, x z)) := by
    intro z hz t
    change D.e (p z, D.η (p z, x z, t)) = _
    rw [hD.η_const _ _ hz]
  have heηc : (D.eηAt p hp (fun z => D.c (p z, D.e (p z, x z))) (by fun_prop)).ConstOn L
      (fun z => D.e (p z, x z)) := by
    intro z hz t
    change D.e (p z, D.η (p z, D.c (p z, D.e (p z, x z)), t)) = _
    rw [hcex z hz, hD.η_const _ _ hz]
  have heceη : (D.eceηAt p hp x hx).ConstOn L (fun z => D.e (p z, x z)) := by
    intro z hz t
    change D.e (p z, D.c (p z, D.e (p z, D.η (p z, x z, t)))) = _
    rw [hD.η_const _ _ hz, hcex z hz]
  have hsq' : (D.counitSquare p hp x hx).ConstOn L (fun z => D.e (p z, x z)) := by
    intro z hz t s
    change D.ε (p z, D.e (p z, D.η (p z, x z, _)), _) = _
    rw [hD.η_const _ _ hz, hD.ε_const _ _ (hD.e_mem _ _ hz)]
  exact ((((ConstOn.refl hεecex.symm).transCongr hcancel).transCongr (ConstOn.refl hεex)).trans <|
    (ConstOn.assoc hεecex.symm heceη hεex).trans <|
    ((ConstOn.refl hεecex.symm).transCongr hsq').trans <|
    (ConstOn.assoc hεecex.symm hεecex heη).symm.trans <|
    ((ConstOn.symmTrans hεecex).transCongr (ConstOn.refl heη)).trans
      (ConstOn.leftUnitor heη))

end ParamHtpyEquivData

/-! ### Unparameterized, relative and based data -/

namespace HtpyEquivData

open PathFamily PathFamilyHomotopy

variable (D : HtpyEquivData A B)

/-- Ordinary data as data parameterized by a point. -/
def toParam : ParamHtpyEquivData Unit A B where
  e := ⟨fun w => D.e w.2, by fun_prop⟩
  c := ⟨fun w => D.c w.2, by fun_prop⟩
  η := ⟨fun w => D.η (w.2.2, w.2.1), by fun_prop⟩
  ε := ⟨fun w => D.ε (w.2.2, w.2.1), by fun_prop⟩
  η_zero _ a := D.η.apply_zero a
  η_one _ a := D.η.apply_one a
  ε_zero _ b := D.ε.apply_zero b
  ε_one _ b := D.ε.apply_one b

/-- The improved counit `ε'_y = (ε̄_{ecy} * (e η_{cy})) * ε_y : ec ≃ 1_B`. -/
def improvedCounit : ContinuousMap.Homotopy (D.e.comp D.c) (ContinuousMap.id B) where
  toFun w := D.toParam.improvedCounit ((), w.2, w.1)
  continuous_toFun := by fun_prop
  map_zero_left b := D.toParam.improvedCounit_zero () b
  map_one_left b := D.toParam.improvedCounit_one () b

/-- The improved data `(e, c, η, ε')`. -/
def improve : HtpyEquivData A B where
  e := D.e
  c := D.c
  η := D.η
  ε := D.improvedCounit

/-- The track `x ↦ ε'_{ex}`, from `e c e x` to `e x`. -/
def counitAlong : PathFamily A B (fun a => D.e (D.c (D.e a))) (fun a => D.e a) where
  ev := ⟨fun w => D.improvedCounit (w.2, D.e w.1), by fun_prop⟩
  source a := D.improvedCounit.apply_zero (D.e a)
  target a := D.improvedCounit.apply_one (D.e a)

/-- The track `x ↦ e η_x`, from `e c e x` to `e x`. -/
def eUnit : PathFamily A B (fun a => D.e (D.c (D.e a))) (fun a => D.e a) where
  ev := ⟨fun w => D.e (D.η (w.2, w.1)), by fun_prop⟩
  source a := congrArg D.e (D.η.apply_zero a)
  target a := congrArg D.e (D.η.apply_one a)

/-- The triangle homotopy `ε'_{ex} ≃ e η_x`, jointly continuous in `x` and endpoint-fixed. -/
def triangle : PathFamilyHomotopy D.counitAlong D.eUnit :=
  ofEv (D.toParam.triangle (fun _ => ()) continuous_const id continuous_id)
    (fun a t => (D.toParam.ε'At_ev _ continuous_const (fun z => D.toParam.e ((), z))
      (by fun_prop) a t).symm)
    (fun _ _ => rfl)

end HtpyEquivData

namespace RelHtpyEquivData

variable {A₀ : Set A} {B₀ : Set B} (D : RelHtpyEquivData A B A₀ B₀)

theorem toParam_isRel : D.toParam.IsRel A₀ B₀ where
  e_mem _ := D.e_mem
  c_mem _ := D.c_mem
  η_const _ a ha t := D.η_const a ha t
  ε_const _ b hb t := D.ε_const b hb t

/-- Improved relative data: same `e`, `c`, `η`, with the improved counit, constant on `B₀`. -/
def improve : RelHtpyEquivData A B A₀ B₀ where
  toHtpyEquivData := D.toHtpyEquivData.improve
  e_mem := D.e_mem
  c_mem := D.c_mem
  η_const := D.η_const
  ε_const _ hb t := D.toParam.improvedCounit_const D.toParam_isRel () hb t

/-- The triangle homotopy is constant on `A₀`. -/
theorem triangle_constOn : D.triangle.ConstOn A₀ (fun a => D.e a) :=
  PathFamilyHomotopy.ConstOn.ofEv
    (D.toParam.triangle_constOn (fun _ => ()) continuous_const id continuous_id D.toParam_isRel) _ _

end RelHtpyEquivData

namespace BasedHtpyEquivData

variable {a₀ : A} {b₀ : B} (D : BasedHtpyEquivData A B a₀ b₀)

/-- The based triangle homotopy sits at `b₀` over the basepoint. -/
theorem triangle_based (t s : I) : D.triangle.ev (a₀, t, s) = b₀ := by
  rw [RelHtpyEquivData.triangle_constOn D a₀ rfl t s]
  exact D.e_mem a₀ rfl

end BasedHtpyEquivData

end StableAdams.ArithmeticFractureSquare.PathModels

end
