module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.BundleBarComparison
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The associated bundle `P_θ = E^M G ×_G T` and the homotopy fiber of `B^M θ`

For a character `θ : G → T` of a discrete group:

* `Ptheta θ = E^M G ×_G T`, the quotient of `E^M G × T` by `(x g, z) ∼ (x, θ(g) z)` (with the
  converted right action `x g = op g • x`), i.e. by the left action `h • (x, z) = (h • x, θ(h) z)`;
* `pthetaHomeo θ : P_θ ≃ₜ f^*E_T`, `[x, z] ↦ ([x], Φ(x) · z)`, onto the strict pullback
  `{(b, u) : f b = π u}` of `π : E_T → B_T` along `f = B^M θ` (inverse continuous by the principal
  charts of both bundles);
* `pthetaFiberMap θ : P_θ → F_f`, `[x, z] ↦ ([x], t ↦ π (c (Φ(x) · z, t)))`, a weak homotopy
  equivalence onto the actual mapping-path fiber of `f` at `π e₀`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite
open StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel StableAdams.ArithmeticFractureSquare.CircleJoin StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval

set_option linter.unusedSectionVars false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichBar

/-- Two points of a principal chart's domain over the same base point differ by
`(coord e')⁻¹ * coord e`. -/
theorem chart_act_coord_inv {E B H : Type} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace H] [Group H] {π : C(E, B)} {α : ContRightAction E H}
    (c : PrincipalChart π α) {e e' : E} (he : π e ∈ c.U) (hee : π e' = π e) :
    α.act e' ((c.coord e')⁻¹ * c.coord e) = e := by
  have he' : π e' ∈ c.U := hee ▸ he
  have hs : (⟨π e', he'⟩ : c.U) = ⟨π e, he⟩ := Subtype.ext hee
  have h1 := c.sec_act_coord e' he'
  rw [hs] at h1
  calc α.act e' ((c.coord e')⁻¹ * c.coord e)
      = α.act (α.act (c.sec ⟨π e, he⟩) (c.coord e')) ((c.coord e')⁻¹ * c.coord e) := by rw [h1]
    _ = α.act (c.sec ⟨π e, he⟩) (c.coord e) := by rw [← α.act_mul, mul_inv_cancel_left]
    _ = e := c.sec_act_coord e he

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (θ : G →* Circle)

/-! ### The associated bundle -/

/-- The relation `(h • x, θ(h) z) ∼ (x, z)` on `E^M G × T`. -/
def assocSetoid : Setoid (EM G × Circle) where
  r p p' := ∃ h : G, (h • p'.1, θ h * p'.2) = p
  iseqv := by
    refine ⟨fun p => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro p p' ⟨h, rfl⟩
      refine ⟨h⁻¹, ?_⟩
      simp [smul_smul, ← mul_assoc]
    · rintro p p' p'' ⟨h, rfl⟩ ⟨k, rfl⟩
      refine ⟨h * k, ?_⟩
      simp [mul_smul, mul_assoc]

/-- **`P_θ = E^M G ×_G T`**. -/
def Ptheta : Type := Quotient (assocSetoid θ)

instance : TopologicalSpace (Ptheta θ) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The class `[x, z] ∈ P_θ`. -/
def pmk (x : EM G) (z : Circle) : Ptheta θ := Quotient.mk _ (x, z)

theorem continuous_pmk : Continuous fun p : EM G × Circle => pmk θ p.1 p.2 :=
  continuous_quotient_mk'

theorem isQuotientMap_pmk : IsQuotientMap fun p : EM G × Circle => pmk θ p.1 p.2 :=
  isQuotientMap_quotient_mk'

theorem pmk_surjective (y : Ptheta θ) : ∃ x z, pmk θ x z = y := by
  obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective y
  exact ⟨x, z, rfl⟩

theorem pmk_eq_iff {x y : EM G} {z w : Circle} :
    pmk θ x z = pmk θ y w ↔ ∃ h : G, (h • y, θ h * w) = (x, z) :=
  Quotient.eq (r := assocSetoid θ)

theorem pmk_smul (h : G) (x : EM G) (z : Circle) : pmk θ (h • x) (θ h * z) = pmk θ x z :=
  (pmk_eq_iff θ).2 ⟨h, rfl⟩

theorem induction_on {p : Ptheta θ → Prop} (y : Ptheta θ) (h : ∀ x z, p (pmk θ x z)) : p y := by
  obtain ⟨x, z, rfl⟩ := pmk_surjective θ y
  exact h x z

/-! ### `P_θ ≅ f^*E_T` -/

/-- `Φ(x) · z`. -/
abbrev vz (x : EM G) (z : Circle) : ET := op z • Phi θ x

theorem vz_smul (h : G) (x : EM G) (z : Circle) : vz θ (h • x) (θ h * z) = vz θ x z := by
  rw [vz, vz, Phi_smul, smul_smul, ← op_mul, inv_mul_cancel_left]

theorem π_vz (x : EM G) (z : Circle) : fθ θ (πM x) = π (vz θ x z) := by
  rw [π_smul]; rfl

theorem op_inj_ET {z : ET} {a b : Circle} (h : op a • z = op b • z) : a = b :=
  bundleET.free z a b h

/-- `[x, z] ↦ ([x], Φ(x) · z)`. -/
def toPull : C(Ptheta θ, pullback (fθ θ) πC) where
  toFun := Quotient.lift (fun p : EM G × Circle => (⟨(πM p.1, vz θ p.1 p.2), π_vz θ p.1 p.2⟩ :
      pullback (fθ θ) πC)) (by
    rintro a b ⟨h, rfl⟩
    apply Subtype.ext
    exact Prod.ext (πM_smul h b.1) (vz_smul θ h b.1 b.2))
  continuous_toFun := Continuous.quotient_lift
    (((continuous_πM.comp continuous_fst).prodMk
      ((continuous_op.comp continuous_snd).smul ((continuous_Phi θ).comp continuous_fst))).subtype_mk
        _) _

@[simp] theorem toPull_pmk (x : EM G) (z : Circle) :
    (toPull θ (pmk θ x z) : BM G × ET) = (πM x, vz θ x z) := rfl

theorem exists_vz (q : pullback (fθ θ) πC) {x : EM G} (hx : πM x = q.1.1) :
    ∃ w : Circle, vz θ x w = q.1.2 := by
  have h : π q.1.2 = π (Phi θ x) := by
    rw [show π q.1.2 = fθ θ q.1.1 from q.2.symm]; show BMtheta θ q.1.1 = _; rw [← hx, BMtheta_πM]
  obtain ⟨w, hw⟩ := π_eq_iff.1 h
  exact ⟨w.unop, hw⟩

/-- The inverse `(b, u) ↦ [x, w]` with `[x] = b`, `Φ(x) · w = u`. -/
def ofPullFun (q : pullback (fθ θ) πC) : Ptheta θ :=
  let hx := (isQuotientMap_πM (D := G)).surjective q.1.1
  pmk θ hx.choose (exists_vz θ q hx.choose_spec).choose

theorem ofPullFun_eq (q : pullback (fθ θ) πC) (x : EM G) (w : Circle) (hx : πM x = q.1.1)
    (hw : vz θ x w = q.1.2) : ofPullFun θ q = pmk θ x w := by
  have hx' := (isQuotientMap_πM (D := G)).surjective q.1.1
  set x' := hx'.choose with hx'def
  have hw' := (exists_vz θ q hx'.choose_spec).choose_spec
  set w' := (exists_vz θ q hx'.choose_spec).choose
  change pmk θ x' w' = pmk θ x w
  obtain ⟨h, hh⟩ := πM_eq_iff.1 (hx.trans hx'.choose_spec.symm)
  change h • x' = x at hh
  -- `h • x' = x`
  have : vz θ x w = vz θ x' w' := hw.trans hw'.symm
  have h2 : vz θ (h • x') w = vz θ x' (θ h⁻¹ * w) := by
    rw [← vz_smul θ h x' (θ h⁻¹ * w), ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [← hh, h2] at this
  have hw'' : θ h⁻¹ * w = w' := op_inj_ET this
  rw [← hh, ← hw'', ← pmk_smul θ h x' (θ h⁻¹ * w), ← mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, one_mul]

theorem ofPullFun_toPull (y : Ptheta θ) : ofPullFun θ (toPull θ y) = y := by
  induction y using induction_on with
  | h x z => exact ofPullFun_eq θ _ x z rfl rfl

theorem toPull_ofPullFun (q : pullback (fθ θ) πC) : toPull θ (ofPullFun θ q) = q := by
  have hx := (isQuotientMap_πM (D := G)).surjective q.1.1
  obtain ⟨w, hw⟩ := exists_vz θ q hx.choose_spec
  rw [ofPullFun_eq θ q _ w hx.choose_spec hw]
  exact Subtype.ext (Prod.ext hx.choose_spec hw)

theorem continuous_ofPullFun : Continuous (ofPullFun θ) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨c, hc⟩ := (bundleEM G).exists_chart q₀.1.1
  obtain ⟨i, hi⟩ := exists_mem_U (fθ θ q₀.1.1)
  let N : Set (pullback (fθ θ) πC) := {q | q.1.1 ∈ c.U ∧ fθ θ q.1.1 ∈ U i}
  have hN : IsOpen N :=
    (c.isOpen_U.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_U i).preimage ((fθ θ).continuous.comp (continuous_fst.comp continuous_subtype_val)))
  have hq₀ : q₀ ∈ N := ⟨hc, hi⟩
  -- the local formula on `N`
  let s : N → EM G := fun q => c.sec ⟨q.1.1.1, q.2.1⟩
  have hs : Continuous s := c.continuous_sec.comp
    (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _)
  let w : N → Circle := fun q =>
    ((chartET i).coord (Phi θ (s q)))⁻¹ * (chartET i).coord q.1.1.2
  have hcoordOn := (chartET i).continuousOn_coord
  have hw : Continuous w := by
    refine ((hcoordOn.comp_continuous ((continuous_Phi θ).comp hs) fun q => ?_).inv).mul
      (hcoordOn.comp_continuous ((continuous_snd.comp continuous_subtype_val).comp
        continuous_subtype_val) fun q => ?_)
    · show π (Phi θ (s q)) ∈ U i
      rw [← BMtheta_πM]; show fθ θ (πM (s q)) ∈ U i
      rw [show πM (s q) = q.1.1.1 from c.π_sec _]; exact q.2.2
    · show π q.1.1.2 ∈ U i
      rw [show π q.1.1.2 = fθ θ q.1.1.1 from q.1.2.symm]; exact q.2.2
  have heq : ∀ q : N, ofPullFun θ q.1 = pmk θ (s q) (w q) := fun q => by
    refine ofPullFun_eq θ q.1 (s q) (w q) (c.π_sec _) ?_
    have hπs : πM (s q) = q.1.1.1 := c.π_sec _
    have hb : π q.1.1.2 ∈ U i := by rw [show π q.1.1.2 = fθ θ q.1.1.1 from q.1.2.symm]; exact q.2.2
    have hsame : π (Phi θ (s q)) = π q.1.1.2 := by
      rw [← BMtheta_πM, hπs]; exact q.1.2
    exact chart_act_coord_inv (chartET i) (e := q.1.1.2) (e' := Phi θ (s q)) hb hsame
  have hcont : ContinuousOn (ofPullFun θ) N := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : N.domRestrict (ofPullFun θ) = fun q => pmk θ (s q) (w q) := funext heq
    rw [this]
    exact (continuous_pmk θ).comp (hs.prodMk hw)
  exact hcont.continuousAt (hN.mem_nhds hq₀)

/-- **`P_θ ≅ f^*E_T`**, `[x, z] ↦ ([x], Φ(x) · z)`. -/
def pthetaHomeo : Ptheta θ ≃ₜ pullback (fθ θ) πC where
  toFun := toPull θ
  invFun := ofPullFun θ
  left_inv := ofPullFun_toPull θ
  right_inv := toPull_ofPullFun θ
  continuous_toFun := (toPull θ).continuous
  continuous_invFun := continuous_ofPullFun θ

/-! ### `P_θ` models the homotopy fiber -/

/-- **`P_θ → F_f`**, `[x, z] ↦ ([x], t ↦ π (c (Φ(x) · z, t)))`. -/
def pthetaFiberMap : C(Ptheta θ, pathFiber (fθ θ) (π e₀)) :=
  (contractedPathFiberMap πC shiftContraction (fθ θ)).comp (toPull θ)

theorem pthetaFiberMap_pmk (x : EM G) (z : Circle) :
    (pthetaFiberMap θ (pmk θ x z) : BM G × C(I, BT)) =
      (πM x, ⟨fun t => π (shiftContraction.c (vz θ x z, t)),
        (contractedPath πC shiftContraction (vz θ x z)).continuous⟩) := rfl

/-- **`P_θ → F_f` is a weak homotopy equivalence.** -/
theorem isWeak_pthetaFiberMap : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (pthetaFiberMap θ) :=
  ((StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical _).2
    (isCubicalWeakEquivalence_contractedPathFiberMap πC shiftContraction (fθ θ)
      isSerreFibration_π)).comp
    (StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph (pthetaHomeo θ))

end StableAdams.ArithmeticFractureSquare.TeichBar
