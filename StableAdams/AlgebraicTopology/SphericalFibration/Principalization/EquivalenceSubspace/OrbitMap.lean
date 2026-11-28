module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.SerreFibration
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Preimage
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orbit maps (`rigid-fiber-orbit-weak-equivalences`, part 1)

* `isPtdHE_slice`: every time slice of a pointed homotopy from `f` to the identity is a pointed homotopy
  equivalence (it is pointed homotopic to the identity).
* `actF_ins`: `ins y · g = ins (gᵢ y)`.
* `PFib H b`, `QFib b`: the strict fibres of `P → B` and `Q → B`.
* **`alphaP p : G → P_b`**, `g ↦ g · p = p ∘ g` (equivariant: `alphaP_mul`), and `rhoB : P_b → Q_b`.
* `fSing_alpha`: the singleton maps of `ρ(g · p)` are `p_{0,i} ∘ ins ∘ gᵢ`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

/-- `t + s(1 - t)` in `I`. -/
def reparam (t s : I) : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) + (s : ℝ) * (1 - t))

theorem continuous_reparam : Continuous fun q : I × I => reparam q.1 q.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem reparam_zero (t : I) : reparam t 0 = t := by
  simp [reparam, Set.projIcc_val]

theorem reparam_one (t : I) : reparam t 1 = 1 := by
  unfold reparam; simp

/-- The time slice of a homotopy. -/
def slice {X : Type*} [TopologicalSpace X] {f g : C(X, X)} (H : f.Homotopy g) (t : I) : C(X, X) :=
  ⟨fun x => H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- **Time slices of a pointed homotopy to the identity are pointed homotopy equivalences.** -/
theorem isPtdHE_slice {X : Type*} [TopologicalSpace X] {f : C(X, X)} {x₀ : X}
    (H : f.HomotopyRel (ContinuousMap.id X) {x₀}) (t : I) : IsPtdHE (slice H.toHomotopy t) x₀ x₀ := by
  have hx₀ : ∀ s, H (s, x₀) = x₀ := fun s => H.eq_snd s rfl
  let K : (slice H.toHomotopy t).HomotopyRel (ContinuousMap.id X) {x₀} :=
    { toFun := fun q => H (reparam t q.1, q.2)
      continuous_toFun := H.continuous.comp ((continuous_reparam.comp
        (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
      map_zero_left := fun x => by simp [reparam_zero, slice]
      map_one_left := fun x => by rw [reparam_one]; exact H.apply_one x
      prop' := fun s x hx => by
        rw [mem_singleton_iff] at hx; subst hx
        show H (reparam t s, _) = H (t, _)
        rw [hx₀, hx₀] }
  refine ⟨hx₀ t, ContinuousMap.id X, rfl, ⟨?_⟩, ⟨?_⟩⟩
  · exact K
  · exact K

theorem actF_ins (i : Fin n) (y : Yf.Y i) (g : GK Yf) : actF (ins Yf i y) g = ins Yf i (gt g i y) := by
  funext j
  obtain ⟨c, hc⟩ := j
  obtain rfl : c = i := crd_sing_eq ⟨c, hc⟩
  show gt g c (if h : c = c then cast (congrArg Yf.Y h.symm) y else Yf.y₀ c) =
    (if h : c = c then cast (congrArg Yf.Y h.symm) (gt g c y) else Yf.y₀ c)
  rw [dite_eq_left rfl, dite_eq_left rfl]; rfl

/-! ### Fibres and the orbit map -/

variable (H : RigidHyp Yf E)

/-- The strict fibre `P_b`. -/
abbrev PFib (b : Bse E) : Type u := fiber ((bQ Yf E).comp (rhoP H)) b

variable (Yf) in
/-- The strict fibre `Q_b`. -/
abbrev QFib (b : Bse E) : Type u := fiber (bQ Yf E) b

theorem bPP_actP (g : GK Yf) (p : PE Yf E) :
    (bQ Yf E).comp (rhoP H) (actP g p) = (bQ Yf E).comp (rhoP H) p := by
  show bK (rhoSet (actNat g _)) = bK (rhoSet _)
  rw [bK_rhoSet, bK_rhoSet, bF_actNat]

/-- `g ↦ (g, p)` into `G ×ₖ P`. -/
def pairWith (p : PE Yf E) : C(GK Yf, kProd.{u} (GK Yf) (PE Yf E)) :=
  ⟨fun g => WithGeneratedByTopology.equiv.symm (g, p),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (continuous_id.prodMk continuous_const)⟩

/-- **The orbit map** `α_p : G → P_b`, `g ↦ g · p = p ∘ g`. -/
def alphaP {b : Bse E} (p : PFib H b) : C(GK Yf, PFib H b) :=
  ⟨fun g => ⟨actP g p.1, (bPP_actP H g p.1).trans p.2⟩,
    (continuous_actPk.comp (pairWith p.1).continuous).subtype_mk _⟩

/-- **Equivariance** `α_p (h g) = h · α_p g`. -/
theorem alphaP_mul {b : Bse E} (p : PFib H b) (h g : GK Yf) :
    (alphaP H p (h * g)).1 = actP h (alphaP H p g).1 := actP_mul h g p.1

/-- `ρ_b : P_b → Q_b`. -/
def rhoB (b : Bse E) : C(PFib H b, QFib Yf b) := fibRestr (rhoP H) (bQ Yf E) b

/-- The underlying transformation into `K` of a point of `Q_b`. -/
abbrev qNat {b : Bse E} (q : QFib Yf b) : NatSet Yf (Kfun E) := (WithGeneratedByTopology.equiv q.1).1

/-- The underlying transformation of a point of `P_b`. -/
abbrev pNat {H : RigidHyp Yf E} {b : Bse E} (p : PFib H b) : NatSet Yf E :=
  (WithGeneratedByTopology.equiv p.1).1

theorem fSing_alpha {b : Bse E} (p : PFib H b) (g : GK Yf) (i : Fin n) (y : Yf.Y i) :
    fSing (qNat (rhoB H b (alphaP H p g))) i y = (pNat p).1 (sing i) (ins Yf i (gt g i y)) := by
  show fSing (rhoSet (actNat g (pNat p))) i y = _
  rw [fSing_rhoSet, actNat_apply, actF_ins]

theorem bF_pNat {b : Bse E} (p : PFib H b) : bF (pNat p) = b := (bK_rhoSet _).symm.trans p.2

end StableAdams.ConnectiveComplexKTheory.Principalization
