module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Product
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict localization and finite products

For pointed spaces `F`, `X r` (`r : Fin k`, the empty family included) and pointed maps `g r : F → X r`:

* `piPt`: the pointed product `∏_r X r`;
* `lsPair`: the coordinate pairing `L_S F → ∏_r L_S (X r)`, `z ↦ (L_S (g r) z)_r`;
* `sc_piPt`: finite (indeed arbitrary) products of simply connected spaces are simply connected;
* **`weq_lsPair`**: if `F` and every `X r` are simply connected, well-pointed and of pointed CW type, and the pairing
  `x ↦ (g r x)_r` is bijective on every `π_{m+2}` (onto `∏_r π_{m+2}(X r)`), then `lsPair` is a cubical weak
  equivalence. Proof: `π_*` of a product is the product of `π_*` (`piHomotopyGroupEquiv`), `θ : R ⊗ π_* ≅ π_* L_S` on
  `F` and on every factor, its naturality `theta_natural`, and `R ⊗ ∏_r M_r ≅ ∏_r R ⊗ M_r`
  (`TensorProduct.piRight`). No CW structure on a product is needed.
-/

open Topology StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped TensorProduct

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

variable (S : Submonoid ℤ) {k : ℕ}

/-- The pointed product of a finite family of pointed spaces. -/
abbrev piPt (X : Fin k → PtSp.{u}) : PtSp.{u} := ⟨∀ r, (X r).carrier, fun r => (X r).base⟩

/-- Products of simply connected spaces are simply connected. -/
theorem sc_piPt {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, SimplyConnectedSpace (Z i)] :
    SimplyConnectedSpace (∀ i, Z i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

variable (F : PtSp.{u}) (X : Fin k → PtSp.{u}) (g : ∀ r, PtHom F (X r))

/-- The localized coordinate pairing as a continuous map into the product. -/
def lsPairC : C(LS.{u} S F, ∀ r, LS.{u} S (X r)) := ContinuousMap.pi fun r => lsMap.{u} S (g r)

/-- **The localized coordinate pairing** `L_S F → ∏_r L_S (X r)`. -/
def lsPair : PtHom (lsPt.{u} S F) (piPt fun r => lsPt.{u} S (X r)) :=
  ⟨lsPairC S F X g, funext fun r => lsMap_base.{u} S (g r)⟩

/-- The `r`-th coordinate of `π_*(lsPair)` is `π_*(L_S (g r))`. -/
theorem pi_lsPair_coord (m : ℕ) (a : π_ (m + 2) (LS.{u} S F) (lsBase.{u} S F)) (r : Fin k) :
    piHomotopyGroupEquiv (fun r => LS.{u} S (X r)) (fun r => lsBase.{u} S (X r)) (Fin (m + 2))
        (HomotopyGroup.map (lsPairC S F X g) (funext fun r => lsMap_base.{u} S (g r)) a) r =
      HomotopyGroup.map (lsMap.{u} S (g r)) (lsMap_base.{u} S (g r)) a := by
  rw [piHomotopyGroupEquiv_apply, ← SimplyConnectedRComparison.map_eq_sffc01]
  exact (HomotopyGroup.map_comp_apply (piProj _ r) rfl (lsPairC S F X g) _ a).trans
    (HomotopyGroup.map_congr rfl _ _ a)

variable [SimplyConnectedSpace F.carrier] [∀ r, SimplyConnectedSpace (X r).carrier]

/-- **`L_S` turns a `π_*`-isomorphism onto a finite product into a product decomposition.** -/
theorem weq_lsPair (hF : IsClosedHEP.{u} ({F.base} : Set F.carrier)) (hFc : HasPointedCWType F.carrier F.base)
    (hX : ∀ r, IsClosedHEP.{u} ({(X r).base} : Set (X r).carrier))
    (hXc : ∀ r, HasPointedCWType (X r).carrier (X r).base)
    (h : ∀ m, Function.Bijective (fun a : Additive (π_ (m + 2) F.carrier F.base) => fun r => StrictLocalizationHomotopy.piMap (g r) m a)) :
    IsCubicalWeakEquivalence (lsPair S F X g).toFun := by
  have : SimplyConnectedSpace (lsPt.{u} S F).carrier :=
    (StableAdams.ArithmeticFractureSquare.NilpotentLocalization.localization_values S F hF hFc).1
  have : ∀ r, SimplyConnectedSpace (LS.{u} S (X r)) := fun r =>
    (StableAdams.ArithmeticFractureSquare.NilpotentLocalization.localization_values S (X r) (hX r) (hXc r)).1
  have : SimplyConnectedSpace (piPt fun r => lsPt.{u} S (X r)).carrier :=
    @sc_piPt _ (fun r => LS.{u} S (X r)) _ this
  refine StableAdams.ArithmeticFractureSquare.ModP.weq_of_piMap (lsPair S F X g) fun m => ?_
  -- the tensor step
  let ψ : Additive (π_ (m + 2) F.carrier F.base) →ₗ[ℤ] ∀ r, Additive (π_ (m + 2) (X r).carrier (X r).base) :=
    LinearMap.pi fun r => StrictLocalizationHomotopy.piMap (g r) m
  have hψ : Function.Bijective ψ := h m
  let T := TensorProduct.piRight ℤ ℤ (StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S)
      fun r => Additive (π_ (m + 2) (X r).carrier (X r).base)
  have hT : Function.Bijective (fun y => T ((LinearEquiv.ofBijective ψ hψ).lTensor
      (StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S) y)) :=
    T.bijective.comp (LinearEquiv.bijective _)
  have hT' : (fun y r => tensorPi (S := S) (g r) m y) =
      (fun y => T ((LinearEquiv.ofBijective ψ hψ).lTensor (StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S) y)) := by
    funext y
    induction y using TensorProduct.induction_on with
    | zero => funext r; simp only [map_zero, Pi.zero_apply]
    | tmul s a => funext r; rfl
    | add x y hx hy =>
      funext r
      have hx' := congrFun hx r
      have hy' := congrFun hy r
      simp only [map_add, Pi.add_apply] at hx' hy' ⊢
      rw [hx', hy']
  -- the composite with θ
  have hθ : Function.Bijective (fun y r => theta.{u} S (X r) m (tensorPi (S := S) (g r) m y)) := by
    have hp : Function.Bijective (Pi.map fun r => theta.{u} S (X r) m) :=
      ⟨fun a b e => funext fun r => (bijective_theta (S := S) (X r) (hX r) (hXc r) m).1 (congrFun e r),
        fun b => ⟨fun r => ((bijective_theta (S := S) (X r) (hX r) (hXc r) m).2 (b r)).choose,
          funext fun r => ((bijective_theta (S := S) (X r) (hX r) (hXc r) m).2 (b r)).choose_spec⟩⟩
    have := hp.comp (hT'.symm ▸ hT)
    exact this
  have hΨ : Function.Bijective (fun x : Additive (π_ (m + 2) (LS.{u} S F) (lsBase.{u} S F)) =>
      fun r => lsPi (S := S) (g r) m x) := by
    have e : ((fun x : Additive (π_ (m + 2) (LS.{u} S F) (lsBase.{u} S F)) => fun r => lsPi (S := S) (g r) m x) ∘
        theta.{u} S F m) = fun y r => theta.{u} S (X r) m (tensorPi (S := S) (g r) m y) := by
      funext y r
      exact LinearMap.congr_fun (theta_natural (S := S) (g r) m) y
    rw [← e] at hθ
    exact (Function.Bijective.of_comp_iff _ (bijective_theta (S := S) F hF hFc m)).1 hθ
  -- through the product decomposition of `π_*`
  let E : Additive (π_ (m + 2) (piPt fun r => lsPt.{u} S (X r)).carrier (piPt fun r => lsPt.{u} S (X r)).base) →
      ∀ r, Additive (π_ (m + 2) (LS.{u} S (X r)) (lsBase.{u} S (X r))) := fun a r =>
    Additive.ofMul (piHomotopyGroupEquiv (fun r => LS.{u} S (X r)) (fun r => lsBase.{u} S (X r)) (Fin (m + 2))
      (Additive.toMul a) r)
  have hE : Function.Bijective E := by
    have h1 := (piHomotopyGroupEquiv (fun r => LS.{u} S (X r)) (fun r => lsBase.{u} S (X r))
      (Fin (m + 2))).bijective
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · exact Additive.toMul.injective (h1.1 (funext fun r => Additive.ofMul.injective (congrFun hab r)))
    · obtain ⟨a, ha⟩ := h1.2 fun r => Additive.toMul (c r)
      exact ⟨Additive.ofMul a, funext fun r =>
        (congrArg (fun z => Additive.ofMul (z r)) ha).trans (ofMul_toMul (c r))⟩
  have hc : E ∘ StrictLocalizationHomotopy.piMap (lsPair S F X g) m = fun x r => lsPi (S := S) (g r) m x := by
    funext x r
    exact congrArg Additive.ofMul (pi_lsPair_coord S F X g m (Additive.toMul x) r)
  rw [← hc] at hΨ
  exact (Function.Bijective.of_comp_iff' hE _).1 hΨ

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
