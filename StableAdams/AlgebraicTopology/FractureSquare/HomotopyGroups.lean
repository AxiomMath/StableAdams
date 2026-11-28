module

public import StableAdams.AlgebraicTopology.FractureSquare.AbelianGroup
public import StableAdams.Topology.Homotopy.HomotopyPullback.MayerVietoris
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Existence
import all Mathlib.AlgebraicTopology.Reedy.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Topology.Defs.Filter
import all TauCeti.Topology.Homotopy.GenLoop.Map
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.HomotopyInvariance
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arithmetic fracture square of simply connected spaces: homotopy groups

For a pointed simply connected space `X` of pointed CW type and a map `κ : X → C` to a pointed
simply connected space of pointed CW type which induces `π_n X ⊗ ℤ_p ≅ π_n C` (`n ≥ 2`, with
`a ⊗ 1 ↦ κ_* a`), let `P = X_ℚ ×^h_{C_ℚ} C` be the homotopy pullback of
`L_ℚ κ : X_ℚ → C_ℚ ← C : ℓ_C` (`hoPullback`). The canonical map `θ : X → P`,
`x ↦ (κ x, η_X x, const)`, satisfies:

* `pi_fracture`: `π_n P ≅ π_n X ⊗ ℤ_(p)` with `θ_* a ↦ a ⊗ 1` (`n ≥ 2`);
* `surjective_fracture`: `π_n X_ℚ × π_n C → π_n C_ℚ` is onto;
* `simplyConnected_fracture`: `P` is simply connected.

All localizations are the existing `L_S` (`SphereDegree.LS`, `S = Spositive` for `ℚ`), with the
homotopy-group identifications `piTensorEquiv` of `nilpotent-space-localization`.
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
open ContinuousMap
open scoped unitInterval Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ArithmeticFracture

variable (p : ℕ) [hp : Fact p.Prime]

/-- `S = ℤ_{>0}`, `S⁻¹ℤ ≅ ℚ`. -/
abbrev SQ : Submonoid ℤ := LocalizationCalculus.Spositive

/-- `S = ` positive integers prime to `p`, `S⁻¹ℤ ≅ ℤ_(p)`. -/
abbrev SP : Submonoid ℤ := LocalizationCalculus.Spos p

/-- `Localization SQ ≅ ℚ`. -/
abbrev eQ : LocalizationCalculus.R SQ ≃+* ℚ := LocalizationCalculus.equivRat.toRingEquiv

/-- `Localization (SP p) ≅ ℤ_(p)`. -/
abbrev eP : LocalizationCalculus.R (SP p) ≃+* PLocal.R p :=
  (LocalizationCalculus.equivPLocal p).toRingEquiv

/-- **The completion hypothesis**: `κ : X → C` induces `π_n X ⊗ ℤ_p ≅ π_n C` for all `n ≥ 2`,
`a ⊗ 1 ↦ κ_* a`. (For `X` of finite type this is satisfied by the `p`-completion.) -/
def IsPCompletionMap {X C : PtSp.{u}} (κ : PtHom X C) : Prop :=
  ∀ k : ℕ, ∃ v : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] ℤ_[p] ≃+
      Additive (π_ (k + 2) C.carrier C.base),
    ∀ a, v (a ⊗ₜ 1) = piMap κ k a

variable {X C : PtSp.{u}}

/-- `L_ℚ κ : X_ℚ → C_ℚ`. -/
abbrev rQ (κ : PtHom X C) : C(LS.{u} SQ X, LS.{u} SQ C) := lsMap.{u} SQ κ

/-- `ℓ : C → C_ℚ`. -/
abbrev lQ (C : PtSp.{u}) : C(C.carrier, LS.{u} SQ C) := eta.{u} SQ C

/-- **The homotopy pullback** `X_ℚ ×^h_{C_ℚ} C`. -/
abbrev FracPullback (κ : PtHom X C) : Type u := hoPullback (rQ κ) (lQ C)

/-- **The canonical map** `θ : X → X_ℚ ×^h_{C_ℚ} C`, `x ↦ (κ x, η x, const)`, from the strictly
commuting square `L_ℚ κ ∘ η_X = η_C ∘ κ`. -/
def theta (κ : PtHom X C) : C(X.carrier, FracPullback κ) :=
  hoLift (rQ κ) (lQ C) (eta.{u} SQ X) κ.toFun (lsMap_comp_eta.{u} SQ κ)

theorem baseEq (κ : PtHom X C) :
    rQ κ (eta.{u} SQ X X.base) = lQ C (κ.toFun X.base) :=
  DFunLike.congr_fun (lsMap_comp_eta.{u} SQ κ) X.base

theorem theta_base (κ : PtHom X C) :
    theta κ X.base = hoPoint (rQ κ) (lQ C) (κ.toFun X.base) (eta.{u} SQ X X.base) (baseEq κ) := rfl

/-! ### Conversions between the two `π_*` maps -/

theorem toMul_lsPi (κ : PtHom X C) (k : ℕ)
    (b : Additive (π_ (k + 2) (LS.{u} SQ X) (lsBase.{u} SQ X))) (h) :
    Additive.toMul (lsPi (S := SQ) κ k b) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (rQ κ) h (Additive.toMul b) :=
  SimplyConnectedRComparison.map_eq_sffc01 _ _ _

theorem toMul_etaPi (Y : PtSp.{u}) (S : Submonoid ℤ) (k : ℕ)
    (b : Additive (π_ (k + 2) Y.carrier Y.base)) :
    Additive.toMul (etaPi.{u} S Y k b) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (eta.{u} S Y) rfl (Additive.toMul b) :=
  SimplyConnectedRComparison.map_eq_sffc01 _ _ _

theorem toMul_piMap {Y Z : PtSp.{u}} (f : PtHom Y Z) (k : ℕ)
    (b : Additive (π_ (k + 2) Y.carrier Y.base)) :
    Additive.toMul (piMap f k b) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f.toFun f.map_base (Additive.toMul b) :=
  SimplyConnectedRComparison.map_eq_sffc01 _ _ _

/-! ### The core computation (with `C`'s basepoint `κ(x₀)`) -/

section Core

variable [SimplyConnectedSpace X.carrier] (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
  (hXc : HasPointedCWType X.carrier X.base)

include hX hXc in
/-- The two translation identities, for `C` pointed at `κ(x₀)`. -/
theorem translate (Cc : Type u) [TopologicalSpace Cc] [SimplyConnectedSpace Cc] (κ₀ : C(X.carrier, Cc))
    (hC : IsClosedHEP.{u} ({κ₀ X.base} : Set Cc)) (hCc : HasPointedCWType Cc (κ₀ X.base)) (k : ℕ)
    (v : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] ℤ_[p] ≃+
      Additive (π_ (k + 2) Cc (κ₀ X.base)))
    (hv : ∀ a, v (a ⊗ₜ 1) = piMap (Y := ⟨Cc, κ₀ X.base⟩) ⟨κ₀, rfl⟩ k a) :
    (∀ x, lsPi (S := SQ) (Y := ⟨Cc, κ₀ X.base⟩) ⟨κ₀, rfl⟩ k
        (NilpotentLocalization.piTensorEquiv SQ (eQ) X hX hXc k x) =
      NilpotentLocalization.piTensorEquiv SQ (eQ) (⟨Cc, κ₀ X.base⟩ : PtSp.{u}) hC hCc k
        (psiMap p _ v (alpha p _ x))) ∧
    (∀ y, etaPi.{u} SQ (⟨Cc, κ₀ X.base⟩ : PtSp.{u}) k (v y) =
      NilpotentLocalization.piTensorEquiv SQ (eQ) (⟨Cc, κ₀ X.base⟩ : PtSp.{u}) hC hCc k
        (psiMap p _ v (beta p _ y))) := by
  constructor
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a q =>
      change lsPi (S := SQ) (Y := ⟨Cc, κ₀ X.base⟩) ⟨κ₀, rfl⟩ k
          (NilpotentLocalization.piTensor SQ (eQ) X k (a ⊗ₜ q)) =
        NilpotentLocalization.piTensor SQ (eQ) (⟨Cc, κ₀ X.base⟩ : PtSp.{u}) k
          (psiMap p _ v (alpha p _ (a ⊗ₜ q)))
      rw [alpha_tmul, psiMap_tmul, hv, NilpotentLocalization.piTensor_tmul,
        NilpotentLocalization.piTensor_tmul, map_smul, lsPi_etaPi]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
  · intro y
    change _ = NilpotentLocalization.piTensor SQ (eQ) (⟨Cc, κ₀ X.base⟩ : PtSp.{u}) k
      (psiMap p _ v (y ⊗ₜ 1))
    rw [psiMap_tmul, NilpotentLocalization.piTensor_tmul_one]

variable (Cc : Type u) [TopologicalSpace Cc] [SimplyConnectedSpace Cc] (κ₀ : C(X.carrier, Cc))
  (hC : IsClosedHEP.{u} ({κ₀ X.base} : Set Cc)) (hCc : HasPointedCWType Cc (κ₀ X.base))

/-- `C` pointed at `κ(x₀)`. -/
abbrev Cpt : PtSp.{u} := ⟨Cc, κ₀ X.base⟩

/-- `κ` as a pointed map to `Cpt`. -/
abbrev κpt : PtHom X (Cpt Cc κ₀) := ⟨κ₀, rfl⟩

include hX hXc hC hCc in
/-- **Surjectivity** of `π_n X_ℚ × π_n C → π_n C_ℚ`, `(y, c) ↦ (L_ℚ κ)_* y · ℓ_* c`. -/
theorem core_surj (hκ : IsPCompletionMap p (κpt Cc κ₀)) (k : ℕ)
    (w : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ (Cpt Cc κ₀)) (lQ (Cpt Cc κ₀) (κ₀ X.base))) :
    ∃ (y : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ X) (eta.{u} SQ X X.base))
      (c : HomotopyGroup (Fin (k + 2)) Cc (κ₀ X.base)),
      w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rQ (κpt Cc κ₀)) (baseEq (κpt Cc κ₀)) y *
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (lQ (Cpt Cc κ₀)) rfl c := by
  obtain ⟨v, hv⟩ := hκ k
  obtain ⟨T1, T2⟩ := translate p hX hXc Cc κ₀ hC hCc k v hv
  set u := NilpotentLocalization.piTensorEquiv SQ (eQ) X hX hXc k
  set W := NilpotentLocalization.piTensorEquiv SQ (eQ) (Cpt Cc κ₀) hC hCc k
  obtain ⟨x, y, hxy⟩ := fracture_surjective p _ ((psiMap p _ v).symm (W.symm (Additive.ofMul w)))
  refine ⟨Additive.toMul (u x), Additive.toMul (v y), ?_⟩
  have h : Additive.ofMul w = lsPi (S := SQ) (κpt Cc κ₀) k (u x) + etaPi.{u} SQ (Cpt Cc κ₀) k (v y) := by
    rw [T1, T2, ← map_add, ← map_add, hxy, AddEquiv.apply_symm_apply]
    exact (W.apply_symm_apply _).symm
  have e1 := toMul_lsPi (κpt Cc κ₀) k (u x) (baseEq (κpt Cc κ₀))
  have e2 := toMul_etaPi (Cpt Cc κ₀) SQ k (v y)
  refine (congrArg Additive.toMul h).trans ?_
  exact (toMul_add _ _).trans (congrArg₂ (· * ·) e1 e2)

include hX hXc hC hCc in
/-- **`π_n` of the fracture pullback** (`n = k + 2`): an additive isomorphism
`π_n X ⊗ ℤ_(p) ≅ π_n(X_ℚ ×^h_{C_ℚ} C)` sending `a ⊗ 1` to `θ_* a`. -/
theorem core_pi (hκ : IsPCompletionMap p (κpt Cc κ₀)) (k : ℕ) :
    ∃ ψ : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback (κpt Cc κ₀)) (theta (κpt Cc κ₀) X.base)),
      ∀ a, ψ (a ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (κpt Cc κ₀)) rfl (Additive.toMul a)) := by
  obtain ⟨v, hv⟩ := hκ k
  obtain ⟨T1, T2⟩ := translate p hX hXc Cc κ₀ hC hCc k v hv
  set u := NilpotentLocalization.piTensorEquiv SQ (eQ) X hX hXc k
  set W := NilpotentLocalization.piTensorEquiv SQ (eQ) (Cpt Cc κ₀) hC hCc k
  set r := rQ (κpt Cc κ₀)
  set l := lQ (Cpt Cc κ₀)
  set x₀ := theta (κpt Cc κ₀) X.base
  let mY := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoY r l)
    (rfl : hoY r l x₀ = lsBase.{u} SQ X)
  let mC := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoFst r l)
    (rfl : hoFst r l x₀ = κ₀ X.base)
  let J : Additive (HomotopyGroup (Fin (k + 2)) (FracPullback (κpt Cc κ₀)) x₀) →+
      (Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] ℚ) ×
        (Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] ℤ_[p]) :=
    AddMonoidHom.prod (u.symm.toAddMonoidHom.comp (MonoidHom.toAdditive mY))
      (v.symm.toAddMonoidHom.comp (MonoidHom.toAdditive mC))
  have hJ : ∀ z, J z = (u.symm (Additive.ofMul (mY (Additive.toMul z))),
      v.symm (Additive.ofMul (mC (Additive.toMul z)))) := fun z => rfl
  have hWinj : Function.Injective fun t => W (psiMap p _ v t) :=
    W.injective.comp (psiMap p _ v).injective
  -- injectivity
  have hJinj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun z hz => ?_
    rw [hJ, Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff] at hz
    have h1 : mY (Additive.toMul z) = 1 := hz.1
    have h2 : mC (Additive.toMul z) = 1 := hz.2
    have := ho_injective r l (baseEq (κpt Cc κ₀)) (k + 1)
      (core_surj p hX hXc Cc κ₀ hC hCc hκ (k + 1)) (Additive.toMul z) h1 h2
    exact Additive.toMul.injective this
  -- the range
  have hrange : ∀ x y, (∃ z, J z = (x, y)) ↔ alpha p _ x = beta p _ y := by
    intro x y
    constructor
    · rintro ⟨z, hz⟩
      rw [hJ, Prod.mk.injEq] at hz
      have hx : u x = Additive.ofMul (mY (Additive.toMul z)) :=
        ((LinearEquiv.symm_apply_eq u).1 hz.1).symm
      have hy : v y = Additive.ofMul (mC (Additive.toMul z)) :=
        ((AddEquiv.symm_apply_eq v).1 hz.2).symm
      have hsq := ho_square r l (baseEq (κpt Cc κ₀)) (k + 2) (Additive.toMul z)
      apply hWinj
      simp only
      rw [← T1, ← T2]
      apply Additive.toMul.injective
      refine (toMul_lsPi _ _ (u x) (baseEq (κpt Cc κ₀))).trans ?_
      refine Eq.trans ?_ (toMul_etaPi _ _ _ (v y)).symm
      rw [hx, hy]
      exact hsq
    · intro h
      have heq : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (baseEq (κpt Cc κ₀)) (Additive.toMul (u x)) =
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (Additive.toMul (v y)) := by
        refine (toMul_lsPi _ _ (u x) _).symm.trans ?_
        refine Eq.trans ?_ (toMul_etaPi _ _ _ (v y))
        rw [T1, T2, h]
      obtain ⟨z, hz1, hz2⟩ := ho_pullback r l (baseEq (κpt Cc κ₀)) (k + 1) _ _ heq
      refine ⟨Additive.ofMul z, ?_⟩
      rw [hJ]
      refine Prod.ext ?_ ?_
      · exact (LinearEquiv.symm_apply_eq u).2 (congrArg Additive.ofMul hz1)
      · exact (AddEquiv.symm_apply_eq v).2 (congrArg Additive.ofMul hz2)
  have hR : J.range = (fracMap p (Additive (π_ (k + 2) X.carrier X.base))).toAddMonoidHom.range := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range, hrange, ← fracture_range]
    rfl
  have hFinj : Function.Injective
      (fracMap p (Additive (π_ (k + 2) X.carrier X.base))).toAddMonoidHom :=
    fracture_injective p _
  let ψ := (AddMonoidHom.ofInjective hFinj).trans
    ((AddEquiv.addSubgroupCongr hR.symm).trans (AddMonoidHom.ofInjective hJinj).symm)
  have hψ : ∀ w, J (ψ w) = fracMap p _ w := fun w =>
    congrArg Subtype.val ((AddMonoidHom.ofInjective hJinj).apply_symm_apply
      (AddEquiv.addSubgroupCongr hR.symm (AddMonoidHom.ofInjective hFinj w)))
  refine ⟨ψ, fun a => hJinj ?_⟩
  rw [hψ, fracMap_apply, hJ]
  refine Prod.ext ?_ ?_
  · have c1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (κpt Cc κ₀)) rfl (Additive.toMul a)) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (eta.{u} SQ X) rfl (Additive.toMul a) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoY_hoLift _ _ _ _ _) _ _ _)
    have c2 : (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (eta.{u} SQ X) rfl (Additive.toMul a)) :
        Additive (π_ (k + 2) (LS.{u} SQ X) (lsBase.{u} SQ X))) = etaPi.{u} SQ X k a :=
      congrArg Additive.ofMul (toMul_etaPi X SQ k a).symm
    have c3 := NilpotentLocalization.piTensorEquiv_symm_eta SQ (eQ) X hX hXc k a
    change a ⊗ₜ toRat p 1 = u.symm (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (κpt Cc κ₀)) rfl (Additive.toMul a))))
    rw [map_one]
    exact c3.symm.trans (congrArg u.symm (c2.symm.trans (congrArg Additive.ofMul c1.symm)))
  · have c1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (κpt Cc κ₀)) rfl (Additive.toMul a)) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map κ₀ rfl (Additive.toMul a) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoFst_hoLift _ _ _ _ _) _ _ _)
    have c2 : (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map κ₀ rfl (Additive.toMul a)) :
        Additive (π_ (k + 2) Cc (κ₀ X.base))) = piMap (κpt Cc κ₀) k a :=
      congrArg Additive.ofMul (toMul_piMap (κpt Cc κ₀) k a).symm
    have c3 : v.symm (piMap (κpt Cc κ₀) k a) = a ⊗ₜ 1 := by
      rw [AddEquiv.symm_apply_eq, hv]
    change a ⊗ₜ toZp p 1 = v.symm (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (κpt Cc κ₀)) rfl (Additive.toMul a))))
    rw [map_one]
    exact c3.symm.trans (congrArg v.symm (c2.symm.trans (congrArg Additive.ofMul c1.symm)))

end Core

/-! ### Locality of `A ⊗ ℤ_(p)` and uniqueness of extensions -/

section Local

variable {A : Type*} [AddCommGroup A]

theorem isUnit_SP {s : ℤ} (hs : s ∈ SP p) : IsUnit (s : PLocal.R p) := by
  have := IsLocalization.map_units (PLocal.R p) (M := (PLocal.P p).primeCompl)
    ⟨s, LocalizationCalculus.Spos_le_primeCompl p hs⟩
  simpa using this

theorem zsmul_tmul_eq (s : ℤ) (a : A) (r : PLocal.R p) :
    s • (a ⊗ₜ[ℤ] r) = a ⊗ₜ[ℤ] ((s : PLocal.R p) * r) := by
  have := map_zsmul (TensorProduct.mk ℤ A (PLocal.R p) a) s r
  rw [zsmul_eq_mul] at this
  exact this.symm

theorem zsmul_bijective_tensor {s : ℤ} (hs : s ∈ SP p) :
    Function.Bijective fun x : A ⊗[ℤ] PLocal.R p => s • x := by
  obtain ⟨w, hw⟩ := isUnit_SP p hs
  let m : PLocal.R p ≃ₗ[ℤ] PLocal.R p :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℤ (w : PLocal.R p))
      (LinearMap.mulLeft ℤ (↑w⁻¹ : PLocal.R p)) (by ext; simp) (by ext; simp)
  have : (fun x : A ⊗[ℤ] PLocal.R p => s • x) = (m.lTensor A : _ → _) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      rw [zsmul_tmul_eq, ← hw]
      rfl
    | add x y hx hy =>
      simp only [smul_add] at hx hy ⊢
      rw [hx, hy, map_add]
  rw [this]
  exact (m.lTensor A).bijective

/-- **Uniqueness of extensions to `A ⊗ ℤ_(p)`**: additive maps into an `S`-local group which agree
on `a ⊗ 1` agree. -/
theorem ext_of_isLocal {B : Type*} [AddCommGroup B] (hB : LocalizationCalculus.IsLocal (SP p) B)
    (f g : A ⊗[ℤ] PLocal.R p →+ B) (h : ∀ a, f (a ⊗ₜ 1) = g (a ⊗ₜ 1)) : f = g := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    obtain ⟨⟨m, s⟩, hr⟩ := IsLocalization.mk'_surjective (SP p) ((eP p).symm r)
    have hsr : (s : ℤ) • (a ⊗ₜ[ℤ] r) = m • (a ⊗ₜ[ℤ] (1 : PLocal.R p)) := by
      rw [zsmul_tmul_eq, zsmul_tmul_eq, mul_one]
      congr 1
      rw [← RingEquiv.apply_symm_apply (eP p) r, ← hr]
      have := congrArg (eP p) (IsLocalization.mk'_spec' (LocalizationCalculus.R (SP p)) m s)
      simpa [map_mul, algebraMap_int_eq] using this
    apply (hB s s.2).1
    change (s : ℤ) • f (a ⊗ₜ r) = (s : ℤ) • g (a ⊗ₜ r)
    rw [← map_zsmul, ← map_zsmul, hsr, map_zsmul, map_zsmul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Local

/-! ### Moving the basepoint of `C` -/

section Based

variable [SimplyConnectedSpace X.carrier] (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
  (hXc : HasPointedCWType X.carrier X.base) (Cc : Type u) [TopologicalSpace Cc]
  [SimplyConnectedSpace Cc] (c : Cc) (κ₀ : C(X.carrier, Cc)) (hb : κ₀ X.base = c)

include hX hXc in
theorem based_surj (hC : IsClosedHEP.{u} ({c} : Set Cc)) (hCc : HasPointedCWType Cc c)
    (hκ : IsPCompletionMap p (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩)) (k : ℕ)
    (w : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ ⟨Cc, c⟩) (lQ ⟨Cc, c⟩ (κ₀ X.base))) :
    ∃ (y : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ X) (eta.{u} SQ X X.base))
      (c' : HomotopyGroup (Fin (k + 2)) Cc (κ₀ X.base)),
      w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rQ (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩))
          (baseEq (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩)) y *
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (lQ ⟨Cc, c⟩) rfl c' := by
  subst hb
  exact core_surj p hX hXc Cc κ₀ hC hCc hκ k w

include hX hXc in
theorem based_pi (hC : IsClosedHEP.{u} ({c} : Set Cc)) (hCc : HasPointedCWType Cc c)
    (hκ : IsPCompletionMap p (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩)) (k : ℕ) :
    ∃ ψ : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩))
          (theta (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩) X.base)),
      ∀ a, ψ (a ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta (⟨κ₀, hb⟩ : PtHom X ⟨Cc, c⟩)) rfl (Additive.toMul a)) := by
  subst hb
  exact core_pi p hX hXc Cc κ₀ hC hCc hκ k

end Based

/-! ### The clauses for a general target `C` -/

section General

variable [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace C.carrier]
  (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
  (hC : IsClosedHEP.{u} ({C.base} : Set C.carrier)) (hCc : HasPointedCWType C.carrier C.base)
  (κ : PtHom X C)

include hX hXc hC hCc in
/-- **Surjectivity**: `π_n X_ℚ × π_n C → π_n C_ℚ`, `(y, c) ↦ (L_ℚ κ)_* y · ℓ_* c`, is onto
(`n = k + 2`). -/
theorem surjective_fracture (hκ : IsPCompletionMap p κ) (k : ℕ)
    (w : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ C) (lQ C (κ.toFun X.base))) :
    ∃ (y : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ X) (eta.{u} SQ X X.base))
      (c : HomotopyGroup (Fin (k + 2)) C.carrier (κ.toFun X.base)),
      w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rQ κ) (baseEq κ) y *
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (lQ C) rfl c := by
  rcases C with ⟨Cc, c⟩
  rcases κ with ⟨κ₀, hb⟩
  exact based_surj p hX hXc Cc c κ₀ hb hC hCc hκ k w

include hX hXc hC hCc in
/-- **Homotopy groups of the fracture pullback** (`n = k + 2`):
`π_n X ⊗ ℤ_(p) ≅ π_n(X_ℚ ×^h_{C_ℚ} C)`, `a ⊗ 1 ↦ θ_* a`. -/
theorem pi_fracture (hκ : IsPCompletionMap p κ) (k : ℕ) :
    ∃ ψ : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)),
      ∀ a, ψ (a ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta κ) rfl (Additive.toMul a)) := by
  rcases C with ⟨Cc, c⟩
  rcases κ with ⟨κ₀, hb⟩
  exact based_pi p hX hXc Cc c κ₀ hb hC hCc hκ k

include hX hXc hC hCc in
/-- **The fracture pullback is simply connected.** -/
theorem simplyConnected_fracture (hκ : IsPCompletionMap p κ) :
    SimplyConnectedSpace (FracPullback κ) := by
  have := (NilpotentLocalization.localization_values SQ X hX hXc).1
  have := (NilpotentLocalization.localization_values SQ C hC hCc).1
  exact ho_simplyConnected (rQ κ) (lQ C) (baseEq κ)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (surjective_fracture p hX hXc hC hCc κ hκ 0)

include hX hXc hC hCc in
/-- **The homotopy groups of the fracture pullback are `ℤ_(p)`-local** (`n = k + 2`). -/
theorem isLocal_fracture (hκ : IsPCompletionMap p κ) (k : ℕ) :
    LocalizationCalculus.IsLocal (SP p)
      (Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base))) := by
  obtain ⟨ψ, -⟩ := pi_fracture p hX hXc hC hCc κ hκ k
  intro s hs
  have hb := zsmul_bijective_tensor p (A := Additive (π_ (k + 2) X.carrier X.base)) hs
  have : (fun z : Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)) =>
      s • z) = ψ ∘ (fun x => s • x) ∘ ψ.symm := by
    funext z
    simp [map_zsmul]
  rw [this]
  exact ψ.bijective.comp (hb.comp ψ.symm.bijective)

include hX hXc hC hCc in
/-- **The `p`-local arithmetic fracture theorem** (weak equivalence clause): the localization
`η : X → X_(p)` and `θ : X → X_ℚ ×^h_{C_ℚ} C` are related by a pointed map
`g : X_(p) → X_ℚ ×^h_{C_ℚ} C` with `g ∘ η ≃ θ` rel the basepoint, unique up to pointed homotopy,
and every such `g` is a cubical weak homotopy equivalence. -/
theorem fracture_equivalence (hκ : IsPCompletionMap p κ) :
    ∃ g : C(LS.{u} (SP p) X, FracPullback κ), g (lsBase.{u} (SP p) X) = theta κ X.base ∧
      HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base} ∧
      (∀ g' : C(LS.{u} (SP p) X, FracPullback κ), g' (lsBase.{u} (SP p) X) = theta κ X.base →
        HomotopicRel (g'.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
          HomotopicRel g' g {lsBase.{u} (SP p) X} ∧ IsCubicalWeakEquivalence g') := by
  have := simplyConnected_fracture p hX hXc hC hCc κ hκ
  have hZ : ∀ k : ℕ, Nonempty (Module (PLocal.R p)
      (Additive (π_ (k + 2) (FracPullback κ) (theta κ X.base)))) := fun k =>
    NilpotentLocalization.nonempty_module_of_isLocal (SP p) (eP p)
      (isLocal_fracture p hX hXc hC hCc κ hκ k)
  have hinit := NilpotentLocalization.localization_initial (SP p) (eP p) X (FracPullback κ)
    (theta κ X.base) hZ
  obtain ⟨g, hg0, hg⟩ := hinit.1 (theta κ) rfl
  -- every such map is a weak equivalence
  have hweq : ∀ g' : C(LS.{u} (SP p) X, FracPullback κ),
      ∀ hg0' : g' (lsBase.{u} (SP p) X) = theta κ X.base,
      HomotopicRel (g'.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
        IsCubicalWeakEquivalence g' := by
    intro g' hg0' hg'
    have := (NilpotentLocalization.localization_values (SP p) X hX hXc).1
    refine isCubicalWeakEquivalence_of_simplyConnected g' (lsBase.{u} (SP p) X) fun k => ?_
    refine bijective_sffc01_of_bijective_map g' hg0' ?_
    have hmap : HomotopyGroup.map (N := Fin (k + 2)) g' hg0' =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g' hg0' :=
      funext (SimplyConnectedRComparison.map_eq_sffc01 g' hg0')
    rw [hmap]
    obtain ⟨ψ, hψ⟩ := pi_fracture p hX hXc hC hCc κ hκ k
    let ψX := NilpotentLocalization.piTensorEquiv (SP p) (eP p) X hX hXc k
    let gA : Additive (π_ (k + 2) (LS.{u} (SP p) X) (lsBase.{u} (SP p) X)) →+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)) :=
      MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom g' hg0')
    have hcomp : gA.comp ψX.toAddMonoidHom = ψ.toAddMonoidHom := by
      refine ext_of_isLocal p (isLocal_fracture p hX hXc hC hCc κ hκ k) _ _ fun a => ?_
      change gA (NilpotentLocalization.piTensor (SP p) (eP p) X k (a ⊗ₜ 1)) = ψ (a ⊗ₜ 1)
      rw [NilpotentLocalization.piTensor_tmul_one, hψ]
      change Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g' hg0'
        (Additive.toMul (etaPi.{u} (SP p) X k a))) = _
      refine congrArg Additive.ofMul ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g' hg0'
        (eta.{u} (SP p) X) rfl (Additive.toMul a)).trans ?_)
      exact BasedHomotopyInvariance.map_eq_of_homotopicRel hg' _ rfl (Additive.toMul a)
    have hbij : Function.Bijective gA := by
      have : (gA : _ → _) = ψ ∘ ψX.symm := by
        funext b
        have := DFunLike.congr_fun hcomp (ψX.symm b)
        simpa using this
      rw [this]
      exact ψ.bijective.comp ψX.symm.bijective
    have hfun : (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g' hg0' : _ → _) =
        Additive.toMul ∘ gA ∘ Additive.ofMul := rfl
    rw [hfun]
    exact Additive.toMul.bijective.comp (hbij.comp Additive.ofMul.bijective)
  refine ⟨g, hg0, hg, fun g' hg0' hg' => ⟨?_, hweq g' hg0' hg'⟩⟩
  exact hinit.2.1 g' g hg0' hg0 (hg'.trans hg.symm)

end General

end StableAdams.ArithmeticFractureSquare.ArithmeticFracture
