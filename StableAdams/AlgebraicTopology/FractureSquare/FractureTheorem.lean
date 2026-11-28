module

public import StableAdams.AlgebraicTopology.FractureSquare.AbelianGroup
public import StableAdams.Topology.Homotopy.HomotopyPullback.MayerVietoris
public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.FractureSquare.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `p`-local arithmetic fracture theorem (relative to a completion model)

The `p`-local arithmetic fracture theorem (Bousfield–Kan VI.8):

> For a pointed simply connected CW space `X` with finitely generated integral homology in every
> degree, there is a natural weak equivalence `X_(p) ≃ X_ℚ ×^h_{(X^∧_p)_ℚ} X^∧_p`. The maps are
> the canonical localization and completion maps. Naturality is required for the full diagrams of
> rigid sections, not just for a single underlying space.

The route below is the classical one.

**What is proved here.** The theorem for every *completion model*: a pointed simply connected space
`C` of pointed CW type with a pointed map `κ : X → C` inducing `π_n X ⊗ ℤ_p ≅ π_n C`
(`a ⊗ 1 ↦ κ_* a`, all `n ≥ 2`; `IsPCompletionMap`). For such `(C, κ)` and the homotopy pullback
`P = X_ℚ ×^h_{C_ℚ} C` of `L_ℚ κ : X_ℚ → C_ℚ ← C : η_C` (`FracPullback κ`):

1. `P` is simply connected;
2. the canonical map `θ : X → P` has `pr_C ∘ θ = κ` and `pr_{X_ℚ} ∘ θ = η_ℚ` strictly;
3. `π_n P ≅ π_n X ⊗ ℤ_(p)` with `θ_* a ↦ a ⊗ 1`, and `π_n P` is `ℤ_(p)`-local (`n ≥ 2`);
4. `π_n X_ℚ × π_n C → π_n C_ℚ` is onto (Mayer–Vietoris input);
5. **the weak equivalence**: there is `g : X_(p) → P` with `g ∘ η_(p) ≃ θ` rel the basepoint,
   unique up to pointed homotopy, and every such `g` is a cubical weak homotopy equivalence;
   so under `g` the projections of `P` are the localization `X_(p) → X_ℚ` and the map
   `X_(p) → C` induced by `κ`, up to pointed homotopy;
6. **naturality**: `θ` is strictly natural for maps of completion data (with the induced map
   `fracPullbackMap` of homotopy pullbacks), and `g` is natural up to pointed homotopy.

**Models.** `X_(p) = L_S X` with `S = Spos p`, `X_ℚ = L_S X` with `S = Spositive`
(`SphereDegree.LS`), `η = SphereDegree.eta`, `L_S` on maps `ReducedLocalization.lsMap`, the
identifications `piTensorEquiv`, `ℤ_(p) = PLocal.R p`,
`ℤ_p = ℤ_[p]` (Mathlib `PadicInt`). The homotopy pullback is `C ×_{C_ℚ} M_r` for the mapping-path
space `M_r` of `r = L_ℚ κ` (`PathModels.mappingPath`, endpoint Serre fibration). Homotopy groups
are Mathlib's cubical ones; "weak equivalence" is `Serre.IsCubicalWeakEquivalence`. Hypotheses on
`X` and `C`: `SimplyConnectedSpace`, well-pointed `IsClosedHEP {x₀}`,
`HasPointedCWType`; `_of_cwComplex` gives the version for actual Hausdorff CW complexes.

**Not proved here.** In the statement, `X^∧_p` is the
Bousfield–Kan `p`-completion. The library's completion (`StableAdams.ArithmeticFractureSquare.Totalization.completion`)
is a simplicial set; the missing
input here is exactly `IsPCompletionMap` for (a CW model of the realization of) that completion, i.e.
`π_n(X^∧_p) ≅ π_n X ⊗ ℤ_p` for simply connected `X` of finite type, together with the passage from
finitely generated homology to finitely generated homotopy groups. Strict naturality for diagrams of rigid sections is provided for `θ` (and
`fracPullbackMap`); the comparison `g` with `X_(p)` is natural up to pointed homotopy only.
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

/-- **The arithmetic fracture theorem for a completion model** (all clauses). -/
def Statement : Prop :=
  ∀ (X C : PtSp.{u}) [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace C.carrier]
    (_hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (_hXc : HasPointedCWType X.carrier X.base)
    (_hC : IsClosedHEP.{u} ({C.base} : Set C.carrier)) (_hCc : HasPointedCWType C.carrier C.base)
    (κ : PtHom X C), IsPCompletionMap p κ →
    -- 1. the homotopy pullback is simply connected
    SimplyConnectedSpace (FracPullback κ) ∧
    -- 2. the canonical maps
    ((hoFst (rQ κ) (lQ C)).comp (theta κ) = κ.toFun ∧
      (hoY (rQ κ) (lQ C)).comp (theta κ) = eta.{u} SQ X) ∧
    -- 3. homotopy groups: `π_n P ≅ π_n X ⊗ ℤ_(p)`, `ℤ_(p)`-local
    (∀ k : ℕ, ∃ ψ : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)),
      ∀ a, ψ (a ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta κ) rfl (Additive.toMul a))) ∧
    (∀ k : ℕ, LocalizationCalculus.IsLocal (SP p)
      (Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)))) ∧
    -- 4. the Mayer–Vietoris surjectivity
    (∀ (k : ℕ) (w : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ C) (lQ C (κ.toFun X.base))),
      ∃ (y : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ X) (eta.{u} SQ X X.base))
        (c : HomotopyGroup (Fin (k + 2)) C.carrier (κ.toFun X.base)),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rQ κ) (baseEq κ) y *
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (lQ C) rfl c) ∧
    -- 5. the weak equivalence `X_(p) ≃ X_ℚ ×^h_{C_ℚ} C`
    (∃ g : C(LS.{u} (SP p) X, FracPullback κ), g (lsBase.{u} (SP p) X) = theta κ X.base ∧
      HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base} ∧
      (∀ g' : C(LS.{u} (SP p) X, FracPullback κ), g' (lsBase.{u} (SP p) X) = theta κ X.base →
        HomotopicRel (g'.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
          HomotopicRel g' g {lsBase.{u} (SP p) X} ∧ IsCubicalWeakEquivalence g')) ∧
    -- 6. naturality
    (∀ {X' C' : PtSp.{u}} {κ' : PtHom X' C'} (f : PtHom X X') (fC : PtHom C C')
        (hsq : PtHom.comp κ' f = PtHom.comp fC κ),
      (fracPullbackMap f fC hsq).comp (theta κ) = (theta κ').comp f.toFun ∧
      (hoFst (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) =
        fC.toFun.comp (hoFst (rQ κ) (lQ C)) ∧
      (hoY (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) =
        (lsMap.{u} SQ f).comp (hoY (rQ κ) (lQ C)) ∧
      ([SimplyConnectedSpace X'.carrier] → [SimplyConnectedSpace C'.carrier] →
        IsClosedHEP.{u} ({X'.base} : Set X'.carrier) → HasPointedCWType X'.carrier X'.base →
        IsClosedHEP.{u} ({C'.base} : Set C'.carrier) → HasPointedCWType C'.carrier C'.base →
        IsPCompletionMap p κ' →
        ∀ (g : C(LS.{u} (SP p) X, FracPullback κ)), g (lsBase.{u} (SP p) X) = theta κ X.base →
          HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
        ∀ (g' : C(LS.{u} (SP p) X', FracPullback κ')),
          g' (lsBase.{u} (SP p) X') = theta κ' X'.base →
          HomotopicRel (g'.comp (eta.{u} (SP p) X')) (theta κ') {X'.base} →
          HomotopicRel ((fracPullbackMap f fC hsq).comp g) (g'.comp (lsMap.{u} (SP p) f))
            {lsBase.{u} (SP p) X}))

/-- **`arithmetic-fracture-nilpotent-spaces`**, for every prime `p` and every completion model
`κ : X → C` (see the module docstring for the remaining gap to the Bousfield–Kan completion). -/
theorem arithmetic_fracture_nilpotent_spaces : Statement.{u} p := by
  intro X C _ _ hX hXc hC hCc κ hκ
  refine ⟨simplyConnected_fracture p hX hXc hC hCc κ hκ, ⟨rfl, rfl⟩,
    pi_fracture p hX hXc hC hCc κ hκ, isLocal_fracture p hX hXc hC hCc κ hκ,
    surjective_fracture p hX hXc hC hCc κ hκ, fracture_equivalence p hX hXc hC hCc κ hκ, ?_⟩
  intro X' C' κ' f fC hsq
  refine ⟨fracPullbackMap_theta f fC hsq, rfl, rfl, ?_⟩
  intro _ _ hX' hXc' hC' hCc' hκ' g hg0 hg g' hg0' hg'
  exact fracture_natural p hX' hXc' hC' hCc' hκ' f fC hsq g hg0 hg g' hg0' hg'

end StableAdams.ArithmeticFractureSquare.ArithmeticFracture
