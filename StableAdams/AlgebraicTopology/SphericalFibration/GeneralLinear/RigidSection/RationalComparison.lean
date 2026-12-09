module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.FreeTransitiveFactor
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.FiniteProduct
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.CategoryTheory.Countable
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational comparison of rigid sections

For `n`, a multi-index `I : Fin n → ℕ` and the set `S` of nonzero elements of a pointed subset of
`𝐧`, the rigid section of the normalizer (resp. general-linear) Gamma-space is, in the action-bar
model,
`E_I^S = B(X_S^I × G_I^+, G_I)`,  `G_I = G^I × G_I^+`,
with `X_S^I = ∏_t V_t` (`V_t = 𝕊^{i_t}` for `t ∈ S`, the basepoint otherwise), `G^I = ∏_t G_{i_t}`
acting factorwise, and `G_I^+ = ∏_{T, |T| ≥ 2} G_{μ_I(T)}` acting on itself by right multiplication.

* `isIso_rigidMap`: the map `E_I^S(N) ⟶ E_I^S(GL)` induced by the inclusions `N_i ⊂ GL_i` and the
  identity of `X_S^I` is a rational homology isomorphism, for every `n` (including `0`), every `I`
  (including zero ranks) and every `S` (including `∅`, the base `B_I`).
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Indexing -/

/-- The pointed subsets with at least two nonzero elements, by their nonzero parts. -/
abbrev HIdx (n : ℕ) : Type := {T : Finset (Fin n) // 2 ≤ T.card}

/-- `μ_I(T) = ∑_{t ∈ T} i_t`. -/
def muI {n : ℕ} (I : Fin n → ℕ) (T : HIdx n) : ℕ := ∑ t ∈ T.1, I t

variable (n : ℕ) (I : Fin n → ℕ)

/-- `N_I^+ = ∏_T N_{μ_I(T)}`. -/
abbrev NPlus : Type := ∀ T : HIdx n, monomial (Fin (muI I T))

/-- `GL_I^+ = ∏_T GL_{μ_I(T)}`. -/
abbrev GLPlus : Type := ∀ T : HIdx n, MatrixUnits (muI I T)

/-- The inclusion `N_I^+ ⊂ GL_I^+`. -/
def plusIncl : NPlus n I →* GLPlus n I :=
  MonoidHom.pi fun T => (monomial (Fin (muI I T))).subtype.comp (Pi.evalMonoidHom _ T)

theorem continuous_plusIncl : Continuous (plusIncl n I) :=
  continuous_pi fun T => continuous_subtype_val.comp (continuous_apply T)

/-! ### The singleton part -/

/-- The factorwise data of `B(X_S^I, N^I) ⟶ B(X_S^I, GL^I)`. -/
def rigidFam (S : Finset (Fin n)) : CompFamily n where
  H t := monomial (Fin (I t))
  G t := MatrixUnits (I t)
  X t := sphSet (I t) (decide (t ∈ S))
  α t := fN (I t) (decide (t ∈ S))
  β t := fGL (I t) (decide (t ∈ S))
  hα t := continuous_fN _ _
  hβ t := continuous_fGL _ _
  φ t := (monomial (Fin (I t))).subtype
  hφ _ := continuous_subtype_val
  compat t := fN_compat _ _

theorem isIso_rigidFam_piMap (S : Finset (Fin n)) (N : ℕ) :
    IsIso (SSet.homologyMap (rigidFam n I S).piMap ratCoeff N) := by
  refine isIso_piComparison (rigidFam n I S) (fun t N => ?_) N
  exact isIso_sphFactor (I t) (decide (t ∈ S)) N

/-! ### The rigid sections -/

/-- `E_I^S(N) = B(X_S^I × N_I^+, N^I × N_I^+)`. -/
abbrev rigidN (S : Finset (Fin n)) :=
  higherAction (K := NPlus n I) (rigidFam n I S).piα (continuous_piAction _ _)

/-- `E_I^S(GL) = B(X_S^I × GL_I^+, GL^I × GL_I^+)`. -/
abbrev rigidGL (S : Finset (Fin n)) :=
  higherAction (K := GLPlus n I) (rigidFam n I S).piβ (continuous_piAction _ _)

theorem rigid_equiv (S : Finset (Fin n)) (p : (∀ t, (rigidFam n I S).X t) × NPlus n I)
    (g : (∀ t, (rigidFam n I S).H t) × NPlus n I) :
    Prod.map id (plusIncl n I) ((rigidN n I S).act p g) =
      (rigidGL n I S).act (Prod.map id (plusIncl n I) p)
        (((rigidFam n I S).piHom.prodMap (plusIncl n I)) g) :=
  Prod.ext ((rigidFam n I S).piCompat p.1 g.1) (map_mul (plusIncl n I) _ _)

/-- **The comparison of rigid sections** `E_I^S(N) ⟶ E_I^S(GL)`, induced by the inclusions
`N_i ⊂ GL_i` (on `G^I` and `G_I^+`) and the identity of `X_S^I`. -/
abbrev rigidMap (S : Finset (Fin n)) :
    (rigidN n I S).actionCat.singNerve ⟶ (rigidGL n I S).actionCat.singNerve :=
  actMap (rigidN n I S) (rigidGL n I S) (Prod.map id (plusIncl n I))
    (continuous_id.prodMap (continuous_plusIncl n I))
    ((rigidFam n I S).piHom.prodMap (plusIncl n I))
    ((rigidFam n I S).continuous_piHom.prodMap (continuous_plusIncl n I)) (rigid_equiv n I S)

theorem rigid_square (S : Finset (Fin n)) :
    higherIncl (K := NPlus n I) (rigidFam n I S).piα (continuous_piAction _ _) ≫ rigidMap n I S =
      (rigidFam n I S).piMap ≫
        higherIncl (K := GLPlus n I) (rigidFam n I S).piβ (continuous_piAction _ _) :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext rfl (map_one (plusIncl n I)))
    (fun _ _ _ => funext fun _ => Prod.ext rfl (map_one (plusIncl n I)))

/-- **The rational comparison of rigid sections**: for every `n`, `I` and `S`, and every degree,
`E_I^S(N) ⟶ E_I^S(GL)` is an isomorphism on rational homology. -/
theorem isIso_rigidMap (S : Finset (Fin n)) (N : ℕ) :
    IsIso (SSet.homologyMap (rigidMap n I S) ratCoeff N) := by
  have h1 := isIso_homologyMap_higherIncl (K := NPlus n I) (rigidFam n I S).piα
    (continuous_piAction _ _) N
  have h2 := isIso_homologyMap_higherIncl (K := GLPlus n I) (rigidFam n I S).piβ
    (continuous_piAction _ _) N
  have h3 := isIso_rigidFam_piMap n I S N
  have e := congrArg (fun f => SSet.homologyMap f ratCoeff N) (rigid_square n I S)
  simp only [SSet.homologyMap_comp] at e
  have : IsIso (SSet.homologyMap (higherIncl (K := NPlus n I) (rigidFam n I S).piα
      (continuous_piAction _ _)) ratCoeff N ≫ SSet.homologyMap (rigidMap n I S) ratCoeff N) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (higherIncl (K := NPlus n I)
    (rigidFam n I S).piα (continuous_piAction _ _)) ratCoeff N) _

end StableAdams.ConnectiveComplexKTheory
