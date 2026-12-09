module

public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelGeneralLinear
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.MayerVietorisDimension
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.RationalCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded sphere `𝕊^i` and its factor comparisons

`SphT i` is the space `𝕊^i` of the general-linear and normalizer Gamma-spaces: the one-point
compactification `CS (Fin i)` of `ℂ^i` for `i > 0`, and a singleton for `i = 0` (the convention of
`general-linear-gamma-spaces`).  `GL_i` and `N_i` act on it on the right (`sphGL`, `sphN`) with the
basepoint `∞` fixed.  For a factor of a rigid section the space is either all of `𝕊^i` or the
basepoint; in both cases the inclusion-induced map `B(N_i, V) ⟶ B(GL_i, V)` is a rational homology
isomorphism (`isIso_sphFactor`): for `V = 𝕊^i` this is the Borel comparison `isIso_borelMapGL`,
for `V = {∞}` it is the base comparison `isIso_homology_normalizerBarMap`.
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.SectionedFibrationClassification OnePoint StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory

/-- The graded sphere: `𝕊^0 = *` and `𝕊^{k+1} = (ℂ^{k+1})⁺`. -/
def SphT : ℕ → Type
  | 0 => PUnit.{1}
  | k + 1 => CS (Fin (k + 1))

instance instTopSphT : ∀ i, TopologicalSpace (SphT i)
  | 0 => inferInstanceAs (TopologicalSpace PUnit.{1})
  | k + 1 => inferInstanceAs (TopologicalSpace (CS (Fin (k + 1))))

instance instMetSphT : ∀ i, TopologicalSpace.MetrizableSpace (SphT i)
  | 0 => inferInstanceAs (TopologicalSpace.MetrizableSpace PUnit.{1})
  | k + 1 => inferInstanceAs (TopologicalSpace.MetrizableSpace (CS (Fin (k + 1))))

/-- The basepoint `∞` of `𝕊^i`. -/
def sphBase : ∀ i, SphT i
  | 0 => PUnit.unit
  | k + 1 => (∞ : CS (Fin (k + 1)))

/-- The action of `GL_i` on `𝕊^i`, `x · a = a⁻¹ x`. -/
def sphGL : ∀ i, ContRightAction (SphT i) (MatrixUnits i)
  | 0 => pointAction (MatrixUnits 0)
  | k + 1 => csGL (k + 1)

/-- The action of `N_i` on `𝕊^i`, restricted from `GL_i`. -/
def sphN : ∀ i, ContRightAction (SphT i) (monomial (Fin i))
  | 0 => pointAction (monomial (Fin 0))
  | k + 1 => csNGL (k + 1)

theorem continuous_sphGL : ∀ i, Continuous fun p : SphT i × MatrixUnits i => (sphGL i).act p.1 p.2
  | 0 => continuous_const
  | k + 1 => continuous_csAct _ continuous_id

theorem continuous_sphN :
    ∀ i, Continuous fun p : SphT i × monomial (Fin i) => (sphN i).act p.1 p.2
  | 0 => continuous_const
  | k + 1 => continuous_csAct _ continuous_subtype_val

theorem sphN_compat : ∀ i (x : SphT i) (h : monomial (Fin i)),
    (sphN i).act x h = (sphGL i).act x ((monomial (Fin i)).subtype h)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem sphGL_base : ∀ i (g : MatrixUnits i), (sphGL i).act (sphBase i) g = sphBase i
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem sphN_base : ∀ i (g : monomial (Fin i)), (sphN i).act (sphBase i) g = sphBase i
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-! ### Factors: all of `𝕊^i` or the basepoint -/

/-- A factor set: all of `𝕊^i` (`b = true`) or the basepoint (`b = false`). -/
def sphSet (i : ℕ) (b : Bool) : Set (SphT i) := if b then Set.univ else {sphBase i}

theorem sphBase_mem (i : ℕ) (b : Bool) : sphBase i ∈ sphSet i b := by
  cases b
  · exact Set.mem_singleton _
  · exact Set.mem_univ _

theorem isInvariant_sphSetGL (i : ℕ) (b : Bool) : IsInvariant (sphGL i) (sphSet i b) := by
  cases b
  · intro x g hx
    have hx' : x = sphBase i := hx
    change (sphGL i).act x g = sphBase i
    rw [hx', sphGL_base]
  · exact fun _ _ _ => Set.mem_univ _

theorem isInvariant_sphSetN (i : ℕ) (b : Bool) : IsInvariant (sphN i) (sphSet i b) := by
  cases b
  · intro x g hx
    have hx' : x = sphBase i := hx
    change (sphN i).act x g = sphBase i
    rw [hx', sphN_base]
  · exact fun _ _ _ => Set.mem_univ _

/-- `GL_i` on a factor set. -/
abbrev fGL (i : ℕ) (b : Bool) : ContRightAction (sphSet i b) (MatrixUnits i) :=
  restrAction (sphGL i) (continuous_sphGL i) _ (isInvariant_sphSetGL i b)

/-- `N_i` on a factor set. -/
abbrev fN (i : ℕ) (b : Bool) : ContRightAction (sphSet i b) (monomial (Fin i)) :=
  restrAction (sphN i) (continuous_sphN i) _ (isInvariant_sphSetN i b)

theorem continuous_fGL (i : ℕ) (b : Bool) :
    Continuous fun p : sphSet i b × MatrixUnits i => (fGL i b).act p.1 p.2 :=
  continuous_restrAct _ (continuous_sphGL i) _ (isInvariant_sphSetGL i b)

theorem continuous_fN (i : ℕ) (b : Bool) :
    Continuous fun p : sphSet i b × monomial (Fin i) => (fN i b).act p.1 p.2 :=
  continuous_restrAct _ (continuous_sphN i) _ (isInvariant_sphSetN i b)

theorem fN_compat (i : ℕ) (b : Bool) (x : sphSet i b) (h : monomial (Fin i)) :
    (fN i b).act x h = (fGL i b).act x ((monomial (Fin i)).subtype h) :=
  Subtype.ext (sphN_compat i x.1 h)

/-- The factor comparison `B(N_i, V) ⟶ B(GL_i, V)`. -/
abbrev sphFactorMap (i : ℕ) (b : Bool) :
    (fN i b).actionCat.singNerve ⟶ (fGL i b).actionCat.singNerve :=
  actMap (fN i b) (fGL i b) id continuous_id (monomial (Fin i)).subtype continuous_subtype_val
    (fN_compat i b)

/-- The full-sphere Borel comparison in the `SphT` model. -/
abbrev sphBorelMap (i : ℕ) : (sphN i).actionCat.singNerve ⟶ (sphGL i).actionCat.singNerve :=
  actMap (sphN i) (sphGL i) id continuous_id (monomial (Fin i)).subtype continuous_subtype_val
    (sphN_compat i)

theorem isIso_sphBorelMap : ∀ i N, IsIso (SSet.homologyMap (sphBorelMap i) ratCoeff N)
  | 0, N => isIso_homologyMap_actMap_of_group_homotopyEquiv _ _ _ _ _
      (topSubgroupHomeomorph _ monomial_eq_top_of_subsingleton).toHomotopyEquiv (fun _ => rfl) N
  | k + 1, N => isIso_borelMapGL (k + 1) N

/-- The inclusion of all of `𝕊^i` as a factor set is an isomorphism of actions. -/
theorem isIso_univIncl {i : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SequentialSpace G] [T2Space G] (α : ContRightAction (SphT i) G)
    (hα : Continuous fun p : SphT i × G => α.act p.1 p.2) (hV : IsInvariant α (sphSet i true)) :
    IsIso (inclBar α hα (sphSet i true) hV) := by
  have h := isIso_actMap (restrAction α hα (sphSet i true) hV) α
    ((Homeomorph.Set.univ (SphT i))) (MulEquiv.refl G) continuous_id continuous_id
    (fun _ _ => rfl)
  exact h

/-- The basepoint factor set collapses to the point. -/
theorem isIso_baseToPoint {i : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SequentialSpace G] [T2Space G] (α : ContRightAction (SphT i) G)
    (hα : Continuous fun p : SphT i × G => α.act p.1 p.2) (hV : IsInvariant α (sphSet i false)) :
    IsIso (toPointMap (restrAction α hα (sphSet i false) hV)) := by
  have : Unique (sphSet i false) := Set.uniqueSingleton (sphBase i)
  have h := isIso_actMap (restrAction α hα (sphSet i false) hV) (pointAction G)
    (Homeomorph.homeomorphOfUnique (sphSet i false) PUnit.{1}) (MulEquiv.refl G) continuous_id
    continuous_id (fun _ _ => Subsingleton.elim _ _)
  have e : toPointMap (restrAction α hα (sphSet i false) hV) =
      actMap (restrAction α hα (sphSet i false) hV) (pointAction G)
        (Homeomorph.homeomorphOfUnique (sphSet i false) PUnit.{1})
        (Homeomorph.homeomorphOfUnique (sphSet i false) PUnit.{1}).continuous
        (MulEquiv.refl G).toMonoidHom continuous_id (fun _ _ => Subsingleton.elim _ _) :=
    actBar_ext _ _ (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => rfl)
  rw [e]
  exact h

/-- **The factor comparison**: for the full sphere and for the basepoint, rationally. -/
theorem isIso_sphFactor (i : ℕ) (b : Bool) (N : ℕ) :
    IsIso (SSet.homologyMap (sphFactorMap i b) ratCoeff N) := by
  cases b
  · -- the basepoint: the base comparison `B N_i → B GL_i`
    have h1 := isIso_baseToPoint (sphGL i) (continuous_sphGL i) (isInvariant_sphSetGL i false)
    have h2 := isIso_baseToPoint (sphN i) (continuous_sphN i) (isInvariant_sphSetN i false)
    have h3 : IsIso (SSet.homologyMap (actMap (pointAction (monomial (Fin i)))
        (pointAction (MatrixUnits i)) id continuous_id (monomial (Fin i)).subtype
        continuous_subtype_val (fun _ _ => rfl)) ratCoeff N) := by
      rw [pointActMap_eq (G := monomial (Fin i)) (H := MatrixUnits i) (monomial (Fin i)).subtype
        continuous_subtype_val]
      exact isIso_homology_normalizerBarMap i N
    refine isIso_of_comp_iso (sphFactorMap i false) (toPointMap (fGL i false))
      (toPointMap (fN i false)) (actMap (pointAction (monomial (Fin i)))
        (pointAction (MatrixUnits i)) id continuous_id (monomial (Fin i)).subtype
        continuous_subtype_val (fun _ _ => rfl)) ?_ N
    exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · -- the full sphere: the Borel comparison
    have h1 := isIso_univIncl (sphGL i) (continuous_sphGL i) (isInvariant_sphSetGL i true)
    have h2 := isIso_univIncl (sphN i) (continuous_sphN i) (isInvariant_sphSetN i true)
    have h3 := isIso_sphBorelMap i N
    refine isIso_of_comp_iso (sphFactorMap i true)
      (inclBar (sphGL i) (continuous_sphGL i) _ (isInvariant_sphSetGL i true))
      (inclBar (sphN i) (continuous_sphN i) _ (isInvariant_sphSetN i true)) (sphBorelMap i) ?_ N
    exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end StableAdams.ConnectiveComplexKTheory
