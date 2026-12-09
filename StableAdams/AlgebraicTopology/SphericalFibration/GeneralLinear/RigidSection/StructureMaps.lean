module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid structure maps of the general-linear Gamma-space

The rigid structure maps of the general-linear Gamma-space, in the action-bar model, are induced
by equivariant maps:

* the rigid inclusion `E_I^R ⟶ E_I^S` (`R ⊆ S`), inserting basepoints (`rigidInclGL`), the
  identity on groups;
* the rigid retraction `E_I^S ⟶ E_I^R`, resetting the coordinates outside `R` to the basepoint
  (`rigidRetrGL`), the identity on groups;
* the projection `d_s : E_I^S(𝐧) ⟶ E_{i_s}(𝟏)` to the `s`-th singleton coordinate
  (`rigidProjGL`), on groups the projection `G_I → G_{i_s}` (and `G_I^+ → G_{(i_s)}^+ = 1`).
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory

variable (n : ℕ) (I : Fin n → ℕ)

/-! ### Factor maps -/

theorem sphSet_true (i : ℕ) (x : SphT i) : x ∈ sphSet i true := Set.mem_univ x

/-- Insertion of a factor set into a larger one. -/
def sphIncl {i : ℕ} {b b' : Bool} (h : b = true → b' = true) (x : sphSet i b) : sphSet i b' :=
  ⟨x.1, by
    cases b'
    · cases b
      · exact x.2
      · exact absurd (h rfl) (by simp)
    · exact sphSet_true i _⟩

theorem continuous_sphIncl {i : ℕ} {b b' : Bool} (h : b = true → b' = true) :
    Continuous (sphIncl (i := i) h) :=
  continuous_subtype_val.subtype_mk _

/-- Reset to the basepoint unless `b'`. -/
def sphRetr {i : ℕ} {b : Bool} (b' : Bool) (x : sphSet i b) : sphSet i b' :=
  ⟨if b' then x.1 else sphBase i, by cases b' <;> simp [sphSet]⟩

theorem continuous_sphRetr {i : ℕ} {b : Bool} (b' : Bool) :
    Continuous (sphRetr (i := i) (b := b) b') := by
  cases b'
  · exact continuous_const.subtype_mk _
  · exact continuous_subtype_val.subtype_mk _

theorem sphRetr_GL {i : ℕ} {b : Bool} (b' : Bool) (x : sphSet i b) (g : MatrixUnits i) :
    sphRetr b' ((fGL i b).act x g) = (fGL i b').act (sphRetr b' x) g := by
  apply Subtype.ext
  cases b'
  · exact (sphGL_base i g).symm
  · rfl

/-! ### Rigid inclusions -/

variable {n I}

theorem decide_mono {R S : Finset (Fin n)} (hRS : R ⊆ S) (t : Fin n) :
    decide (t ∈ R) = true → decide (t ∈ S) = true := fun h =>
  decide_eq_true (hRS (of_decide_eq_true h))

/-- The space map of the rigid inclusion. -/
def rigidInclX {R S : Finset (Fin n)} (hRS : R ⊆ S) (x : ∀ t, (rigidFam n I R).X t) :
    ∀ t, (rigidFam n I S).X t :=
  fun t => sphIncl (decide_mono hRS t) (x t)

theorem continuous_rigidInclX {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    Continuous (rigidInclX (I := I) hRS) :=
  continuous_pi fun t => (continuous_sphIncl _).comp (continuous_apply t)

/-- **The rigid inclusion** `E_I^R(GL) ⟶ E_I^S(GL)`. -/
abbrev rigidInclGL {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    (rigidGL n I R).actionCat.singNerve ⟶ (rigidGL n I S).actionCat.singNerve :=
  actMap (rigidGL n I R) (rigidGL n I S) (Prod.map (rigidInclX hRS) id)
    ((continuous_rigidInclX hRS).prodMap continuous_id) (MonoidHom.id _) continuous_id
    (fun _ _ => rfl)

/-! ### Rigid retractions -/

/-- The space map of the rigid retraction: reset the coordinates outside `R`. -/
def rigidRetrX (S R : Finset (Fin n)) (x : ∀ t, (rigidFam n I S).X t) :
    ∀ t, (rigidFam n I R).X t :=
  fun t => sphRetr (decide (t ∈ R)) (x t)

theorem continuous_rigidRetrX (S R : Finset (Fin n)) : Continuous (rigidRetrX (I := I) S R) :=
  continuous_pi fun t => (continuous_sphRetr _).comp (continuous_apply t)

theorem rigidRetrGL_equiv (S R : Finset (Fin n)) (p : (∀ t, (rigidFam n I S).X t) × GLPlus n I)
    (g : (∀ t, (rigidFam n I S).G t) × GLPlus n I) :
    Prod.map (rigidRetrX S R) id ((rigidGL n I S).act p g) =
      (rigidGL n I R).act (Prod.map (rigidRetrX S R) id p) (MonoidHom.id _ g) :=
  Prod.ext (funext fun t => sphRetr_GL _ (p.1 t) (g.1 t)) rfl

/-- **The rigid retraction** `E_I^S(GL) ⟶ E_I^R(GL)`. -/
abbrev rigidRetrGL (S R : Finset (Fin n)) :
    (rigidGL n I S).actionCat.singNerve ⟶ (rigidGL n I R).actionCat.singNerve :=
  actMap (rigidGL n I S) (rigidGL n I R) (Prod.map (rigidRetrX S R) id)
    ((continuous_rigidRetrX S R).prodMap continuous_id) (MonoidHom.id _) continuous_id
    (rigidRetrGL_equiv S R)

/-! ### The singleton projections -/

instance : IsEmpty (HIdx 1) := ⟨fun T => by
  have h1 := T.2
  have h2 := Finset.card_le_univ T.1
  simp only [Fintype.card_fin] at h2
  omega⟩

/-- The singleton multi-index `(i_s)`. -/
abbrev singI (s : Fin n) : Fin 1 → ℕ := fun _ => I s

/-- The space map of `d_s`. -/
def rigidProjX (S : Finset (Fin n)) (s : Fin n) (x : ∀ t, (rigidFam n I S).X t) :
    ∀ t, (rigidFam 1 (singI (I := I) s) Finset.univ).X t :=
  fun t => ⟨(x s).1, by
    change _ ∈ sphSet _ (decide (t ∈ (Finset.univ : Finset (Fin 1))))
    rw [decide_eq_true (Finset.mem_univ t)]
    exact Set.mem_univ _⟩

theorem continuous_rigidProjX (S : Finset (Fin n)) (s : Fin n) :
    Continuous (rigidProjX (I := I) S s) :=
  continuous_pi fun _ => (continuous_subtype_val.comp (continuous_apply s)).subtype_mk _

/-- The group map of `d_s`, on `GL`. -/
def rigidProjHomGL (s : Fin n) :
    (∀ t, (rigidFam n I ∅).G t) × GLPlus n I →* (∀ t, (rigidFam 1 (singI (I := I) s) ∅).G t) ×
      GLPlus 1 (singI (I := I) s) :=
  (MonoidHom.pi fun _ => Pi.evalMonoidHom (fun t => (rigidFam n I ∅).G t) s).prodMap 1

theorem continuous_rigidProjHomGL (s : Fin n) : Continuous (rigidProjHomGL (I := I) s) :=
  (continuous_pi fun _ => continuous_apply s).prodMap continuous_const

/-- **The projection** `d_s : E_I^S(𝐧)(GL) ⟶ E_{i_s}(𝟏)(GL)`. -/
abbrev rigidProjGL (S : Finset (Fin n)) (s : Fin n) :
    (rigidGL n I S).actionCat.singNerve ⟶
      (rigidGL 1 (singI (I := I) s) Finset.univ).actionCat.singNerve :=
  actMap (rigidGL n I S) (rigidGL 1 (singI s) Finset.univ) (Prod.map (rigidProjX S s) (fun _ => 1))
    ((continuous_rigidProjX S s).prodMap continuous_const) (rigidProjHomGL s)
    (continuous_rigidProjHomGL s)
    (fun _ _ => Prod.ext (funext fun _ => Subtype.ext rfl) (Subsingleton.elim _ _))

end StableAdams.ConnectiveComplexKTheory
