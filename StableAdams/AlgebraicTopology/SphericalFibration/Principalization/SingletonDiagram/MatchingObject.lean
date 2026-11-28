module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Actual finite matching objects (`rigid-singleton-product-relative-matching`, part 1)

For `X : Rig n ⥤ TopCat` and `S`:

* `PSub S`: the proper pointed subsets `U ⊊ S` (the matching category at `S`: inverse maps
  `S ⟶ U`, with the retractions between them).
* `MSet X S ⊆ ∏_{U ⊊ S} X U`: the compatible tuples; **`MS X S = k(MSet X S)`**, the actual finite
  limit in CGWH; `mS X S : X S → M_S X`, `x ↦ (X(S ⟶ U) x)_U`, the matching map.
* `IsReedyFibrant X`: every matching map is an ordinary Serre fibration.
* `qS E S : M_S E → K(S)` (degree `≥ 2`), the base and singleton coordinates, and
  **`qS_comp_mS`**: `r_S = q_S ∘ m_S`.
* `kBase : K(S) → B` and **`isSerreFibration_kBase`**: `K(S) → B` is Serre, lifting each coordinate
  separately against the same prescribed base map.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ}

/-- The proper pointed subsets of `S`. -/
abbrev PSub (S : Rig n) := {U : Rig n // U.carrier ⊂ S.carrier}

variable (X : Rig n ⥤ TopCat.{u})

/-- Compatible tuples over the proper subsets. -/
def MSet (S : Rig n) : Set (∀ U : PSub S, X.obj U.1) :=
  {e | ∀ (U V : PSub S) (h : V.1.carrier ⊆ U.1.carrier), X.map (RigidSubset.retr h) (e U) = e V}

/-- **The matching object** `M_S X = k(MSet X S)`. -/
abbrev MS (S : Rig n) : Type u := kify.{u} (MSet X S)

/-- The underlying tuple. -/
def mt {S : Rig n} (z : MS X S) : MSet X S := WithGeneratedByTopology.equiv z

theorem retr_comp_retr {S U V : Rig n} (h₁ : U.carrier ⊆ S.carrier) (h₂ : V.carrier ⊆ U.carrier) :
    (RigidSubset.retr h₁ : S ⟶ U) ≫ RigidSubset.retr h₂ = RigidSubset.retr (h₂.trans h₁) :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, RigidSubset.retr]
    exact Finset.inter_eq_right.2 h₂)

/-- The tuple of a point of `X S`. -/
def mSet (S : Rig n) (x : X.obj S) : MSet X S :=
  ⟨fun U => X.map (RigidSubset.retr U.2.1) x, fun U V h => by
    show X.map _ (X.map _ x) = _
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, retr_comp_retr]⟩

variable [∀ S, IsGeneratedBy tests.{u} (X.obj S)]

/-- **The matching map** `m_S : X S → M_S X`. -/
def mS (S : Rig n) : C(X.obj S, MS X S) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ mSet X S, StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
    (Continuous.subtype_mk (continuous_pi fun U => (X.map (RigidSubset.retr U.2.1)).hom.continuous) _)⟩

theorem mt_mS (S : Rig n) (x : X.obj S) (U : PSub S) :
    (mt X (mS X S x)).1 U = X.map (RigidSubset.retr U.2.1) x := rfl

/-- **Reedy fibrancy**: every matching map is an ordinary Serre fibration. -/
def IsReedyFibrant : Prop := ∀ S, IsSerreFibration (mS X S)

/-! ### The singleton coordinates of a matching tuple -/

variable {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

theorem zero_ssubset {S : Rig n} (hS : 1 ≤ RigidSubset.deg S) : (zero n).carrier ⊂ S.carrier := by
  refine ⟨zero_subset S, fun h => ?_⟩
  have : S.carrier = {0} := Finset.Subset.antisymm h (zero_subset S)
  unfold RigidSubset.deg at hS
  rw [this, Finset.erase_singleton, Finset.card_empty] at hS
  omega

theorem sing_ssubset {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) (j : Crd S) :
    (sing j.1).carrier ⊂ S.carrier := by
  refine ⟨sing_subset j, fun h => ?_⟩
  have : S.carrier = (sing j.1).carrier := Finset.Subset.antisymm h (sing_subset j)
  unfold RigidSubset.deg at hS
  rw [this] at hS
  simp only [sing, Finset.erase_insert_eq_erase] at hS
  have : (({j.1.succ} : Finset (Fin (n + 1))).erase 0).card ≤ 1 :=
    (Finset.card_erase_le).trans (by simp)
  omega

/-- The base point of a matching tuple. -/
def mBase {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) (e : MSet E S) : Bse E :=
  e.1 ⟨zero n, zero_ssubset (by omega)⟩

/-- **`q_S : M_S E → K(S)`**, the base and singleton coordinates (degree `≥ 2`). -/
def qSet {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) (e : MSet E S) : KSet E S :=
  ⟨(mBase hS e, fun j => e.1 ⟨sing j.1, sing_ssubset hS j⟩), fun j => by
    have := e.2 ⟨sing j.1, sing_ssubset hS j⟩ ⟨zero n, zero_ssubset (by omega)⟩ (zero_subset _)
    exact this⟩

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem continuous_qSet {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) : Continuous (qSet (E := E) hS) := by
  unfold qSet mBase
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_apply _).comp continuous_subtype_val).prodMk
    (continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val)

/-- `q_S` as a continuous map. -/
def qS {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) : C(MS E S, Kobj E S) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ qSet hS ∘ WithGeneratedByTopology.equiv,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      ((continuous_qSet hS).comp WithGeneratedByTopology.continuous_equiv)⟩

theorem retr_zero_eq (S : Rig n) : (RigidSubset.retr (zero_subset S) : S ⟶ zero n) = retr0 S := rfl

/-- **`r_S = q_S ∘ m_S`.** -/
theorem qS_comp_mS {S : Rig n} (hS : 2 ≤ RigidSubset.deg S) :
    (qS (E := E) hS).comp (mS E S) = rmap E S := by
  ext x
  rfl

/-! ### `K(S) → B` is Serre -/

variable (E)

/-- The base projection `K(S) → B`. -/
def kBase (S : Rig n) : C(Kobj E S, Bse E) :=
  ⟨fun z => (kt z).1.1, continuous_fst.comp (continuous_subtype_val.comp
    WithGeneratedByTopology.continuous_equiv)⟩

theorem kBase_rmap (S : Rig n) (e : E.obj S) : kBase E S (rmap E S e) = pr E S e := rfl

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
/-- **The fibred product `K(S) → B` is an ordinary Serre fibration.** -/
theorem isSerreFibration_kBase (hser : ∀ S, IsSerreFibration (pr E S)) (S : Rig n) :
    IsSerreFibration (kBase E S) := by
  intro m g H hH
  have hgen := StableAdams.ArithmeticFractureSquare.Serre.isGeneratedBy_tests_of_compact.{u} (Cube m × I)
  have hj : ∀ j : Crd S, ∃ L : C(Cube m × I, E.obj (sing j.1)),
      (∀ x, L (x, 0) = (kt (g x)).1.2 j) ∧ (pr E (sing j.1)).comp L = H := fun j =>
    hser (sing j.1) m ⟨fun x => (kt (g x)).1.2 j, ((continuous_apply j).comp (continuous_snd.comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv))).comp g.continuous⟩ H
      fun x => (hH x).trans ((kt (g x)).2 j).symm
  choose L hL0 hLp using hj
  let Lset : Cube m × I → KSet E S := fun k =>
    ⟨(H k, fun j => L j k), fun j => DFunLike.congr_fun (hLp j) k⟩
  have hc : Continuous Lset := Continuous.subtype_mk (H.continuous.prodMk
    (continuous_pi fun j => (L j).continuous)) _
  refine ⟨⟨WithGeneratedByTopology.equiv.symm ∘ Lset,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp hc⟩, fun x => ?_, ?_⟩
  · show WithGeneratedByTopology.equiv.symm (Lset (x, 0)) = g x
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (hH x) (funext fun j => hL0 j x))
  · ext k; rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
