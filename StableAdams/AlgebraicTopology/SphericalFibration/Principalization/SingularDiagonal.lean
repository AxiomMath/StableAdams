module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Topological
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMapWeakEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBarContraction
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular-diagonal principalization

No unit cofibration and no properness is assumed anywhere in this file.

* **Fibres** (`isWeak_diagAug_fibEv`): for `b ∈ B`, `diag Sing B(F(S), G, P_b) → Sing E(S)_b` is weak. Choose
  `p ∈ P_b` only for this proof; the square `diag Sing(orb) ≫ ev = a ≫ Sing p_S` commutes strictly
  (`singSquare`); `a` is weak by the singular contraction (`isWeak_diagAug_regAug`, transported from
  the KBar contraction); `diag Sing(orb)` is weak by diagonal invariance
  (levelwise weak orbit maps); `p_S` is a pointed homotopy equivalence; two-out-of-three.
* `isWeak_diagAug_fibAug`: the same for the strict fibre `fibZ b ≅ B(F(S), G, P_b)`.
* **`singular_rigid_bar_evaluation_equivalence`**: `diag Sing B(F(S), G, P) → Sing E(S)` is a weak equivalence
  over `Sing B`. The rows `Z_q → B` are Serre (`isSerre_row`), so the diagonal over the constant base is sharp
  (`StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows.isSharp_diagπ`), `Sing p_S` is Kan, and every vertex fibre map is the singular fibre
  evaluation; the all-vertex criterion `weak_of_vertexFibres` concludes.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.SectionedFibrationClassification
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  (H : RigidHyp Yf E) (S : Rig n) (b : Bse E)

/-- The singular fibre square `diag Sing(orb) ≫ ev = a ≫ Sing p_S`. -/
theorem singSquare (p : PFib H b) :
    (orbFun S p).singNerveMap ≫ diagAug (fibEv H S b) =
      diagAug (regAug (rightAct Yf S)) ≫ TopCat.toSSet.map (TopCat.ofHom (pS S p)) := by
  ext Δ σ
  apply ((TopCat.of (Fib E S b)).toSSetObjEquiv Δ).injective
  ext w
  rfl

theorem isWeak_singNerveMap_orbFun (p : PFib H b) :
    SSetW.IsWeakEquivalence (orbFun S p).singNerveMap := by
  rw [singNerveMap_eq_gammaDiag]
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun m => ?_
  exact isWeakEquivalence_toSSet_map _ (isWeak_orbFun_level S p m)

/-- **Singular fibre evaluation**: `diag Sing B(F(S), G, P_b) → Sing E(S)_b` is weak. -/
theorem isWeak_diagAug_fibEv : SSetW.IsWeakEquivalence (diagAug (fibEv H S b)) := by
  obtain ⟨p⟩ := (rigid_fiber_orbit_weak_equivalences H b).1
  have hp : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (pS S p) :=
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2 (pS_ptd S p).isCubicalWeakEquivalence
  have h2 : SSetW.IsWeakEquivalence ((orbFun S p).singNerveMap ≫ diagAug (fibEv H S b)) := by
    rw [singSquare]
    exact (isWeak_diagAug_regAug (rightAct Yf S)).comp
      (isWeakEquivalence_toSSet_map (TopCat.ofHom (pS S p)) hp)
  exact SSetW.IsWeakEquivalence.of_comp_right (isWeak_singNerveMap_orbFun H S b p) h2

/-- The same for the strict fibre `fibZ b`. -/
theorem isWeak_diagAug_fibAug : SSetW.IsWeakEquivalence (diagAug (fibAug (augS H S) (rhoS S) b)) := by
  let φ := (diag.mapIso (Functor.isoWhiskerRight (fibIso H S b) TopCat.toSSet)).hom
  have hsq : φ ≫ diagAug (fibAug (augS H S) (rhoS S) b) =
      diagAug (fibEv H S b) ≫ TopCat.toSSet.map (TopCat.ofHom (fibTMap S b)) := by
    ext Δ σ
    apply ((fibT (rhoS S) b).toSSetObjEquiv Δ).injective
    ext w
    rfl
  have hT : SSetW.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (fibTMap S b))) :=
    isWeakEquivalence_toSSet_map _ (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (fibTHomeo S b))
  have h2 : SSetW.IsWeakEquivalence (φ ≫ diagAug (fibAug (augS H S) (rhoS S) b)) := by
    rw [hsq]; exact (isWeak_diagAug_fibEv H S b).comp hT
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso φ) h2

attribute [local instance] KanQuillen.modelCategory

theorem weak_vfib_sing (y : (TopCat.toSSet.obj (Bse E)) _⦋0⦌) :
    SSetW.IsWeakEquivalence (vfib (diagAug (augS H S)) (diagAug_over (augS H S) (rhoS S)) y) :=
  (W_of_iso_arrow (asIso (toFibD (augS H S) (rhoS S) y _ rfl)) (asIso (toFibre (p := rhoS S) y _ rfl))
    (toFibD_vfib (augS H S) (rhoS S) y _ rfl).symm).1 (isWeak_diagAug_fibAug H S _)

/-- **Singular rigid bar evaluation.** Under the standing hypotheses `H`, **without any
unit-cofibration or bar-properness assumption**, the actual evaluation
`diag Sing B(F(S), G, P) → Sing E(S)`, `σ ↦ ev ∘ σ`, is a weak equivalence lying over `Sing B`, and on the strict
fibre over every `b ∈ B` it restricts to a weak equivalence. All `S` (including `{0}`), all zero ranks, `n = 0`
and empty or disconnected `B` are included. -/
theorem singular_rigid_bar_evaluation_equivalence :
    SSetW.IsWeakEquivalence (diagAug (augS H S)) ∧
    diagAug (augS H S) ≫ TopCat.toSSet.map (rhoS S) = diagπ (rowπ (augS H S) (rhoS S)) ∧
    ∀ b, SSetW.IsWeakEquivalence (diagAug (fibAug (augS H S) (rhoS S) b)) :=
  ⟨weak_of_vertexFibres (diagAug (augS H S)) (diagAug_over (augS H S) (rhoS S))
      (isSharp_diagπ (augS H S) (rhoS S) (isSerre_row H S))
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (isKanFibration_toSSet_map (rhoS S) (H.ser S)))
      (weak_vfib_sing H S),
    diagAug_over (augS H S) (rhoS S), isWeak_diagAug_fibAug H S⟩

end StableAdams.ConnectiveComplexKTheory.Principalization
