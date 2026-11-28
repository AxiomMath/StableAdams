module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Topology.Connected.PathConnected
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.DeformationRetract
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.AcyclicNeighborhood
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Arbitrarily small path-connected open neighbourhoods of points

Every point `χ` of the actual point space `AffPt A` of a
finite-type `ℂ`-algebra has, inside any open set, an open neighbourhood `N` all of whose points are joined to `χ` in
`N`: the deformation-retracting neighbourhoods (`exists_defRetract_affSemi`) retract onto `{χ}`, and the
retraction homotopy is a path in `N`.

* **`exists_joined_open_nbhd`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Arbitrarily small open neighbourhoods joined to the point.** -/
theorem exists_joined_open_nbhd [Algebra.FiniteType ℂ A] (χ : AffPt A) (O : Set (AffPt A))
    (hO : IsOpen O) (hχO : χ ∈ O) :
    ∃ N : Set (AffPt A), IsOpen N ∧ χ ∈ N ∧ N ⊆ O ∧ ∀ y ∈ N, JoinedIn N χ y := by
  classical
  obtain ⟨nq, q, hq, S, lift, hS, hlift⟩ := exists_realModel (A := A)
  let Q : Finset (MvPolynomial (Fin (nq + nq)) ℝ) := {ballPoly (ptReal q χ) 1}
  have hbd : Bornology.IsBounded (semiWin (realSys S) Q) :=
    isBounded_semiWin_of_ball _ _ (ptReal q χ) 1 (Finset.mem_singleton_self _)
  let K := affSemiWin q Q
  have hKmem : ∀ x : AffPt A, x ∈ K ↔ x ∈ affWin q χ 1 := fun x => by
    simp [K, affSemiWin, affWin, Q]
  have hBK : affBall q χ (1 / 2) ⊆ K := fun x hx =>
    (hKmem x).2 (affBall_subset_affWin q χ (by norm_num) (by norm_num) hx)
  let OK : Set (TopCat.of K) := {x | x.1 ∈ O ∩ affBall q χ (1 / 2)}
  have hOK : IsOpen OK := (hO.inter (isOpen_affBall q χ _)).preimage continuous_subtype_val
  have hZO : {x : TopCat.of K | x.1 ∈ cpxZero (pointT q χ)} ⊆ OK := fun x hx => by
    have : x.1 = χ := (mem_cpxZero_pointT q hq χ x.1).1 hx
    show x.1 ∈ O ∩ affBall q χ (1 / 2)
    rw [this]; exact ⟨hχO, mem_affBall_center q χ (by norm_num)⟩
  obtain ⟨NK, hNK, hZN, hNO, hR⟩ := exists_defRetract_affSemi q hq S hS (pointT q χ) lift hlift Q hbd OK hOK hZO
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.1 hNK
  let N : Set (AffPt A) := U ∩ affBall q χ (1 / 2)
  have hχK : χ ∈ K := hBK (mem_affBall_center q χ (by norm_num))
  have hχNK : (⟨χ, hχK⟩ : TopCat.of K) ∈ NK := hZN ((mem_cpxZero_pointT q hq χ χ).2 rfl)
  have hNKeq : ∀ x : TopCat.of K, x ∈ NK ↔ x.1 ∈ N := fun x => by
    constructor
    · intro hx
      have hxU : x.1 ∈ U := by rw [← hUN] at hx; exact hx
      exact ⟨hxU, (hNO hx).2⟩
    · intro hx
      rw [← hUN]; exact hx.1
  refine ⟨N, hU.inter (isOpen_affBall q χ _), (hNKeq _).1 hχNK, fun x hx => ?_, fun y hy => ?_⟩
  · exact (hNO ((hNKeq ⟨x, hBK hx.2⟩).2 hx)).1
  · obtain ⟨hZN', r, -, ⟨H⟩⟩ := hR
    let y' : NK := ⟨⟨y, hBK hy.2⟩, (hNKeq _).2 hy⟩
    have hend : ((r y' : {x : TopCat.of K | x.1 ∈ cpxZero (pointT q χ)}) : TopCat.of K).1 = χ :=
      (mem_cpxZero_pointT q hq χ _).1 (r y').2
    let γ : Path y χ :=
      { toFun := fun t => (H (t, y')).1.1
        continuous_toFun := by fun_prop
        source' := by simp [y']
        target' := by
          simp only [ContinuousMap.Homotopy.apply_one, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          exact hend }
    refine JoinedIn.symm ⟨γ, fun t => ?_⟩
    exact (hNKeq _).1 (H (t, y')).2

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
