module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.DeformationRetract
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.TrivializationCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclic open neighbourhoods of points

Every point `χ` of the actual point space `AffPt A` of a finite-type
`ℂ`-algebra has arbitrarily small open neighbourhoods `N` with `H^{n+1}(N; k) = 0` for all `n`: the point is the closed
algebraic subset cut out by `q(xᵢ) - χ(q(xᵢ))`, and inside a ball window it has deformation-retracting open
neighbourhoods contained in any prescribed open set (`exists_defRetract_affSemi`), which are homotopy equivalent to
the point (`retractHEquiv`). This is the uniform (class-independent) form of local acyclicity at a point.

* `pointT`, **`mem_cpxZero_pointT`**;
* **`exists_acyclic_open_nbhd`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {nq : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- Equations of the point `χ` through a presentation. -/
def pointT (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A) (χ : AffPt A) : Finset A := by
  classical exact Finset.univ.image fun i => q (X i) - algebraMap ℂ A (χ (q (X i)))

/-- **The point is the closed algebraic subset cut out by `pointT`.** -/
theorem mem_cpxZero_pointT (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) (χ x : AffPt A) :
    x ∈ cpxZero (pointT q χ) ↔ x = χ := by
  classical
  constructor
  · intro hx
    apply coordMap_injective q hq
    funext i
    have := hx _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
    exact this
  · rintro rfl a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- **Arbitrarily small acyclic open neighbourhoods of points.** -/
theorem exists_acyclic_open_nbhd (k : Type) [Field k] [Algebra.FiniteType ℂ A] (χ : AffPt A) (O : Set (AffPt A))
    (hO : IsOpen O) (hχO : χ ∈ O) :
    ∃ N : Set (AffPt A), IsOpen N ∧ χ ∈ N ∧ N ⊆ O ∧
      ∀ (n : ℕ) (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1)), c = 0 := by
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
  refine ⟨N, hU.inter (isOpen_affBall q χ _), (hNKeq _).1 hχNK, fun x hx => ?_, fun n c => ?_⟩
  · exact (hNO ((hNKeq ⟨x, hBK hx.2⟩).2 hx)).1
  · -- `N ≃ₜ NK`, and `NK` is homotopy equivalent to the point
    let e : N ≃ₜ NK :=
      { toFun := fun x => ⟨⟨x.1, hBK x.2.2⟩, (hNKeq _).2 x.2⟩
        invFun := fun y => ⟨y.1.1, (hNKeq _).1 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    suffices h : ∀ c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of NK)) (n + 1), c' = 0 by
      exact constCoh_eq_zero_of_homeo k e (n + 1) h c
    intro c'
    obtain ⟨hZN', r, hr, ⟨H⟩⟩ := hR
    have hw : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (inclAN hZN').hom :=
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (retractHEquiv hZN' r hr H)
    have hinj := (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ (AnalyticMiddle.sing_weq _ hw) (n + 1)).1
    apply hinj
    rw [map_zero]
    -- the point has no positive-degree cohomology
    let Zp := {x : TopCat.of K | x.1 ∈ cpxZero (pointT q χ)}
    have hsub : Subsingleton Zp := ⟨fun a b => Subtype.ext (Subtype.ext (by
      rw [(mem_cpxZero_pointT q hq χ a.1.1).1 a.2, (mem_cpxZero_pointT q hq χ b.1.1).1 b.2]))⟩
    have hne : Nonempty Zp := ⟨⟨⟨χ, hχK⟩, (mem_cpxZero_pointT q hq χ χ).2 rfl⟩⟩
    have : ContractibleSpace (TopCat.of Zp) := by
      obtain ⟨z⟩ := hne
      exact contractibleSpace_of_contr (N := Zp) z ⟨fun _ => z, continuous_const⟩ (fun _ => rfl)
        (fun w => Subsingleton.elim _ _)
    exact H_succ_eq_zero_of_contractible k (TopCat.of Zp) _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
