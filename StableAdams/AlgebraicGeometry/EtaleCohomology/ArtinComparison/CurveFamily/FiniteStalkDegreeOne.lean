module

public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberExtension
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.FiniteH1
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.Transport
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberDiscWindow
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite `H¹` of a reduced curve, and restriction onto a retract

* **`curve_H1_finite_self`**: for a finite coefficient field, `H¹` of a reduced curve finite over
  `ℂ[x₀]` is finite (`finite_H1_curve`, in the given coordinate: `exists_covering_coord_one`);
* **`restrict_surj_of_retract_univ`**: restriction onto a retract of the whole space is onto.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **A reduced curve finite over a line has finite `H¹`** (finite coefficients). -/
theorem curve_H1_finite_self (k : Type) [Field k] [Finite k] {S : Type} [CommRing S] [Algebra ℂ S] [IsReduced S]
    (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] S) (hg : (g : MvPolynomial (Fin 1) ℂ →+* S).Finite) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (AffPt S))) (0 + 1)) := by
  obtain ⟨H, hH, hcov⟩ := exists_covering_coord_one g hg
  have : Algebra.FiniteType ℂ S := finiteType_of_finite hg
  have : T2Space (AffPt S) := AffPt.isEmbedding_eval.t2Space
  have : StronglyLocallyContractibleSpace (AffPt S) := StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt S
  let c : AffPt S → ℂ := fun χ => χ (g (X 0))
  have hc : Continuous c := AffPt.continuous_apply _
  let e1 := Homeomorph.funUnique (Fin 1) ℂ
  have hce : c = e1 ∘ coordMap g := rfl
  have hprop : IsProperMap c := by rw [hce]; exact e1.isProperMap.comp (isProperMap_coordMap hg)
  have hcovc : IsCoveringMapOn c (Punct (rootPts H)) := by
    have h := hcov.homeomorph_comp e1
    have hs : Punct (rootPts H) ⊆ e1.symm ⁻¹' {z | MvPolynomial.eval z H ≠ 0} := fun w hw =>
      mem_O_of H hH ⟨w, hw⟩
    rw [hce]; exact h.mono hs
  have hfib : ∀ w : ℂ, (c ⁻¹' {w}).Finite := fun w =>
    (finite_fibre_coordMap hg (fun _ => w)).subset fun χ hχ => by
      show coordMap g χ = fun _ => w
      rw [fin1_eq (coordMap g χ)]; funext i; exact hχ
  exact finite_H1_curve (k := k) c hc hprop (rootPts H) (rootPts_injective H) hcovc hfib

/-- **Restriction onto a retract of the whole space is onto.** -/
theorem restrict_surj_of_retract_univ (k : Type) [Field k] {E : TopCat.{0}} {Z : Set E}
    (hR : HasRetract Z Set.univ) (m : ℕ) :
    Function.Surjective (ConstCoh.Hmap k (TopCat.toSSet.map (inclU Z)) m) := by
  obtain ⟨_, r, hr⟩ := hR
  let ρ : E ⟶ TopCat.of Z := TopCat.ofHom ⟨fun x => r ⟨x, Set.mem_univ x⟩, by fun_prop⟩
  have hid : inclU Z ≫ ρ = 𝟙 _ := by
    ext z
    exact congrArg Subtype.val (hr z)
  intro e
  refine ⟨ConstCoh.Hmap k (TopCat.toSSet.map ρ) m e, ?_⟩
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
  rfl

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
