module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Additivity
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.FiniteCircle
public import StableAdams.RingTheory.AdicCompletion.DerivedComplete
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.Completion.ModP.TotTower.DerivedComplete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy groups of the `𝔽_p`-completion of `K(ℤ, 1)` are derived `p`-complete

For a prime `p`, `F = Tot ∘ C^•_{A_{𝔽_p}}` (`AffineProducts.affineCompletion (Fp p)`, which is
`Totalization.completionFunctor p`), and the simplicial `ℤ`-module model `KZq = BarR (ULift ℤ)` of
`K(ℤ, 1)` with underlying simplicial set `UK`:

* `isWeakEquivalence_completion_circ`: `F` of the inclusion of the finite circle `circ ⟶ UK` is
  a weak equivalence (it is an `𝔽_p`-homology isomorphism, `Circle.isIso_homologyMap_circ`);
* `MZ p j = π_{j+1}(F UK)` at the unit image of `0`, a commutative group
  (`mul_comm_π_completion`);
* **`isDC_MZ`**: `MZ p j` is derived `p`-complete (through the circle, which is degreewise
  finite, `isDC_π_tot_of_finite`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.ModP.Circle

variable (p : ℕ) [Fact p.Prime]

/-- The completion functor `F = Tot ∘ C^•_{A_{𝔽_p}}`. -/
abbrev Cp : SSet.{u} ⥤ SSet.{u} := affineCompletion (Fp.{u} p)

lemma Cp_eq : Cp.{u} p = completionFunctor p := rfl

omit [Fact p.Prime] in
lemma kanUK : KanComplex ((Cp.{u} p).obj UK.{u}) := kan_C_U (Fp.{u} p) KZq.{u}

/-- The base vertex of `F UK`. -/
abbrev vK : ((Cp.{u} p).obj UK.{u}) _⦋0⦌ := vZ (Fp.{u} p) KZq.{u}

/-- **`π_{j+1}(F UK)`.** -/
abbrev MZ (j : ℕ) : Type u :=
  letI := kanUK.{u} p
  KanCx.π ((Cp.{u} p).obj UK.{u}) (j + 1) (vK.{u} p)

instance commGroupMZ (j : ℕ) : CommGroup (MZ.{u} p j) :=
  letI := kanUK.{u} p
  { (inferInstance : Group (MZ.{u} p j)) with
    mul_comm := mul_comm_π_completion (Fp.{u} p) KZq.{u} j }

/-- The vertex of the circle. -/
abbrev c0 : (circ.{u} : SSet.{u}) _⦋0⦌ := (circ.{u} : SSet.{u}).δ 0 sigC

instance finite_circ_obj (m : ℕ) : Finite ((circ.{u} : SSet.{u}) _⦋m⦌) := inferInstance

/-- **`F` of the circle inclusion is a weak equivalence.** -/
theorem isWeakEquivalence_completion_circ :
    SSetW.IsWeakEquivalence ((Cp.{u} p).map circ.{u}.ι) :=
  StableAdams.ArithmeticFractureSquare.BKModP.tot_resolutionMap_isWeakEquivalence_of_homology (Fp.{u} p) circ.{u}.ι c0
    fun n => isIso_homologyMap_circ (Fp.{u} p) n

omit [Fact p.Prime] in
lemma circ_map_vertex :
    ((Cp.{u} p).map circ.{u}.ι).app _ ((unitAff (Fp.{u} p) _).app _ c0) = vK.{u} p := by
  rw [completion_map_vertex]
  exact congrArg _ (uk_zero_eq _)

/-- **`π_{j+1}(F UK)` is derived `p`-complete.** -/
theorem isDC_MZ (j : ℕ) : DC.IsDC p (Additive (MZ.{u} p j)) := by
  let _ := kanUK.{u} p
  let _ : KanComplex ((Cp.{u} p).obj (circ.{u} : SSet.{u})) :=
    kanComplex_affineCompletion (Fp.{u} p) _ c0
  let _ : KanComplex (Tot.obj (MonadResolution.resolution (Affine.simplicialMonad (Fp.{u} p))
    (circ.{u} : SSet.{u}))) := kanComplex_affineCompletion (Fp.{u} p) _ c0
  let _ : KanComplex (Tot.obj (MonadResolution.resolution (Affine.simplicialMonad (Fp.{u} p))
    UK.{u})) := kanUK.{u} p
  let x := (unitAff (Fp.{u} p) (circ.{u} : SSet.{u})).app _ c0
  have hb := bijective_mapπ_of_eq _ x (j + 1) (bijective_mapπ_of_isWeakEquivalence
    ((Cp.{u} p).map circ.{u}.ι) (isWeakEquivalence_completion_circ p) x j) _ (circ_map_vertex p)
  let e : KanCx.π (Tot.obj (MonadResolution.resolution (Affine.simplicialMonad (Fp.{u} p))
      (circ.{u} : SSet.{u}))) (j + 1) x ≃* MZ.{u} p j :=
    MulEquiv.ofBijective (KanCx.mapπHom _ (circ_map_vertex p)) hb
  exact isDC_π_tot_of_finite p (circ.{u} : SSet.{u}) c0 j x e.symm

end StableAdams.ArithmeticFractureSquare.ModP
