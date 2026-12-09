module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.ThickeningQuasiIso
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity inputs for the cone model of the quotient fibre

For a block `A` of the actual rigid bundle with a positive-rank index:

* **`simplyConnectedSpace_realSingFib`**: `|Sing ∏_t V_t|` is simply connected (the counit is a weak homotopy
  equivalence, and `∏_t V_t` is simply connected, `sc_FibX`);
* `pathConnectedSpace_fatPiece`: each fat-wedge piece `F_t` is path connected (it is homeomorphic to the fibre of
  `E_{A \ {t}}`);
* `subsingleton_π₀_singFatPiece`: hence `Sing F_t` has one component (`singularPiZeroEquiv`);
* `pieceLift`: `Sing F_t ⟶ W` (the inclusion of the piece into the strict collapse fibre);
* **`subsingleton_π₀_fibreW`**: the strict collapse fibre `W = ⋃_t Sing F_t` has one component (every piece contains
  the basepoint vertex);
* **`pathConnectedSpace_realFibreW`**: `|W|` is path connected.

These are the base and overlap inputs of the van Kampen argument on the realized cone model.
-/

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- **`|Sing ∏_t V_t|` is simply connected.** -/
theorem simplyConnectedSpace_realSingFib :
    SimplyConnectedSpace (SSet.toTop.obj (Untwist.singF (FibX n I A))) :=
  @simplyConnectedSpace_of_cubicalWeq _ _ _ _ (sc_FibX n I A) _
    (isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _
      (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit (TopCat.of (FibX n I A))))

theorem pathConnectedSpace_fatPiece (t : Fin n) : PathConnectedSpace (fatPiece I A t) := by
  have h1 : SimplyConnectedSpace (FibX n I (A \ {t})) := sc_FibX n I (A \ {t})
  have h2 : PathConnectedSpace (PieceT I A {t}) := (pieceHomeo I A {t}).symm.surjective.pathConnectedSpace
    (pieceHomeo I A {t}).symm.continuous
  rw [← isPathConnected_iff_pathConnectedSpace] at h2 ⊢
  rw [fatPiece_eq_pieceT]
  exact h2

theorem subsingleton_π₀_singFatPiece (t : Fin n) :
    Subsingleton (TopCat.toSSet.obj (TopCat.of (fatPiece I A t))).π₀ := by
  have := pathConnectedSpace_fatPiece I A t
  have : Subsingleton (ZerothHomotopy (TopCat.of (fatPiece I A t))) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  exact (StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv (TopCat.of (fatPiece I A t))).injective.subsingleton

theorem singSub_fatPiece_le_fibreW [Nonempty (PosIdx I A)] (t : PosIdx I A) :
    singSub (fatPiece I A t.1) ≤ fibreW I A := by
  rw [fibreW_eq_iSup]
  exact le_iSup (fun u : PosIdx I A => singSub (fatPiece I A u.1)) t

/-- The inclusion of the piece `Sing F_t` into the collapse fibre `W`. -/
def pieceLift [Nonempty (PosIdx I A)] (t : PosIdx I A) :
    TopCat.toSSet.obj (TopCat.of (fatPiece I A t.1)) ⟶ (fibreW I A : SSet.{0}) :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (TopCat.ofHom (subIncl (fatPiece I A t.1))))
    (singSub_fatPiece_le_fibreW I A t)

/-- The basepoint of the fibre. -/
abbrev fibBase : FibX n I A := fun t => ⟨sphBase (I t), sphBase_mem _ _⟩

theorem fibBase_mem_fatPiece (t : Fin n) : fibBase I A ∈ fatPiece I A t := rfl

/-- The basepoint vertex of `W`. -/
def wBase [Nonempty (PosIdx I A)] (t : PosIdx I A) : (fibreW I A : SSet.{0}) _⦋0⦌ :=
  (pieceLift I A t).app _ (TopCat.toSSetObj₀Equiv.symm ⟨fibBase I A, fibBase_mem_fatPiece I A t.1⟩)

theorem wBase_val [Nonempty (PosIdx I A)] (t u : PosIdx I A) : (wBase I A t).1 = (wBase I A u).1 := rfl

/-- **The strict collapse fibre has one component.** -/
theorem subsingleton_π₀_fibreW [Nonempty (PosIdx I A)] : Subsingleton (fibreW I A : SSet.{0}).π₀ := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty (PosIdx I A))
  have key : ∀ v : (fibreW I A : SSet.{0}) _⦋0⦌, SSet.π₀.mk v = SSet.π₀.mk (wBase I A t₀) := by
    intro v
    have hv : v.1 ∈ (⨆ u : PosIdx I A, singSub (fatPiece I A u.1)).obj (op ⦋0⦌) := by
      rw [← fibreW_eq_iSup]; exact v.2
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hv
    obtain ⟨t, v', hv'⟩ := hv
    have := subsingleton_π₀_singFatPiece I A t.1
    have e1 : v = (pieceLift I A t).app _ v' := Subtype.ext hv'.symm
    have e2 : wBase I A t₀ = wBase I A t := Subtype.ext rfl
    rw [e1, e2, wBase, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg _ (Subsingleton.elim _ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
  rw [key v, key w]

/-- **`|W|` is path connected.** -/
theorem pathConnectedSpace_realFibreW [Nonempty (PosIdx I A)] :
    PathConnectedSpace (SSet.toTop.obj (fibreW I A : SSet.{0})) := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty (PosIdx I A))
  have := subsingleton_π₀_fibreW I A
  exact StableAdams.ArithmeticFractureSquare.BKCompleteness.pathConnectedSpace_realization (wBase I A t₀) this

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
