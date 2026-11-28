module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentIndex
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentIndexConvexNeighborhood
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.Density
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A representative-independent spectral K₀ index of invertible matrix loops

Every invertible matrix loop has a finite Laurent representative in an open
convex unit neighborhood. Any two such presentations give the same corrected
genuine finite spectral K₀ class: a third Laurent representative in the
intersection compares them inside each convex neighborhood. This defines an
index of arbitrary invertible continuous matrix loops over a compact base.
It does not establish either Bott inverse law.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentLoopIndexMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- A finite Laurent representative inside an open convex neighborhood of
an invertible matrix loop, all of whose members are units. -/
structure MatrixLaurentIndexPresentation
    (F : C(X × Circle, Matrix ι ι ℂ)) where
  U : Set C(X × Circle, Matrix ι ι ℂ)
  openU : IsOpen U
  convexU : Convex ℝ U
  F_mem : F ∈ U
  unitU : ∀ G ∈ U, IsUnit G
  a : ℤ →₀ C(X, Matrix ι ι ℂ)
  a_mem : matrixLaurentEval X a ∈ U

/-- The corrected genuine spectral class of a presentation. -/
def MatrixLaurentIndexPresentation.value
    {F : C(X × Circle, Matrix ι ι ℂ)}
    (P : MatrixLaurentIndexPresentation X F) : KZeroSpace X :=
  matrixLaurentSpectralIndex X P.a
    (matrixLaurentEval_unit_of_mem X P.U P.unitU P.a P.a_mem)

variable [T35Space X] [CompactSpace X]

/-- Every pointwise invertible continuous matrix loop has a finite Laurent
spectral-index presentation. -/
theorem exists_matrixLaurentIndexPresentation
    (F : C(X × Circle, Matrix ι ι ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    Nonempty (MatrixLaurentIndexPresentation X F) := by
  obtain ⟨U, hUopen, hUconv, hFU, hUunit⟩ :=
    exists_matrixLoop_convex_unit_neighborhood X F hF
  obtain ⟨a, ha⟩ := exists_matrixLaurentEval_mem_open X F U hUopen hFU
  exact ⟨{
    U := U
    openU := hUopen
    convexU := hUconv
    F_mem := hFU
    unitU := hUunit
    a := a
    a_mem := ha
  }⟩

/-- The genuine corrected spectral class is independent of the chosen open
convex unit neighborhood and the Laurent representative in it. -/
theorem MatrixLaurentIndexPresentation.value_eq
    {F : C(X × Circle, Matrix ι ι ℂ)}
    (P Q : MatrixLaurentIndexPresentation X F) :
    P.value = Q.value := by
  let W := P.U ∩ Q.U
  have hWopen : IsOpen W := P.openU.inter Q.openU
  have hFW : F ∈ W := ⟨P.F_mem, Q.F_mem⟩
  obtain ⟨c, hcW⟩ := exists_matrixLaurentEval_mem_open X F W hWopen hFW
  have hcP : matrixLaurentEval X c ∈ P.U := hcW.1
  have hcQ : matrixLaurentEval X c ∈ Q.U := hcW.2
  have hP := matrixLaurentSpectralIndex_eq_of_mem_convex_unit
    X P.U P.convexU P.unitU P.a c P.a_mem hcP
  have hQ := matrixLaurentSpectralIndex_eq_of_mem_convex_unit
    X Q.U Q.convexU Q.unitU Q.a c Q.a_mem hcQ
  exact hP.trans hQ.symm

/-- The representative-independent genuine finite spectral K₀ index of
an arbitrary pointwise invertible continuous matrix loop. -/
def matrixLoopSpectralIndex
    (F : C(X × Circle, Matrix ι ι ℂ))
    (hF : ∀ p, IsUnit (F p)) : KZeroSpace X :=
  (Classical.choice (exists_matrixLaurentIndexPresentation X F hF)).value

/-- Every presentation computes the canonical matrix-loop spectral index. -/
theorem matrixLoopSpectralIndex_eq_presentation
    (F : C(X × Circle, Matrix ι ι ℂ))
    (hF : ∀ p, IsUnit (F p))
    (P : MatrixLaurentIndexPresentation X F) :
    matrixLoopSpectralIndex X F hF = P.value :=
  MatrixLaurentIndexPresentation.value_eq X
    (Classical.choice (exists_matrixLaurentIndexPresentation X F hF)) P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
