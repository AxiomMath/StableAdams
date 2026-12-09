module

public import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.CofiberNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Skeleton steps of Mathlib CW complexes

**Transport along homeomorphisms of pairs.** For a homeomorphism `h : T ≃ₜ T'` with `h(A) ⊆ A'`
and `h⁻¹(A') ⊆ A`, the induced map of ordinary quotients `T/A ⟶ T'/A'` (`qMap`) is a
homeomorphism (**`quotHomeo`**).

**Skeleton steps.** For a Mathlib attachment of `(m+1)`-cells
`A : AttachCells (∂𝔻 (m+1) ⟶ 𝔻 (m+1)) φ`, `φ : P ⟶ Q`, `stepMaps` are its attaching maps
`∂𝔻 (m+1) → P`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open HomotopicalAlgebra

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Transport

variable {T T' : TopCat.{0}} {A : Set T} {A' : Set T'} {p : T} {p' : T'} (hp : p ∈ A) (hp' : p' ∈ A')
  (h : T ≃ₜ T') (hf : MapsTo h A A') (hf' : MapsTo h.symm A' A) (hfp : h p = p')

/-- The homeomorphism as a map of spaces. -/
abbrev hHom : T ⟶ T' := TopCat.ofHom (h : C(T, T'))

/-- The inverse as a map of spaces. -/
abbrev hInv : T' ⟶ T := TopCat.ofHom (h.symm : C(T', T))

include hf' in
/-- **The induced map of ordinary quotients is a homeomorphism.** -/
def quotHomeo : quot T A ≃ₜ quot T' A' where
  toFun := qMap (hHom h) hf
  invFun := qMap (hInv h) hf'
  left_inv x := by
    induction x using Pushout.ind with
    | hB b => exact congrArg (Pushout.inB (collapseAttach T A)) (h.symm_apply_apply b)
    | hX _ => rfl
  right_inv x := by
    induction x using Pushout.ind with
    | hB b => exact congrArg (Pushout.inB (collapseAttach T' A')) (h.apply_symm_apply b)
    | hX _ => rfl
  continuous_toFun := (qMap (hHom h) hf).hom.continuous
  continuous_invFun := (qMap (hInv h) hf').hom.continuous

end Transport

section Step

variable (m : ℕ) {P Q : TopCat.{0}} {φ : P ⟶ Q}
  (A : AttachCells.{0} (fun _ : Unit => TopCat.diskBoundaryInclusion.{0} (m + 1)) φ) (x₀ : P) (i₀ : A.ι)

/-- The attaching maps, on Mathlib's disk boundaries. -/
abbrev stepMaps : ∀ _ : A.ι, C((TopCat.diskBoundary.{0} (m + 1) : TopCat.{0}), P) :=
  catDiskMaps (fun _ : A.ι => m + 1) (attachMaps A)

theorem stepPt_mem : φ x₀ ∈ range φ := ⟨x₀, rfl⟩

end Step

end StableAdams.ConnectiveComplexKTheory.CWTransport
