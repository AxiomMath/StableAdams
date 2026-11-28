module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.FirstPage
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexTrivialization
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar

/-!
# The `E¹` page of the Serre spectral sequence

For a continuous map `p : E → B` with a lifting function `L`, put `f = Sing p`.  The `E¹`-term
`E¹_{d,q} = H_{d+q}(fil f (d+1), fil f d)` of the skeletal filtration `fil f` of `Sing E` over
`Sing B` is the direct sum, over the nondegenerate `d`-simplices
`σ` of `Sing B`, of the singular homology `H_q(F_σ)` of the fibre `F_σ = p⁻¹(σ (0))` over the
first vertex of `σ` (`e1Iso`).  It is the composite of the decomposition `filHomologyIso` of
`H_{d+q}(fil f (d+1), fil f d)` along the cells with the
isomorphisms `cellHomologyIso : H_{q+d}(Yσ, ∂Yσ) ≅ H_q(F_σ)` (`StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv`),
adjusted by the equality of degrees `d + q = q + d` (`pairHomologyCast`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section PairHomologyCast

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (A : C)

/-- The re-indexing along `n = n` is the identity. -/
@[simp] theorem pairHomologyCast_rfl (P : SSetPair.{u}) (n : ℕ) :
    pairHomologyCast A P (rfl : n = n) = Iso.refl _ := rfl

end PairHomologyCast

section E1Iso

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p)

/-- **The `E¹` page.**  The `E¹`-term `E¹_{d,q}` of the skeletal filtration of `Sing E` over
`Sing B` is the direct sum, over the nondegenerate `d`-simplices `σ` of `Sing B`, of the singular
homology `H_q(F_σ)` of the fibre `F_σ = p⁻¹(σ (0))` over the first vertex of `σ`. -/
def e1Iso (d q : ℕ) :
    E1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      ∐ fun σ : (Sing B).nonDegenerate d =>
        SSet.homology (Sing (fiber p (simplexMap σ.1 (vertex0 d)))) A q :=
  filHomologyIso (singMap p) d A (d + q) ≪≫
    Sigma.mapIso fun σ => pairHomologyCast A (cellPair (singMap p) σ) (Nat.add_comm d q) ≪≫
      cellHomologyIso A L σ rfl q

/-- The inverse of `e1Iso` on the summand of `σ`: the isomorphism `cellHomologyIso` composed with
the map induced by `cellToFil f σ`. -/
theorem ι_e1Iso_inv (d q : ℕ) (σ : (Sing B).nonDegenerate d) :
    Sigma.ι (fun σ : (Sing B).nonDegenerate d =>
        SSet.homology (Sing (fiber p (simplexMap σ.1 (vertex0 d)))) A q) σ ≫
      (e1Iso A L d q).inv =
    (cellHomologyIso A L σ rfl q).inv ≫
      (pairHomologyCast A (cellPair (singMap p) σ) (Nat.add_comm d q)).inv ≫
        SSetPair.homologyMap (cellToFil (singMap p) σ) A (d + q) := by
  rw [e1Iso]
  erw [Iso.trans_inv, ← Category.assoc, Sigma.ι_mapIso_inv, Category.assoc, ι_filHomologyIso_inv]
  simp only [Iso.trans_inv]
  exact Category.assoc _ _ _

end E1Iso

end StableAdams.EtaleHomotopyType.OddSphere.Serre
