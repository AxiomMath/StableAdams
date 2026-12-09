module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.HomologyTransport
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.SecondPage
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.CellDirectSum
import Mathlib.Tactic.ContinuousFunctionalCalculus
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.Differential

/-!
# The `E¹`-page trivialized by a transport invariant family

Let `p : E → B` be a continuous map with a lifting function `L`, and let `T b : H_q(p⁻¹(b); A) ⟶ N`
be a transport invariant family of maps (`IsTransportInvariant`).  Composing the isomorphism
`e1Iso : E¹_{d,q} ≅ ⨁_σ H_q(F_σ)` of the `E¹`-page with the direct sum of the maps `T` gives
`trivMap T d : E¹_{d,q} ⟶ ⨁_σ N`, a direct sum of copies of `N` indexed by the nondegenerate
`d`-simplices of `Sing B`.  Because the matrix entries of `d¹` are the maps `faceTransport`
(`e1_d1_formula`), which become trivial after applying `T` (`faceTransport_comp`), the maps
`trivMap` turn `d¹` into the *cellular boundary* `nondegBoundary` of the nondegenerate simplices of
`Sing B` with coefficients in `N`, which sends the summand of a nondegenerate `(d + 1)`-simplex `τ`
to `∑ᵢ (-1)ⁱ ι_{dᵢ τ}` (the degenerate faces being omitted): see `d1_comp_trivMap`.

If every `T b` is an isomorphism, so is `trivMap T d`.  This is the key to the identification of the
`E²`-page with the homology of the base with local coefficients (`serreE2Iso`).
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

section Trivial

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ)
  {N : ModuleCat.{u} R} (T : ∀ b : B, SSet.homology (Sing (fiber p b)) A q ⟶ N)

/-- The map `E¹_{d,q} ⟶ ⨁_{σ ∈ ND_d(Sing B)} N` which is `e1Iso` followed by the direct sum of the
maps `T` on the summands `H_q(F_σ)`, `F_σ` the fibre over the first vertex of `σ`. -/
def trivMap (d : ℕ) :
    E1 A (fil (singMap p)) (fil_mono (singMap p)) d q ⟶
      ∐ fun _ : (Sing B).nonDegenerate d => N :=
  (e1Iso A L d q).hom ≫ Limits.Sigma.map fun σ => T (simplexMap σ.1 (vertex0 d))

/-- If all the maps `T b` are isomorphisms, so is `trivMap`. -/
instance isIso_trivMap [∀ b, IsIso (T b)] (d : ℕ) : IsIso (trivMap A L q T d) := by
  unfold trivMap
  infer_instance

variable {A L q T}

open scoped Classical in
/-- **`d¹` after trivialization is the cellular boundary.**  If the family `T` is transport
invariant, the differential `d¹ : E¹_{d+1,q} ⟶ E¹_{d,q}` corresponds, under `trivMap`, to the
cellular boundary `nondegBoundary` of the nondegenerate simplices of `Sing B` with coefficients in
`N`. -/
theorem d1_comp_trivMap (hT : IsTransportInvariant A L q T) (d : ℕ) :
    d1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≫ trivMap A L q T d =
      trivMap A L q T (d + 1) ≫ nondegBoundary (Sing B) N d := by
  unfold trivMap
  refine (cancel_epi (e1Iso A L (d + 1) q).inv).1 ?_
  refine Limits.Sigma.hom_ext _ _ fun τ => ?_
  have h := congrArg
    (· ≫ Limits.Sigma.map fun σ : (Sing B).nonDegenerate d => T (simplexMap σ.1 (vertex0 d)))
    (e1_d1_formula A L τ q)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h ⊢
  rw [h]
  simp only [nondegBoundary, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc,
    Preadditive.sum_comp, Preadditive.zsmul_comp, Preadditive.comp_sum, Preadditive.comp_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (Sing B).δ i τ.1 ∈ (Sing B).nonDegenerate d
  · simp only [dite_eq_left hi, Category.assoc, Limits.Sigma.ι_map]
    rw [← Category.assoc, faceTransport_comp hT]
  · simp only [dite_eq_right hi, zero_comp, comp_zero]

end Trivial

end StableAdams.EtaleHomotopyType.OddSphere.Serre
