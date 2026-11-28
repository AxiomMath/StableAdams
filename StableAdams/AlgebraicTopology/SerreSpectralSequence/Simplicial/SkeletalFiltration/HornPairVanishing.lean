module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.CellBoundary
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# The other faces vanish in a horn pair

Let `f : X ⟶ Y` be a morphism of simplicial sets and `ν` a nondegenerate `(d + 1)`-simplex of `Y`.
For the faces `d_j ν` and `d_i ν` of `ν`, `j ≠ i`, the composite of the face morphism of pairs
`(∂Y_{d_j ν} ⊆ Y_{d_j ν}) ⟶ (W_ν ⊆ ∂Yν)` (`fibreFacePair`) with `(W_ν ⊆ ∂Yν) ⟶ (Y_{Λ_i} ⊆ ∂Yν)`
(`fibreBotToHorn`) vanishes on relative chains and on relative homology, because the face
`δ^j ∘ β` misses the vertex `j ≠ i`, hence lies in the horn `Λ[d + 1, i]`
(`chainComplexMap_fibreFacePair_comp_fibreBotToHorn_of_ne`,
`homologyMap_fibreFacePair_comp_fibreBotToHorn_of_ne`).  Together with the excision isomorphism
`isIso_homologyMap_fibreExcisionPair` for `j = i`, this identifies the projection of
`H(W_ν ⊆ ∂Yν)` to the summand of the `i`-th face (`faceTerm`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open FiberTriv

section Excision

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))
  (i : Fin (d + 2))

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (A : C)

/-- A generator of the chains of `Q.right` lying in the image of `Q.hom` dies in the relative
chain complex of the pair `Q`. -/
private lemma ιChainComplex_comp_chainComplexπ_f_of_mem_range (Q : SSetPair.{u}) (n : ℕ)
    (x : Q.right _⦋n⦌) (hx : x ∈ Set.range (Q.hom.app (op ⦋n⦌))) :
    Q.right.ιChainComplex x ≫ (Q.chainComplexπ A).f n = 0 := by
  obtain ⟨z, rfl⟩ := hx
  have h := SSet.ι_chainComplexMap_f (X := Q.left) (Y := Q.right) (R := A) Q.hom z
  rw [← h, Category.assoc, SSetPair.chainComplex_condition_f, comp_zero]

/-- A morphism of pairs `φ : P ⟶ P'` sending every simplex of `P.right` into the image of `P'.hom`
induces the zero map on relative chain complexes. -/
private lemma chainComplexMap_eq_zero_of_forall_mem_range {P P' : SSetPair.{u}} (φ : P ⟶ P')
    (h : ∀ (n : ℕ) (x : P.right _⦋n⦌),
      φ.right.app (op ⦋n⦌) x ∈ Set.range (P'.hom.app (op ⦋n⦌))) :
    SSetPair.chainComplexMap φ A = 0 := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  rw [HomologicalComplex.zero_f, ← cancel_epi ((P.chainComplexπ A).f n), comp_zero]
  have nat : (SSet.chainComplexMap φ.right A).f n ≫ (P'.chainComplexπ A).f n =
      (P.chainComplexπ A).f n ≫ (SSetPair.chainComplexMap φ A).f n := by
    simp only [← HomologicalComplex.comp_f, Kunneth.chainComplexMap_chainComplexπ]
  rw [← nat]
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  exact ιChainComplex_comp_chainComplexπ_f_of_mem_range A P' n _ (h n x)

/-- For `j ≠ i`, the `j`-th face of `ν` lies in the horn `Λ[d + 1, i]`: the composite
`(∂Yσ' ⊆ Yσ') ⟶ (W_ν ⊆ ∂Yν) ⟶ (Y_{Λ_i} ⊆ ∂Yν)` (for `σ' = d_j ν`) induces the zero map on
relative chains (every simplex of `Yσ'` has image in `∂Yν` lying in `Y_{Λ_i}`, since `δ^j ∘ β`
misses `j ≠ i`). -/
theorem chainComplexMap_fibreFacePair_comp_fibreBotToHorn_of_ne (σ' : Y.nonDegenerate d)
    (j : Fin (d + 2)) (hσ' : σ'.1 = Y.δ j ν.1) (hij : j ≠ i)
    (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) :
    SSetPair.chainComplexMap (fibreFacePair f ν σ' j hσ' ≫ fibreBotToHorn f ν i hi) A = 0 := by
  refine chainComplexMap_eq_zero_of_forall_mem_range A _ (fun n x => ?_)
  -- the second component of the image of `x` is `δ^j ∘ β`
  have hsnd : fibreSnd f ν ((fibreFaceMap f ν σ' j hσ').app (op ⦋n⦌) x) =
      (SSet.stdSimplex.δ j).app (op ⦋n⦌) (fibreSnd f σ' x) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibreFaceMap_comp_snd f ν σ' j hσ') (op ⦋n⦌)) x
  -- hence it misses the vertex `j ≠ i`, i.e. lies in the horn
  have hmem : (fibreFaceMap f ν σ' j hσ').app (op ⦋n⦌) x ∈ (fibreHorn f ν i).obj (op ⦋n⦌) := by
    rw [mem_fibreHorn_iff, SSet.mem_horn_iff]
    show Set.range (SSet.stdSimplex.asOrderHom
      (fibreSnd f ν ((fibreFaceMap f ν σ' j hσ').app (op ⦋n⦌) x))) ∪ {i} ≠ Set.univ
    rw [hsnd]
    intro huniv
    rcases (Set.ext_iff.1 huniv j).2 (Set.mem_univ j) with ⟨l, hl⟩ | hj
    · exact Fin.succAbove_ne j _ hl
    · exact hij (Set.mem_singleton_iff.1 hj)
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- The vanishing of the previous lemma, on relative homology. -/
theorem homologyMap_fibreFacePair_comp_fibreBotToHorn_of_ne (σ' : Y.nonDegenerate d)
    (j : Fin (d + 2)) (hσ' : σ'.1 = Y.δ j ν.1) (hij : j ≠ i)
    (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d) (n : ℕ) :
    SSetPair.homologyMap (fibreFacePair f ν σ' j hσ' ≫ fibreBotToHorn f ν i hi) A n = 0 := by
  have h := chainComplexMap_fibreFacePair_comp_fibreBotToHorn_of_ne f ν i A σ' j hσ' hij hi
  change HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (fibreFacePair f ν σ' j hσ' ≫ fibreBotToHorn f ν i hi) A) n = 0
  rw [h, HomologicalComplex.homologyMap_zero]

end Excision

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
