module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.CellBoundary
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.HornPairVanishing

/-!
# The differential `d¹` of the skeletal filtration on a cell

Let `f : X ⟶ Y` be a morphism of simplicial sets and `ν` a nondegenerate `(d + 1)`-simplex of `Y`.
The cell `(∂Yν ⊆ Yν)` maps to the pair `(fil f (d + 1) ⊆ fil f (d + 2))` by `cellToFil f ν`, and
`d¹ : H(fil f (d + 2), fil f (d + 1)) ⟶ H(fil f (d + 1), fil f d)` is the connecting map followed by
the projection.  We show that the composite of `H(cellToFil f ν)` with `d¹` is the sum, over the
nondegenerate faces `d_i ν` of `ν`, of the following composite: the connecting map
`H(∂Yν ⊆ Yν) ⟶ H(∂Yν)`, the projection to the relative homology of the horn pair
`(Y_{Λ_i} ⊆ ∂Yν)`, the inverse of the excision isomorphism with the cell of `d_i ν`, and the map
induced by `cellToFil f (d_i ν)` (`homologyMap_cellToFil_filD1`).

The proof factors the map `H(∂Yν) ⟶ H(fil f (d + 1), fil f d)` through the relative homology of the
pair `(W_ν ⊆ ∂Yν)` (`fibreBotPair`), where `W_ν` consists of the simplices of `∂Yν` lying over
`fil f d`.  By Eilenberg–Zilber, this relative homology is the direct sum of the relative
homology of the cells of the nondegenerate faces of `ν` (`isColimitCofanFibreBotHomology`), and
the projection to the summand of the `i`-th face is the projection to the relative homology of
`(∂Yν, Y_{Λ_i})` followed by the inverse of the excision isomorphism (`sum_faceTerm`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open FiberTriv

section Decomp

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (ν : Y.nonDegenerate (d + 1))
variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (A : C)

open scoped Classical in
/-- The summand attached to the `i`-th face in the decomposition of `H(W_ν ⊆ ∂Yν)`: the
projection to the relative homology of `(∂Yν, Y_{Λ_i})`, the inverse of the excision isomorphism
and the inclusion of the `i`-th summand (and `0` if the `i`-th face is degenerate). -/
def faceTerm (i : Fin (d + 2)) (n : ℕ) :
    (fibreBotPair f ν).homology A n ⟶ (fibreBotPair f ν).homology A n :=
  if hi : Y.δ i ν.1 ∈ Y.nonDegenerate d then
    SSetPair.homologyMap (fibreBotToHorn f ν i hi) A n ≫
      inv (SSetPair.homologyMap (fibreExcisionPair f ν ⟨Y.δ i ν.1, hi⟩ i rfl) A n) ≫
        SSetPair.homologyMap (fibreFacePair f ν ⟨Y.δ i ν.1, hi⟩ i rfl) A n
  else 0

/-- The `i`-th summand of the decomposition restricts to the identity on the summand of the
`i`-th face. -/
theorem homologyMap_fibreFacePair_comp_faceTerm_self (σ : Y.nonDegenerate d) (i : Fin (d + 2))
    (hσ : σ.1 = Y.δ i ν.1) (n : ℕ) :
    SSetPair.homologyMap (fibreFacePair f ν σ i hσ) A n ≫ faceTerm f ν A i n =
      SSetPair.homologyMap (fibreFacePair f ν σ i hσ) A n := by
  obtain ⟨σ, hσnd⟩ := σ
  dsimp only at hσ
  subst hσ
  simp only [faceTerm, hσnd, ↓reduceDIte]
  rw [← Category.assoc, ← SSetPair.homologyMap_comp,
    fibreFacePair_comp_fibreBotToHorn, IsIso.hom_inv_id_assoc]

/-- The `i`-th summand of the decomposition vanishes on the summand of the `j`-th face, `j ≠ i`. -/
theorem homologyMap_fibreFacePair_comp_faceTerm_of_ne (σ : Y.nonDegenerate d) (j : Fin (d + 2))
    (hσ : σ.1 = Y.δ j ν.1) (i : Fin (d + 2)) (hji : j ≠ i) (n : ℕ) :
    SSetPair.homologyMap (fibreFacePair f ν σ j hσ) A n ≫ faceTerm f ν A i n = 0 := by
  rw [faceTerm]
  split_ifs with hi
  · rw [← Category.assoc, ← SSetPair.homologyMap_comp,
      homologyMap_fibreFacePair_comp_fibreBotToHorn_of_ne f ν i A σ j hσ hji hi n, zero_comp]
  · exact comp_zero

/-- **Decomposition of the identity.**  `𝟙 = ∑_i (projection to the i-th summand) ≫ (inclusion
of the i-th summand)` on the relative homology of `(W_ν ⊆ ∂Yν)`, the projection to the `i`-th
summand being the projection to the relative homology of `(∂Yν, Y_{Λ_i})` followed by the inverse of
the excision isomorphism. -/
theorem sum_faceTerm [HasExactColimitsOfShape (Discrete (FaceIdx ν)) C] (n : ℕ) :
    ∑ i : Fin (d + 2), faceTerm f ν A i n = 𝟙 _ := by
  refine Cofan.IsColimit.hom_ext (isColimitCofanFibreBotHomology f ν A n) _ _ (fun j => ?_)
  simp only [cofan_mk_inj, Preadditive.comp_sum]
  erw [Category.comp_id]
  rw [Finset.sum_eq_single j.1.down]
  · exact homologyMap_fibreFacePair_comp_faceTerm_self f ν A j.simplex j.1.down rfl n
  · intro i _ hij
    exact homologyMap_fibreFacePair_comp_faceTerm_of_ne f ν A j.simplex j.1.down rfl i
      (Ne.symm hij) n
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The projection to the relative homology of the horn pair factors through that of
`(W_ν ⊆ ∂Yν)`. -/
theorem homologyπ_fibreHornPair_eq (i : Fin (d + 2)) (hi : Y.δ i ν.1 ∈ Y.nonDegenerate d)
    (m : ℕ) :
    (fibreHornPair f ν i).homologyπ A m =
      (fibreBotPair f ν).homologyπ A m ≫ SSetPair.homologyMap (fibreBotToHorn f ν i hi) A m := by
  have h1 := Kunneth.homologyπ_naturality A (fibreBotToHorn f ν i hi) m
  have h2 : SSet.homologyMap (fibreBotToHorn f ν i hi).right A m = 𝟙 _ :=
    SSet.homologyMap_id _ _ _
  rw [h2] at h1
  erw [Category.id_comp] at h1
  exact h1

/-- The connecting map of the triple `(Yν, ∂Yν, Y_{Λ_i})`: the connecting map
`H_n(Yν, ∂Yν) ⟶ H_m(∂Yν)` of the cell pair followed by the projection
`H_m(∂Yν) ⟶ H_m(∂Yν, Y_{Λ_i})` to the relative homology of the horn pair.  It is the analogue of
`kunnethTripleδ` for the fibres. -/
def fibreTripleδ (i : Fin (d + 2)) (n m : ℕ) (h : m + 1 = n) :
    (cellPair f ν).homology A n ⟶ (fibreHornPair f ν i).homology A m :=
  (cellPair f ν).homologyδ A n m h ≫ (fibreHornPair f ν i).homologyπ A m

open scoped Classical in
/-- The `i`-th term of the decomposition, composed with the projection
`H(∂Yν) ⟶ H(W_ν ⊆ ∂Yν)` and the map to `H(fil f d + 1, fil f d)`: the projection to the horn pair,
the inverse of the excision isomorphism, and `cellToFil` of the `i`-th face. -/
theorem homologyπ_comp_faceTerm_comp (i : Fin (d + 2)) (m : ℕ)
    {W : C} (u : W ⟶ (fibreBotPair f ν).right.homology A m) :
    u ≫ (fibreBotPair f ν).homologyπ A m ≫ faceTerm f ν A i m ≫
        SSetPair.homologyMap (fibreBotToFil f ν) A m =
      (if hi : Y.δ i ν.1 ∈ Y.nonDegenerate d then
        (u ≫ (fibreHornPair f ν i).homologyπ A m) ≫
          inv (SSetPair.homologyMap (fibreExcisionPair f ν ⟨Y.δ i ν.1, hi⟩ i rfl) A m) ≫
            SSetPair.homologyMap (cellToFil f ⟨Y.δ i ν.1, hi⟩) A m
      else 0) := by
  rw [faceTerm]
  split_ifs with hi
  · rw [homologyπ_fibreHornPair_eq f ν A i hi m]
    simp only [Category.assoc]
    congr 3
    rw [← SSetPair.homologyMap_comp, fibreFacePair_comp_fibreBotToFil]
  · simp

/-- Inserting the decomposition of the identity of `H(W_ν ⊆ ∂Yν)`. -/
theorem comp_homologyπ_comp_homologyMap_fibreBotToFil_eq_sum
    {W : C} (m : ℕ) (u : W ⟶ (fibreBotPair f ν).right.homology A m)
    [HasExactColimitsOfShape (Discrete (FaceIdx ν)) C] :
    u ≫ (fibreBotPair f ν).homologyπ A m ≫ SSetPair.homologyMap (fibreBotToFil f ν) A m =
      ∑ i : Fin (d + 2), u ≫ (fibreBotPair f ν).homologyπ A m ≫ faceTerm f ν A i m ≫
        SSetPair.homologyMap (fibreBotToFil f ν) A m := by
  calc u ≫ (fibreBotPair f ν).homologyπ A m ≫ SSetPair.homologyMap (fibreBotToFil f ν) A m
      = u ≫ (fibreBotPair f ν).homologyπ A m ≫ (∑ i : Fin (d + 2), faceTerm f ν A i m) ≫
          SSetPair.homologyMap (fibreBotToFil f ν) A m := by
        rw [sum_faceTerm, Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum]

open scoped Classical in
/-- **`d¹` of the skeletal filtration, on a cell.**  For a morphism `f : X ⟶ Y` of simplicial sets
and a nondegenerate `(d + 1)`-simplex `ν` of `Y`, the composite
`H_n(Yν, ∂Yν) ⟶ H_n(fil f (d + 2), fil f (d + 1)) ⟶ H_m(fil f (d + 1), fil f d)`
of the map induced by `cellToFil f ν` and the differential `filD1` is the sum, over the
nondegenerate faces `d_i ν` of `ν`, of the following composite: the connecting map of the triple
`(Yν, ∂Yν, Y_{Λ_i})` (`fibreTripleδ`), the inverse of the excision isomorphism
`H_m(Y_{d_i ν}, ∂Y_{d_i ν}) ≅ H_m(∂Yν, Y_{Λ_i})`, and the map induced by `cellToFil` of the face
`d_i ν`. -/
theorem homologyMap_cellToFil_filD1 [HasExactColimitsOfShape (Discrete (FaceIdx ν)) C]
    (n m : ℕ) (h : m + 1 = n) :
    SSetPair.homologyMap (cellToFil f ν) A n ≫ filD1 f A d n m h =
      ∑ i : Fin (d + 2), if hi : Y.δ i ν.1 ∈ Y.nonDegenerate d then
        fibreTripleδ f ν A i n m h ≫
          inv (SSetPair.homologyMap (fibreExcisionPair f ν ⟨Y.δ i ν.1, hi⟩ i rfl) A m) ≫
            SSetPair.homologyMap (cellToFil f ⟨Y.δ i ν.1, hi⟩) A m
      else 0 := by
  have e1 := pair_homologyδ_naturality A (cellToFil f ν) n m h
  have e2 := pair_homologyπ_naturality A (fibreBotToFil f ν) m
  have key : SSetPair.homologyMap (cellToFil f ν) A n ≫ filD1 f A d n m h =
      (cellPair f ν).homologyδ A n m h ≫ (fibreBotPair f ν).homologyπ A m ≫
        SSetPair.homologyMap (fibreBotToFil f ν) A m :=
    calc SSetPair.homologyMap (cellToFil f ν) A n ≫ filD1 f A d n m h
        = (SSetPair.homologyMap (cellToFil f ν) A n ≫ (filPair f (d + 1)).homologyδ A n m h) ≫
            (filPair f d).homologyπ A m := (Category.assoc _ _ _).symm
      _ = ((cellPair f ν).homologyδ A n m h ≫ SSet.homologyMap (cellToFil f ν).left A m) ≫
            (filPair f d).homologyπ A m := congrArg (· ≫ (filPair f d).homologyπ A m) e1.symm
      _ = (cellPair f ν).homologyδ A n m h ≫ SSet.homologyMap (cellToFil f ν).left A m ≫
            (filPair f d).homologyπ A m := Category.assoc _ _ _
      _ = _ := congrArg ((cellPair f ν).homologyδ A n m h ≫ ·) e2
  rw [key]
  refine Eq.trans (comp_homologyπ_comp_homologyMap_fibreBotToFil_eq_sum f ν A m
    ((cellPair f ν).homologyδ A n m h)) (Finset.sum_congr rfl fun i _ => ?_)
  exact homologyπ_comp_faceTerm_comp f ν A i m ((cellPair f ν).homologyδ A n m h)

end Decomp

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
