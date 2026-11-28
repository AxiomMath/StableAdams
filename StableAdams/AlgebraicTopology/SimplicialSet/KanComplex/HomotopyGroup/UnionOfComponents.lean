module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.Automorphisms
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftPrismWeaklyContractible

@[expose] public section

open CategoryTheory Simplicial Opposite SSet HomotopicalAlgebra
open StableAdams.SectionedFibrationClassification.CompSel StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.KanCx

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {X : SSet.{u}} (P : Set X.π₀)

private abbrev U := (compSub P : SSet.{u})

private def liftRetainedSimplex {d : ℕ} (v : (U P) _⦋0⦌)
    (f : (Δ[d] : SSet.{u}) ⟶ X) (a : (Δ[0] : SSet.{u}) ⟶ Δ[d])
    (ha : a ≫ f = SSet.const v.1) : (Δ[d] : SSet.{u}) ⟶ U P :=
  Subcomplex.lift f (by
    rintro S _ ⟨s, rfl⟩
    apply factor_of_conn (U := P) f (yonedaEquiv a)
    · intro k
      exact (conn_std' d k).trans (conn_std' d (yonedaEquiv a)).symm
    · rw [← yonedaEquiv_comp, ha, yonedaEquiv_const, ← v0_zero v.1]
      exact v.2)

private theorem liftRetainedSimplex_ι {d : ℕ} (v : (U P) _⦋0⦌)
    (f : (Δ[d] : SSet.{u}) ⟶ X) (a : (Δ[0] : SSet.{u}) ⟶ Δ[d])
    (ha : a ≫ f = SSet.const v.1) :
    liftRetainedSimplex P v f a ha ≫ (compSub P).ι = f := rfl

instance compSub_kan [KanComplex X] : KanComplex (U P) := by
  let : Fibration (compSub P).ι := compSub_fibration
  exact isFibrant_of_fibration (compSub P).ι

private def liftPointed {n : ℕ} (v : (U P) _⦋0⦌) (f : X.PtSimplex (n + 1) v.1) :
    (U P).PtSimplex (n + 1) v where
  map := liftRetainedSimplex P v f.map (SSet.const (vtx n 0) ≫ stdSimplex.δ 0)
    (by rw [Category.assoc, f.δ_map, SSet.comp_const])
  comm := by
    apply (cancel_mono (compSub P).ι).1
    rw [Category.assoc, liftRetainedSimplex_ι, Category.assoc]
    change (boundary (n + 1)).ι ≫ f.map = SSet.const v ≫ (compSub P).ι
    rw [SSet.const_comp]
    exact f.comm.trans (SSet.const_comp _ _)

private theorem push_liftPointed {n : ℕ} (v : (U P) _⦋0⦌) (f : X.PtSimplex (n + 1) v.1) :
    push (compSub P).ι rfl (liftPointed P v f) = f := by
  ext : 1
  rfl

private def liftRelation {n : ℕ} {v : (U P) _⦋0⦌}
    {p q : (U P).PtSimplex (n + 1) v}
    (h : RelStruct₀ (push (compSub P).ι rfl p) (push (compSub P).ι rfl q)) :
    RelStruct₀ p q := by
  let a : (Δ[0] : SSet.{u}) ⟶ Δ[n + 2] := SSet.const (vtx (n + 1) 0) ≫ stdSimplex.δ (Fin.last _)
  have ha : a ≫ h.map = SSet.const v.1 := by
    dsimp only [a]
    have hh : (0 : Fin (n + 2)).succ < Fin.last (n + 2) := by
      change 1 < n + 2
      omega
    rw [Category.assoc, h.δ_map_of_gt _ hh, SSet.comp_const]
    rfl
  let f := liftRetainedSimplex P v h.map a ha
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · apply (cancel_mono (compSub P).ι).1
    rw [Category.assoc, liftRetainedSimplex_ι]
    exact h.δ_castSucc_map
  · apply (cancel_mono (compSub P).ι).1
    rw [Category.assoc, liftRetainedSimplex_ι]
    exact h.δ_succ_map
  · intro j hj
    apply (cancel_mono (compSub P).ι).1
    rw [Category.assoc, liftRetainedSimplex_ι, SSet.const_comp]
    exact h.δ_map_of_lt j hj
  · intro j hj
    apply (cancel_mono (compSub P).ι).1
    rw [Category.assoc, liftRetainedSimplex_ι, SSet.const_comp]
    exact h.δ_map_of_gt j hj

/-- Selecting a union of components preserves every positive homotopy group
at the original retained vertex, on the actual pointed-simplex map. -/
theorem compSub_mapπ_bijective [KanComplex X] (v : (U P) _⦋0⦌) (n : ℕ) :
    Function.Bijective (mapπ (n := n + 1) (compSub P).ι (rfl : _ = v.1)) := by
  constructor
  · intro p q e
    obtain ⟨p, rfl⟩ := π.mk_surjective p
    obtain ⟨q, rfl⟩ := π.mk_surjective q
    exact π.mk_eq_mk_iff.2 ⟨liftRelation P (π.mk_eq_mk_iff.1 e).some⟩
  · intro f
    obtain ⟨f, rfl⟩ := π.mk_surjective f
    exact ⟨π.mk (liftPointed P v f), congrArg π.mk (push_liftPointed P v f)⟩

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O) [KanComplex (Hm Y Y)]

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
