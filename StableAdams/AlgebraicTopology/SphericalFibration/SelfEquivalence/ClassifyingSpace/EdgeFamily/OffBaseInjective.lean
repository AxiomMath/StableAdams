module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerveOperators
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum
open private M C action edgeChart edge_value from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev K := TopCat.toSSet.obj (TopCat.of (M X k))
private abbrev base (U : SimplexCategoryᵒᵖ) := (C X k).singBase PUnit.unit U
private abbrev unit (U : SimplexCategoryᵒᵖ) :=
  ((TopCat.of (M X k)).toSSetObjEquiv U).symm (ContinuousMap.const _ 1)

private theorem cut_ends {a b : Fin 2} (h : a ≤ b) (ne : a ≠ b) : a = 0 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem edge_label {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (a : M X k) (i j : Fin (n+1)) (hij : i ≤ j) :
    (action X k).label ((C X k).levelMap α (edgeChart X k a)) i j hij =
      if α.toOrderHom i = α.toOrderHom j then 1 else a := by
  change (action X k).label (edgeChart X k a) (α.toOrderHom i) (α.toOrderHom j) _ = _
  split_ifs with he
  · have e := (action X k).label_congr (edgeChart X k a) rfl he.symm (α.toOrderHom.monotone hij)
    exact e.trans ((action X k).label_self _ _)
  · obtain ⟨hi,hj⟩ := cut_ends (α.toOrderHom.monotone hij) he
    exact ((action X k).label_congr _ hi hj _).trans ((action X k).label_toLevel_succ
      (PUnit.unit, fun _ : Fin 1 => a) 0)

private abbrev read {n : ℕ} (f : ((C X k).singNerve) _⦋n⦌) (z : stdSimplex ℝ (Fin (n+1)))
    (i j : Fin (n+1)) (h : i ≤ j) :=
  (action X k).label (((C X k).internalNerve.obj (op ⦋n⦌)).toSSetObjEquivSet _ f z) i j h

private abbrev val {n : ℕ} (a : (K X k) _⦋n⦌) (z : stdSimplex ℝ (Fin (n+1))) :=
  ((TopCat.of (M X k)).toSSetObjEquivSet _ a) z

private theorem read_edge {n : ℕ} (a : (K X k) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌)
    (z : stdSimplex ℝ (Fin (n+1))) (i j : Fin (n+1)) (h : i ≤ j) :
    read X k ((selfEqRankMonoidBarEdgeFamily X k).app _ (a,α)) z i j h =
      if (SSet.stdSimplex.objEquiv α).toOrderHom i = (SSet.stdSimplex.objEquiv α).toOrderHom j
      then 1 else val X k a z :=
  edge_label X k _ _ i j h

private abbrev bar := selfEqRankMonoidBarEdgeFamily X k

private theorem nonbase_ends {n : ℕ} (a : (K X k) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌)
    (h : (bar X k).app _ (a,α) ≠ base X k (op ⦋n⦌)) :
    (SSet.stdSimplex.objEquiv α).toOrderHom 0 = 0 ∧ (SSet.stdSimplex.objEquiv α).toOrderHom (Fin.last n) = 1 := by
  let t := (SSet.stdSimplex.objEquiv α).toOrderHom
  apply cut_ends (t.monotone (Fin.zero_le _))
  intro e
  have ht : ∀ i, t i = t 0 := fun i => le_antisymm
    ((t.monotone (Fin.le_last i)).trans_eq e.symm) (t.monotone (Fin.zero_le i))
  exact h (edge_value X k a α _ ht)

private theorem val_ext {n : ℕ} {a b : (K X k) _⦋n⦌} (e : ∀ z, val X k a z = val X k b z) : a = b :=
  ((TopCat.of (M X k)).toSSetObjEquivSet _).injective (ContinuousMap.ext e)

private theorem nonbase_witness {n : ℕ} (a : (K X k) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌)
    (h : (bar X k).app _ (a,α) ≠ base X k (op ⦋n⦌)) : ∃ z, val X k a z ≠ 1 := by
  by_contra! no
  have e : a = unit X k (op ⦋n⦌) := val_ext X k no
  exact h (e ▸ selfEqRankMonoidBarEdgeFamily_unit X k _ α)

theorem selfEqRankMonoidBarEdgeFamily_injective_off_base {n : ℕ}
    {a b : (K X k) _⦋n⦌} {α β : (Δ[1] : SSet.{1}) _⦋n⦌}
    (h : (bar X k).app _ (a,α) = (bar X k).app _ (b,β))
    (hn : (bar X k).app _ (a,α) ≠ base X k (op ⦋n⦌)) : a = b ∧ α = β := by
  obtain ⟨a0,a1⟩ := nonbase_ends X k a α hn
  obtain ⟨b0,b1⟩ := nonbase_ends X k b β (h ▸ hn)
  have ab : a = b := by
    apply val_ext X k
    intro z
    have eq := congrArg (fun v => read X k v z 0 (Fin.last n) (Fin.zero_le _)) h
    simpa only [read_edge, a0,a1,b0,b1, Fin.zero_ne_one, ite_false] using eq
  subst b
  obtain ⟨z,hz⟩ := nonbase_witness X k a α hn
  refine ⟨rfl, SSet.stdSimplex.objEquiv.injective ?_⟩
  ext i : 3
  have eq := congrArg (fun v => read X k v z 0 i (Fin.zero_le _)) h
  simp only [read_edge, a0, b0] at eq
  generalize (SSet.stdSimplex.objEquiv α).toOrderHom i = s at eq ⊢
  generalize (SSet.stdSimplex.objEquiv β).toOrderHom i = t at eq ⊢
  fin_cases s <;> fin_cases t <;> simp_all

theorem selfEqRankMonoidBarEdgeFamily_base_iff {n : ℕ}
    (a : (K X k) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌) :
    (bar X k).app _ (a,α) = base X k (op ⦋n⦌) ↔
      a = unit X k (op ⦋n⦌) ∨ ∃ j : Fin 2, ∀ i, (SSet.stdSimplex.objEquiv α).toOrderHom i = j := by
  constructor
  · intro h
    let t := (SSet.stdSimplex.objEquiv α).toOrderHom
    by_cases he : t 0 = t (Fin.last n)
    · exact Or.inr ⟨t 0, fun i => le_antisymm ((t.monotone (Fin.le_last i)).trans_eq he.symm)
        (t.monotone (Fin.zero_le i))⟩
    · left
      apply val_ext X k
      intro z
      have eq := congrArg (fun v => read X k v z 0 (Fin.last n) (Fin.zero_le _)) h
      change read X k ((bar X k).app _ (a,α)) z 0 (Fin.last n) _ = 1 at eq
      rw [read_edge, ite_eq_right he] at eq
      exact eq
  · rintro (rfl | ⟨j,hj⟩)
    · exact selfEqRankMonoidBarEdgeFamily_unit X k _ α
    · exact edge_value X k a α j hj

end StableAdams.EvenPicardSpectrum
