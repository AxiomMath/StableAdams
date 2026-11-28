module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.FullSubcomplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Core
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open SSet

namespace StableAdams.PicardGammaSpace.FullTransport

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest
open StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.SectionedFibrationClassification.CoCart
open StableAdams.PicardGammaSpace.FullCore

variable {E B : SSet.{u}} (p : E ⟶ B) (P : E _⦋0⦌ → Prop)

theorem isCoCartesian_restrict (e : (Δ[1] : SSet.{u}) ⟶ (TermFam.full P : SSet.{u}))
    (he : IsCoCartesian p (e ≫ (TermFam.full P).ι)) :
    IsCoCartesian ((TermFam.full P).ι ≫ p) e := by
  apply isCoCartesian_of_hornLift
  intro q a b hab hae
  obtain ⟨l, hl, hlp⟩ := hornLift_of_isCoCartesian p _ he
    (a ≫ (TermFam.full P).ι) b
    (by simpa only [Category.assoc] using hab)
    (by rw [← Category.assoc, hae])
  obtain ⟨l', hl', hlι⟩ := TermFam.full_lift
    (horn.{u} (q + 1 + 1) 0) (TermFam.vertex_mem_horn 0) a l hl
  exact ⟨l', hl', by rw [← Category.assoc, hlι, hlp]⟩

lemma edge_mem_full (e : (Δ[1] : SSet.{u}) ⟶ E)
    (hx : P (E.δ 1 (SSet.yonedaEquiv e)))
    (hy : P (E.δ 0 (SSet.yonedaEquiv e))) :
    SSet.yonedaEquiv e ∈ (TermFam.full P).obj (op ⦋1⦌) := by
  apply isFull_full
  intro k
  apply (TermFam.mem_full_zero_iff (P := P) _).2
  fin_cases k
  · have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
      ext i : 3
      obtain rfl := Fin.fin_one_eq_zero i
      rfl
    change P (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv e))
    rw [h]
    exact hx
  · have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
      ext i : 3
      obtain rfl := Fin.fin_one_eq_zero i
      rfl
    change P (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (SSet.yonedaEquiv e))
    rw [h]
    exact hy

def edgeLift (e : (Δ[1] : SSet.{u}) ⟶ E)
    (hx : P (E.δ 1 (SSet.yonedaEquiv e)))
    (hy : P (E.δ 0 (SSet.yonedaEquiv e))) :
    (Δ[1] : SSet.{u}) ⟶ (TermFam.full P : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv e, edge_mem_full P e hx hy⟩

@[reassoc (attr := simp)]
theorem edgeLift_ι (e : (Δ[1] : SSet.{u}) ⟶ E)
    (hx : P (E.δ 1 (SSet.yonedaEquiv e)))
    (hy : P (E.δ 0 (SSet.yonedaEquiv e))) :
    edgeLift P e hx hy ≫ (TermFam.full P).ι = e := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (edgeLift P e hx hy) =
      (⟨SSet.yonedaEquiv e, edge_mem_full P e hx hy⟩ :
        (TermFam.full P : SSet.{u}) _⦋1⦌) := Equiv.apply_symm_apply _ _
  exact congrArg Subtype.val h

theorem coCartesianFibration_restrict (hp : IsCoCartesianFibration p)
    (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCoCartesian p e →
      P (E.δ 1 (SSet.yonedaEquiv e)) → P (E.δ 0 (SSet.yonedaEquiv e))) :
    IsCoCartesianFibration ((TermFam.full P).ι ≫ p) := by
  let := hp.1
  refine ⟨TermFam.full_innerFibration p P, ?_⟩
  intro e₀ x hx
  obtain ⟨e, hsrc, hbase, he⟩ := hp.2 e₀ (x ≫ (TermFam.full P).ι)
    (by simpa only [Category.assoc] using hx)
  have heP : P (E.δ 1 (SSet.yonedaEquiv e)) := by
    have heq : E.δ 1 (SSet.yonedaEquiv e) = (SSet.yonedaEquiv x).1 := by
      calc
        E.δ 1 (SSet.yonedaEquiv e) =
            SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ e) :=
          SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) e
        _ = SSet.yonedaEquiv (x ≫ (TermFam.full P).ι) :=
          congrArg SSet.yonedaEquiv hsrc
        _ = (SSet.yonedaEquiv x).1 := SSet.yonedaEquiv_comp x (TermFam.full P).ι
    rw [heq]
    exact (TermFam.mem_full_zero_iff _).1 (SSet.yonedaEquiv x).2
  let e' := edgeLift P e heP (hP e he heP)
  have he' : e' ≫ (TermFam.full P).ι = e := edgeLift_ι _ _ _ _
  refine ⟨e', ?_, ?_, isCoCartesian_restrict p P e' ?_⟩
  · rw [← cancel_mono (TermFam.full P).ι, Category.assoc, he', hsrc]
  · rw [← Category.assoc, he', hbase]
  · rwa [he']

end StableAdams.PicardGammaSpace.FullTransport
