module

public import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.HomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.GeometricSection
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan complexes: bijectivity in low degrees gives bijectivity of low homotopy groups

For a map `g : Z ⟶ C` of Kan complexes which is bijective in degrees `≤ m + 1`:

* `liftBij_of_bijective`: postcomposition with `g` is bijective on maps out of `Δ[k]`;
* **`bijective_piTop_of_bijective`**: the realization `|g|` is bijective on `π_m` at every realized
  vertex (through the Milnor unit and the singular–cubical comparison);
* **`bijective_mapπ₀_of_bijective`**: for bijectivity in degrees `≤ 1`, `g` is bijective on `π₀`
  (including the case of empty `Z`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor KanCx

namespace StableAdams.EtaleHomotopyType

namespace RealConn

open Postnikov RealizationPiZero SingularCube

variable {Z C : SSet.{u}} (g : Z ⟶ C)

/-- **Postcomposition with a degreewise bijection.** -/
lemma liftBij_of_bijective {k : ℕ} (h : Function.Bijective (g.app (op ⦋k⦌))) : LiftBij g k := by
  have e : (fun a : (Δ[k] : SSet.{u}) ⟶ Z => a ≫ g) =
      SSet.yonedaEquiv.symm ∘ g.app (op ⦋k⦌) ∘ SSet.yonedaEquiv := by
    funext a
    apply SSet.yonedaEquiv.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  change Function.Bijective (fun a : (Δ[k] : SSet.{u}) ⟶ Z => a ≫ g)
  rw [e]
  exact SSet.yonedaEquiv.symm.bijective.comp (h.comp SSet.yonedaEquiv.bijective)

variable [KanComplex Z] [KanComplex C] {g}

/-- **Low homotopy groups of a map of Kan complexes, at realized vertices.** -/
theorem bijective_piTop_of_bijective {m : ℕ}
    (h : ∀ k ≤ m + 1, Function.Bijective (g.app (op ⦋k⦌))) (z : Z _⦋0⦌) :
    Function.Bijective (homotopyGroupMap (Fin m) (SSet.toTop.map g).hom (vertex z)) := by
  rw [← Function.Bijective.of_comp_iff _ (bijective_piTopMap Z m z)]
  have e : homotopyGroupMap (Fin m) (SSet.toTop.map g).hom (vertex z) ∘ piTopMap Z m z =
      singularCubicalEquiv ∘ (KanCx.mapπ (n := m) (sSetTopAdj.unit.app _)
        ((unit_nat_vertex g z : _)) ∘ KanCx.mapπ (n := m) g rfl) := by
    funext a
    rw [Function.comp_apply, homotopyGroupMap_comp_piTopMap]
    simp only [Function.comp_apply]
    congr 1
    exact (mapπ_comp_apply _ _ rfl _ _ a).symm
  rw [e]
  refine singularCubicalEquiv.bijective.comp (Function.Bijective.comp ?_
    (bijective_mapπ_of_liftBij (fun k hk => liftBij_of_bijective g (h k hk)) z))
  exact (bijective_mapπ_iff_of_eq _ rfl _).1 (bijective_mapπ_unit m _ (g.app _ z))

/-- **`π₀` of a map of Kan complexes bijective in degrees `≤ 1`.** -/
theorem bijective_mapπ₀_of_bijective (h : ∀ k ≤ 1, Function.Bijective (g.app (op ⦋k⦌))) :
    Function.Bijective (SSet.mapπ₀ g) := by
  by_cases hZ : Nonempty (Z _⦋0⦌)
  · obtain ⟨z⟩ := hZ
    exact (bijective_mapπ_zero_iff g rfl).1
      (bijective_mapπ_of_liftBij (m := 0) (fun k hk => liftBij_of_bijective g (h k hk)) z)
  · have hb := h 0 (Nat.zero_le _)
    have e1 : IsEmpty (SSet.π₀ Z) := ⟨fun a => by
      obtain ⟨x, -⟩ := π₀.mk_surjective a
      exact hZ ⟨x⟩⟩
    have e2 : IsEmpty (SSet.π₀ C) := ⟨fun a => by
      obtain ⟨x, -⟩ := π₀.mk_surjective a
      obtain ⟨y, -⟩ := hb.2 x
      exact hZ ⟨y⟩⟩
    exact ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩

end RealConn

end StableAdams.EtaleHomotopyType
