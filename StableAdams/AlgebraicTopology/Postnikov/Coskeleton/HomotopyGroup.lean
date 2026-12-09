module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bijectivity on homotopy groups from lifting of simplices

For a map `u : Z ⟶ C` of Kan complexes, `LiftBij u k` says that postcomposition with `u` is
bijective on maps out of `Δ[k]`.

* `exists_ptLift`, `nonempty_relStruct₀_lift`: pointed simplices, and homotopies between them
  (`RelStruct₀`), lift through `u`;
* `bijective_mapπ_of_liftBij`: if `LiftBij u k` holds for all `k ≤ m + 1`, then `u` is bijective on
  `π_m` at every vertex.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory
 KanCx

namespace StableAdams.EtaleHomotopyType

namespace Postnikov

variable {Z C : SSet.{u}} [KanComplex Z] [KanComplex C] (u : Z ⟶ C)

/-- Postcomposition with `u` is bijective on maps out of `Δ[k]`. -/
def LiftBij (k : ℕ) : Prop := Function.Bijective (fun g : (Δ[k] : SSet.{u}) ⟶ Z => g ≫ u)

variable {u}

lemma liftBij_inj {k : ℕ} (h : LiftBij u k) {a b : (Δ[k] : SSet.{u}) ⟶ Z} (hab : a ≫ u = b ≫ u) :
    a = b := h.1 hab

/-- Lifting pointed simplices through `u`. -/
lemma exists_ptLift {m : ℕ} {z : Z _⦋0⦌} (hm : LiftBij u m)
    (hm' : ∀ m', m = m' + 1 → LiftBij u m') (p : C.PtSimplex m (u.app _ z)) :
    ∃ p' : Z.PtSimplex m z, KanCx.push u rfl p' = p := by
  obtain ⟨g, hg⟩ := hm.2 p.map
  replace hg : g ≫ u = p.map := hg
  obtain _ | m' := m
  · refine ⟨⟨g, boundary.hom_ext₀⟩, ?_⟩
    ext1
    exact hg
  · have hf : ∀ j, stdSimplex.δ j ≫ g = SSet.const z := fun j => by
      apply liftBij_inj (hm' m' rfl)
      change (stdSimplex.δ j ≫ g) ≫ u = SSet.const z ≫ u
      rw [Category.assoc, hg, PtSimplex.δ_map, const_comp]
    refine ⟨KanCx.Mul.ptMk z g hf, ?_⟩
    ext1
    exact hg

/-- Lifting the homotopy relation through `u`. -/
lemma nonempty_relStruct₀_lift {m : ℕ} {z : Z _⦋0⦌} (hm : LiftBij u m) (hm1 : LiftBij u (m + 1))
    {p q : Z.PtSimplex m z} (r : RelStruct₀ (KanCx.push u rfl p) (KanCx.push u rfl q)) :
    Nonempty (RelStruct₀ p q) := by
  obtain ⟨g, hg⟩ := hm1.2 r.map
  replace hg : g ≫ u = r.map := hg
  refine ⟨SSet.PtSimplex.RelStruct.mk g ?_ ?_ ?_ ?_⟩
  · apply liftBij_inj hm
    change (stdSimplex.δ (0 : Fin (m + 1)).castSucc ≫ g) ≫ u = p.map ≫ u
    rw [Category.assoc, hg, r.δ_castSucc_map]
    rfl
  · apply liftBij_inj hm
    change (stdSimplex.δ (0 : Fin (m + 1)).succ ≫ g) ≫ u = q.map ≫ u
    rw [Category.assoc, hg, r.δ_succ_map]
    rfl
  · intro j hj
    exact absurd hj (by simp)
  · intro j hj
    apply liftBij_inj hm
    rw [Category.assoc, hg, r.δ_map_of_gt j hj, const_comp]

/-- **Bijectivity on `π_m` from lifting in degrees `≤ m + 1`.** -/
theorem bijective_mapπ_of_liftBij {m : ℕ} (h : ∀ k ≤ m + 1, LiftBij u k) (z : Z _⦋0⦌) :
    Function.Bijective (KanCx.mapπ (n := m) u (rfl : u.app _ z = u.app _ z)) := by
  have hm := h m (by lia)
  have hm1 := h (m + 1) le_rfl
  have hm' : ∀ m', m = m' + 1 → LiftBij u m' := fun m' e => h m' (by lia)
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨p, rfl⟩ := π.mk_surjective a
    obtain ⟨q, rfl⟩ := π.mk_surjective b
    rw [mapπ_mk, mapπ_mk, π.mk_eq_mk_iff] at hab
    obtain ⟨r⟩ := hab
    exact (π.mk_eq_mk_iff).2 (nonempty_relStruct₀_lift hm hm1 r)
  · obtain ⟨q, rfl⟩ := π.mk_surjective c
    obtain ⟨p, hp⟩ := exists_ptLift hm hm' q
    exact ⟨π.mk p, by rw [mapπ_mk, hp]⟩

end Postnikov

end StableAdams.EtaleHomotopyType
