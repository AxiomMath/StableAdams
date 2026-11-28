module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyDegreeThree
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Trivialization
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.UniformBound
import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.VertexSurjective
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the stages of the Tot tower

For the `Qu`-resolution `Z` of a simplicial set `Y` with `H_k(Y; Qu) = 0` for `k ≤ c`, `1 ≤ c`:

* `exists_edge_of_subsingleton_π₀`: in a Kan complex with one component any two vertices are joined
  by an edge;
* `isIso_nH_of_bijective`: degreewise bijections induce isomorphisms on normalized homology;
* `totS_connected_Qu`: every `Tot_s Z` has a vertex, one component, and `π_k = 0` for `1 ≤ k ≤ c`;
* `subsingleton_homology_totS_Qu`: `H_a(Tot_s Z; M) = 0` for `1 ≤ a ≤ c`.

This is a statement for `ULift ℚ` coefficients (characteristic zero); it is not claimed hR-only.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Reedy

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Generic lemmas -/

open StableAdams.GammaSpaceHomotopyTheory.Models.Riou in
/-- **In a Kan complex with one component, any two vertices are joined by an edge.** -/
theorem exists_edge_of_subsingleton_π₀ {K : SSet.{u}} [KanComplex K] (h : Subsingleton K.π₀)
    (x y : K _⦋0⦌) : ∃ γ : K _⦋1⦌, K.δ 1 γ = x ∧ K.δ 0 γ = y := by
  have key : ∀ a b : K _⦋0⦌, Relation.EqvGen π₀Rel a b →
      Nonempty (StableAdams.GammaSpaceHomotopyTheory.Models.Riou.FundamentalGroupoid.Edge (⟨a⟩ : StableAdams.GammaSpaceHomotopyTheory.Models.Riou.FundamentalGroupoid K) ⟨b⟩) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨ed⟩ := hr
      exact ⟨StableAdams.GammaSpaceHomotopyTheory.Models.Riou.FundamentalGroupoid.Edge.mk (SSet.yonedaEquiv.symm ed.edge)
        (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, ed.src_eq, yonedaEquiv_symm_zero])
        (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, ed.tgt_eq, yonedaEquiv_symm_zero])⟩
    | refl a => exact ⟨StableAdams.GammaSpaceHomotopyTheory.Models.Riou.FundamentalGroupoid.Edge.id _⟩
    | symm a b _ ih => exact ⟨ih.some.inv⟩
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.some.comp ih₂.some⟩
  obtain ⟨p⟩ := key x y ((π₀.mk_eq_mk_iff x y).1 (Subsingleton.elim _ _))
  refine ⟨SSet.yonedaEquiv p.map, ?_, ?_⟩
  · have h₀ := p.comm₀
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p.map, stdSimplex.δ_comp_yonedaEquiv_symm] at h₀
    have := congrArg SSet.yonedaEquiv h₀
    rwa [Equiv.apply_symm_apply, yonedaEquiv_const] at this
  · have h₁ := p.comm₁
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p.map, stdSimplex.δ_comp_yonedaEquiv_symm] at h₁
    have := congrArg SSet.yonedaEquiv h₁
    rwa [Equiv.apply_symm_apply, yonedaEquiv_const] at this

/-- Degreewise bijections induce isomorphisms on normalized homology. -/
lemma isIso_nH_of_bijective (R : Type u) [CommRing R] (b : ℕ) {K L : SSet.{u}} (f : K ⟶ L)
    (hf : ∀ r, Function.Bijective (f.app r)) : IsIso (nH R b f) := by
  have : ∀ r, IsIso (f.app r) := fun r => (isIso_iff_bijective _).2 (hf r)
  have : IsIso f := NatIso.isIso_of_isIso_app _
  exact ⟨⟨nH R b (inv f), by rw [← nH_comp, IsIso.hom_inv_id, nH_id],
    by rw [← nH_comp, IsIso.inv_hom_id, nH_id]⟩⟩

/-- `π₀` of an isomorphic simplicial set. -/
lemma subsingleton_π₀_of_iso {K L : SSet.{u}} (e : K ≅ L) (h : Subsingleton L.π₀) :
    Subsingleton K.π₀ :=
  (π₀Functor.mapIso e).toEquiv.subsingleton_congr.2 h

/-- The coefficient homology of `U G` vanishes in degrees `1 ≤ a ≤ d` when the Moore homology of
`G` vanishes in degrees `≤ d`. -/
lemma subsingleton_homology_U {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))
    (d : ℕ) (hG : ∀ k ≤ d, Subsingleton ((moore G).homology k)) (M : ModuleCat.{u} R) (a : ℕ)
    (ha1 : 1 ≤ a) (ha : a ≤ d) : Subsingleton (((UM G).chainComplex M).homology a) := by
  have := hG 0 (Nat.zero_le _)
  exact subsingleton_homology_of_connected R (d + 1) (UM G) (zeroV G)
    (piZeroEquiv G).subsingleton (fun k hk v => by
      have := hG (k + 1) (by omega)
      exact (vertexEquiv G k v).subsingleton) M a (by omega) (by omega)

/-! ### The `Qu`-resolution -/

section Qu

open StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌) {c : ℕ} (hc : 1 ≤ c)
  (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k))
include y₀ hc hY

/-- **Connectivity of every stage `Tot_s Z`**: a vertex, one component, `π_k = 0` for
`1 ≤ k ≤ c`. -/
theorem totS_connected_Qu (s : ℕ) :
    Nonempty (((TotS s).obj (ZQ Y)) _⦋0⦌) ∧ Subsingleton ((TotS s).obj (ZQ Y)).π₀ ∧
      ∀ [KanComplex ((TotS s).obj (ZQ Y))] (k : ℕ), k + 1 ≤ c → ∀ v,
        Subsingleton (KanCx.π ((TotS s).obj (ZQ Y)) (k + 1) v) := by
  induction s with
  | zero =>
    let e := tot0ModIso (LQ Y y₀)
    have hM := normalized_zero_vanishing (R := Qu.{u}) y₀ hY
    have := hM 0 (Nat.zero_le _)
    refine ⟨⟨e.inv.app _ (zeroV _)⟩, subsingleton_π₀_of_iso e (piZeroEquiv _).subsingleton,
      fun k hk v => ?_⟩
    have := hM (k + 1) hk
    have : Subsingleton (KanCx.π (UM ((LQ Y y₀).M 0)) (k + 1) (e.hom.app _ v)) :=
      (vertexEquiv _ k _).subsingleton
    exact (mapπ_bijective_of_iso e (k + 1) v).1.subsingleton
  | succ s ih =>
    obtain ⟨⟨v₀⟩, h0, hk⟩ := ih
    let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀)) (s + 1)
    let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀)) s
    have hconn := isConnectedMap_totSSucc_Qu Y y₀ c hc hY s
    obtain ⟨v₁, -⟩ := surjective_vertex_totSSucc_Qu Y y₀ c hc hY s v₀
    refine ⟨⟨v₁⟩, (hconn.injective_π₀ (by omega)).subsingleton, fun k hk' v => ?_⟩
    have := hk k hk' (((totSSucc s).app (ZQ Y)).app _ v)
    exact (hconn.bijective_π k v (by omega)).1.subsingleton

/-- **`H_a(Tot_s Z; M) = 0` for `1 ≤ a ≤ c`.** -/
theorem subsingleton_homology_totS_Qu (s : ℕ) (M : ModuleCat.{u} Qu.{u}) (a : ℕ) (ha1 : 1 ≤ a)
    (ha : a ≤ c) : Subsingleton ((((TotS s).obj (ZQ Y)).chainComplex M).homology a) := by
  let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀)) s
  obtain ⟨⟨v₀⟩, h0, hk⟩ := totS_connected_Qu Y y₀ hc hY s
  exact subsingleton_homology_of_connected Qu.{u} (c + 1) _ v₀ h0
    (fun k hk' v => hk k (by omega) v) M a (by omega) (by omega)

end Qu

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
