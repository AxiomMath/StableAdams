module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LoopShift
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tools for the long exact sequences of the killing tower

* `subsingleton_π₀_of_contraction`: a simplicial set with a homotopy from a constant map to the
  identity has one component; `subsingleton_π₀_P0`: so does `U(P0 N)`;
* `subsingleton_π_U`, `subsingleton_π_P0`: homotopy groups of underlying simplicial sets of
  simplicial modules in terms of Moore homology;
* `connecting_bijective_pos`: the connecting map of a Kan fibration whose total space has trivial
  positive-degree homotopy groups is bijective in positive degrees;
* `subsingleton_π_of_basepoint`: in a Kan complex with one component, triviality of `π_{n+1}`
  does not depend on the base vertex (through geometric realization).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet SSet.modelCategoryQuillen

lemma stdSimplex_δ_one_eq_const : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma stdSimplex_δ_zero_eq_const : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
    SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- **A contraction gives one component.** -/
theorem subsingleton_π₀_of_contraction {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ X) (c : X _⦋0⦌)
    (h0 : ι₀ ≫ H = SSet.const c) (h1 : ι₁ ≫ H = 𝟙 X) : Subsingleton X.π₀ := by
  suffices key : ∀ x : X _⦋0⦌, π₀.mk c = π₀.mk x by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    rw [← key x, ← key y]
  intro x
  let σ : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const x) (𝟙 _) ≫ H
  have hs1 : stdSimplex.δ 1 ≫ σ = SSet.const c := by
    have : stdSimplex.δ 1 ≫ (lift (SSet.const x) (𝟙 _) : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1]) =
        SSet.const x ≫ ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex_δ_one_eq_const, Category.assoc, ι₀_snd,
          SSet.comp_const]
    rw [← Category.assoc, this, Category.assoc, h0, SSet.comp_const]
  have hs0 : stdSimplex.δ 0 ≫ σ = SSet.const x := by
    have : stdSimplex.δ 0 ≫ (lift (SSet.const x) (𝟙 _) : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1]) =
        SSet.const x ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex_δ_zero_eq_const, Category.assoc, ι₁_snd,
          SSet.comp_const]
    rw [← Category.assoc, this, Category.assoc, h1, Category.comp_id]
  have e := Edge.mk' (yonedaEquiv σ)
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hs1, hs0,
    yonedaEquiv_const, yonedaEquiv_const] at e
  exact π₀.sound e

/-- **The based paths have one component.** -/
theorem subsingleton_π₀_P0 {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R)) :
    Subsingleton (StableAdams.ArithmeticFractureSquare.SimplicialModel.U (P0 N)).π₀ :=
  subsingleton_π₀_of_contraction (contrH N) _ (contrH_zero N) (contrH_one N)

/-- Positive-degree homotopy of a simplicial module from Moore homology. -/
lemma subsingleton_π_U_of {R : Type u} [Ring R] (G : SimplicialObject (ModuleCat.{u} R)) (m : ℕ)
    (h : Subsingleton ((moore G).homology (m + 1))) (a : (StableAdams.ArithmeticFractureSquare.SimplicialModel.U G) _⦋0⦌) :
    Subsingleton (KanCx.π (StableAdams.ArithmeticFractureSquare.SimplicialModel.U G) (m + 1) a) :=
  (vertexEquiv G m a).injective.subsingleton

/-- `U(P0 N)` has trivial positive-degree homotopy groups. -/
lemma subsingleton_π_P0 {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R)) (m : ℕ)
    (a : (StableAdams.ArithmeticFractureSquare.SimplicialModel.U (P0 N)) _⦋0⦌) :
    Subsingleton (KanCx.π (StableAdams.ArithmeticFractureSquare.SimplicialModel.U (P0 N)) (m + 1) a) :=
  subsingleton_π_U_of _ m (StageTwo.subsingleton_moore_P0 N (m + 1) (by omega)) a

section Connecting

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex E] [KanComplex B] (e : E _⦋0⦌)

/-- **The connecting map is bijective in positive degrees** when the positive-degree homotopy groups
of the total space vanish. -/
theorem connecting_bijective_pos (h : ∀ k, Subsingleton (KanCx.π E (k + 1) e)) (m : ℕ) :
    Function.Bijective (connecting p e (m + 1)) := by
  refine ⟨?_, fun y => (mapπ_ι_eq_one_iff y).1 ((h m).elim _ _)⟩
  refine (injective_iff_map_eq_one (connectingHom (e := e) (p := p) m)).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (connecting_eq_one_iff x).1 hx
  rw [(h (m + 1)).elim z 1, KanCx.mapπ_one]

end Connecting

/-- **Basepoint independence of the triviality of `π_{n+1}`.** -/
theorem subsingleton_π_of_basepoint {X : SSet.{u}} [KanComplex X] (h0 : Subsingleton X.π₀)
    (x y : X _⦋0⦌) (n : ℕ) (h : Subsingleton (KanCx.π X (n + 1) x)) :
    Subsingleton (KanCx.π X (n + 1) y) := by
  have := pathConnectedSpace_realization x h0
  have h1 : Subsingleton (HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj X) (realPt X x)) :=
    (realPiMulEquiv X x n).symm.injective.subsingleton
  have h2 : Subsingleton (HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj X) (realPt X y)) :=
    (StableAdams.ArithmeticFractureSquare.Serre.basepointChange
      (PathConnectedSpace.somePath (realPt X x) (realPt X y)) (n + 1)).symm.injective.subsingleton
  exact (realPiMulEquiv X y n).injective.subsingleton

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
