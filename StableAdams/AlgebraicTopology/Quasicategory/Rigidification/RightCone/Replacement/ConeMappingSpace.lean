module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.EdgeInnerAnodyne
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Span
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Membership II for the right cones

* `wcontr_mr_delta1`: `Map^R_{Δ[1]}(0, 1)` is a point in every degree, hence weakly contractible;
* **`replMapR_cone`**: `Map^R_{L Rⁿ}(ℓ r0, ℓ r1)` is weakly contractible: the inner anodyne span
  `Rⁿ ← Δ[1] = Δ[1]` (`rc_edge_inner`, `wcontr_L_of_span`).
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.SectionedFibrationClassification

/-- The vertex `w` of `Δ[1]`. -/
abbrev d1v (w : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ w)

lemma mr_d1_val {k : ℕ} (σ : (MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1)).obj (op ⦋k⦌))
    (i : Fin (k + 2)) : (σ.1 : (Δ[1] : SSet.{u}) _⦋k + 1⦌) i =
      if i = Fin.last (k + 1) then 1 else 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [ite_eq_left rfl]
    have h := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ => v 0) σ.2.2
    exact h
  | cast i =>
    rw [ite_eq_right (Fin.castSucc_ne_last i)]
    have h := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋k⦌ => v i) σ.2.1
    change (σ.1 : (Δ[1] : SSet.{u}) _⦋k + 1⦌) ((Fin.last _).succAbove i) = _ at h
    rw [Fin.succAbove_last] at h
    exact h

instance mr_d1_subsingleton (k : ℕ) :
    Subsingleton ((MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1)).obj (op ⦋k⦌)) :=
  ⟨fun σ σ' => Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by rw [mr_d1_val, mr_d1_val])⟩

/-- The unique simplex of `Map^R_{Δ[1]}(0, 1)` in degree `k`. -/
def mrPt (k : ℕ) : (MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1)).obj (op ⦋k⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (extT (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)), by
    constructor
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (extT (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)).toOrderHom ((Fin.last _).succAbove i) = 0
      rw [Fin.succAbove_last, extT_castSucc]
      rfl
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (extT (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0)).toOrderHom (Fin.last _) = 1
      rw [extT_last]
      rfl⟩

/-- **`Map^R_{Δ[1]}(0, 1)` is weakly contractible.** -/
theorem wcontr_mr_delta1 : WContr (MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1)) := by
  have : IsIso (toPt (MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1))) := by
    have : ∀ U, IsIso ((toPt (MR (Δ[1] : SSet.{u}) (d1v 0) (d1v 1))).app U) := fun U => by
      obtain ⟨k⟩ := U
      induction k using SimplexCategory.rec with
      | _ k =>
      refine (isIso_iff_bijective _).2 ⟨fun σ σ' _ => Subsingleton.elim σ σ', fun z => ?_⟩
      exact ⟨mrPt k, @Subsingleton.elim _ (stdSimplex_zero_subsingleton _) _ _⟩
    exact NatIso.isIso_of_isIso_app _
  exact SSetW.isWeakEquivalence_of_isIso _

/-- **Membership II at level one for the right cones.** -/
theorem replMapR_cone (n : ℕ) : WContr (SM Lq.{u} ℓq (.coneI n, 1)) := by
  have h := wcontr_L_of_span (Y := RC.{u} n) (rcEdge n) (𝟙 _) (rc_edge_inner n)
    (innerAnodyneExtensions.of_isIso _) (d1v 0) (d1v 1) wcontr_mr_delta1
  rw [rcEdge_r0, rcEdge_r1] at h
  exact h

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
