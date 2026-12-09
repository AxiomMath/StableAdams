module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HurewiczSurjective
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.FirstCodegeneracy
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.CellPullback
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coface `d⁰` of the rational affine resolution

Let `Y` be a simplicial set with a vertex `y₀`, `ZQ Y = resolution A_ℚ Y` and `LQ Y y₀ = Lres Y y₀`
its linear structure.

* `exists_edge_of_iso`: in a simplicial set isomorphic to the underlying simplicial set of a
  simplicial module with `H_0 = 0`, any two vertices are joined by an edge;
* `resolution_δ_zero`: `d⁰ : Z⁰ ⟶ Z¹` is the unit `η : A Y ⟶ A (A Y)`;
* **`resolution_δ_zero_comp`**: `d⁰` followed by the translation of `L` is `jW (A Y) η(y₀)`,
  `w ↦ [w] - [η y₀]` (`jQ`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.SphereDegree

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Edges in a connected simplicial module -/

/-- In a simplicial module with `H_0 = 0`, every vertex is joined to every other by an edge; the
same holds in any simplicial set isomorphic to it. -/
theorem exists_edge_of_iso {R : Type u} [CommRing R] {K : SSet.{u}}
    {G : SimplicialObject (ModuleCat.{u} R)} (e : K ≅ UM G)
    (hG : Subsingleton ((moore G).homology 0)) (x₀ y : K _⦋0⦌) :
    ∃ γ : K _⦋1⦌, K.δ 1 γ = x₀ ∧ K.δ 0 γ = y := by
  set a := e.hom.app _ x₀
  set b := e.hom.app _ y
  obtain ⟨κ, hκ1, hκ0⟩ := (StableRange.subsingleton_homology_zero_iff (G := G)).1 hG (b - a)
  let γ' : G _⦋1⦌ := (G.σ 0).hom a + κ
  have h1 : (G.δ 1).hom γ' = a := by
    change (G.δ 1).hom ((G.σ 0).hom a + κ) = a
    rw [map_add, hκ1, add_zero]
    exact SSet.δ_comp_σ_succ_apply (S := UM G) 0 a
  have h0 : (G.δ 0).hom γ' = b := by
    change (G.δ 0).hom ((G.σ 0).hom a + κ) = b
    rw [map_add, hκ0]
    have : (G.δ 0).hom ((G.σ 0).hom a) = a := SSet.δ_comp_σ_self_apply (S := UM G) 0 a
    rw [this, add_sub_cancel]
  have hinv : ∀ z : K _⦋0⦌, e.inv.app _ (e.hom.app _ z) = z := fun z =>
    congrArg (fun f => f.app _ z) e.hom_inv_id
  refine ⟨e.inv.app _ γ', ?_, ?_⟩
  · rw [show K.δ 1 (e.inv.app _ γ') = e.inv.app _ ((UM G).δ 1 γ') from
      (sset_naturality_apply e.inv _ γ').symm]
    change e.inv.app _ ((G.δ 1).hom γ') = x₀
    rw [h1, hinv]
  · rw [show K.δ 0 (e.inv.app _ γ') = e.inv.app _ ((UM G).δ 0 γ') from
      (sset_naturality_apply e.inv _ γ').symm]
    change e.inv.app _ ((G.δ 0).hom γ') = y
    rw [h0, hinv]

/-! ### The coface `d⁰` of the affine resolution -/

section Resolution

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌)

/-- The cosimplicial object `Z = C^•_{A_ℚ} Y`. -/
abbrev ZQ : CosimplicialObject SSet.{u} := resolution (simplicialMonad Qu.{u}) Y

/-- Its linear structure. -/
abbrev LQ : Reedy.LinearStructure Qu.{u} (ZQ Y) := Lres (R := Qu.{u}) Y y₀

/-- The base point `η(y₀)` of `Z⁰ = A_ℚ Y`. -/
abbrev w₀Q : (ZQ Y).obj ⦋0⦌ _⦋0⦌ := bp Qu.{u} Y y₀ 1 (op ⦋0⦌)

lemma resolution_δ_zero : (ZQ Y).δ (0 : Fin 2) = (simplicialMonad Qu.{u}).η.app ((ZQ Y).obj ⦋0⦌) := by
  change wordMap (simplicialMonad Qu.{u}) Y 1 2 (SimplexCategory.δ (0 : Fin 2)).toOrderHom _ = _
  rw [wordMap_of_forall_ne (simplicialMonad Qu.{u}) Y _ _ (fun i => by
    fin_cases i; decide)]
  rw [wordMap_congr (simplicialMonad Qu.{u}) Y (f' := id) (funext fun i => by fin_cases i; rfl) _
    monotone_id, wordMap_id, Category.id_comp]
  rfl

lemma pt_w₀Q (n : SimplexCategoryᵒᵖ) : AffineFree.pt ((ZQ Y).obj ⦋0⦌) (w₀Q Y y₀) n =
    bp Qu.{u} Y y₀ 1 n :=
  bp_map Qu.{u} Y y₀ 1 _

/-- `jW` with the codomain of the linear structure. -/
abbrev jQ : (ZQ Y).obj ⦋0⦌ ⟶ UM ((LQ Y y₀).M 1) := jW ((ZQ Y).obj ⦋0⦌) (w₀Q Y y₀)

/-- **`d⁰` followed by the translation is `w ↦ [w] - [η y₀]`.** -/
theorem resolution_δ_zero_comp :
    (ZQ Y).δ (0 : Fin 2) ≫ ((LQ Y y₀).e 1).inv = jQ Y y₀ := by
  rw [Iso.comp_inv_eq]
  ext n w
  apply Subtype.ext
  rw [resolution_δ_zero]
  let w' : (pw (simplicialMonad Qu.{u}) 1 Y).obj n := w
  change (Finsupp.single w' 1 : (pw (simplicialMonad Qu.{u}) 1 Y).obj n →₀ Qu.{u}) =
    ((jQ Y y₀).app n w).1 + Finsupp.single (bp Qu.{u} Y y₀ 1 n) 1
  have h1 : ((jQ Y y₀).app n w).1 =
      (Finsupp.single w' 1 - Finsupp.single (bp Qu.{u} Y y₀ 1 n) (1 : Qu.{u}) :
        (pw (simplicialMonad Qu.{u}) 1 Y).obj n →₀ Qu.{u}) := by
    rw [← pt_w₀Q]; rfl
  rw [h1]
  exact (sub_add_cancel _ _).symm

end Resolution

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
