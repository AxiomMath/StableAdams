module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquareFibers
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerConnectivity
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrations surjective on `π₀` are surjective on vertices

* `exists_lift_tgt`, `exists_lift_src`: a vertex over one end of an edge of the base has a lift over
  the other end (lift along the anodyne `ι₀`, resp. `ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]`);
* **`surjective_vertex_of_fibration`**: a Kan fibration whose induced map on `π₀` is surjective is
  surjective on vertices;
* **`surjective_vertex_totSSucc_Qu`**: the vertex map of `Tot_{s+1} Z ⟶ Tot_s Z` is surjective for the
  `Qu`-resolution `Z` of a simplicial set with `H_k(X; Qu) = 0` for `k ≤ c`, `1 ≤ c`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]

lemma δ_one_eq_const : (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext k : 3
  fin_cases k
  rfl

lemma δ_zero_eq_const : (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext k : 3
  fin_cases k
  rfl

/-- The value of `ι_i ≫ snd ≫ e` at the generator: the face of `e` at the vertex `i`. -/
lemma yonedaEquiv_ι_snd (e : B _⦋1⦌) :
    yonedaEquiv (ι₀ ≫ snd _ _ ≫ yonedaEquiv.symm e : Δ[0] ⟶ B) = B.δ 1 e ∧
      yonedaEquiv (ι₁ ≫ snd _ _ ≫ yonedaEquiv.symm e : Δ[0] ⟶ B) = B.δ 0 e := by
  refine ⟨?_, ?_⟩
  · change B.map (stdSimplex.objEquiv ((ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1]).app _
      (yonedaEquiv (𝟙 _)))).op e = B.map (SimplexCategory.δ 1).op e
    congr 3
    rw [δ_one_eq_const]
    rfl
  · change B.map (stdSimplex.objEquiv ((ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1]).app _
      (yonedaEquiv (𝟙 _)))).op e = B.map (SimplexCategory.δ 0).op e
    congr 3
    rw [δ_zero_eq_const]
    rfl

include p in
/-- **Lifting a vertex along an edge, forwards.** -/
theorem exists_lift_tgt (e : B _⦋1⦌) (x : E _⦋0⦌) (hx : p.app _ x = B.δ 1 e) :
    ∃ x' : E _⦋0⦌, p.app _ x' = B.δ 0 e := by
  have sq : CommSq (yonedaEquiv.symm x) ι₀ p (snd _ _ ≫ yonedaEquiv.symm e) := ⟨by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    exact ((yonedaEquiv_ι_snd e).1).symm⟩
  have : HasLiftingProperty (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) p :=
    anodyneExtensions_ι₀ _ _ (mem_fibrations p)
  refine ⟨yonedaEquiv (ι₁ ≫ sq.lift), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, sq.fac_right]
  exact (yonedaEquiv_ι_snd e).2

include p in
/-- **Lifting a vertex along an edge, backwards.** -/
theorem exists_lift_src (e : B _⦋1⦌) (x : E _⦋0⦌) (hx : p.app _ x = B.δ 0 e) :
    ∃ x' : E _⦋0⦌, p.app _ x' = B.δ 1 e := by
  have sq : CommSq (yonedaEquiv.symm x) ι₁ p (snd _ _ ≫ yonedaEquiv.symm e) := ⟨by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    exact ((yonedaEquiv_ι_snd e).2).symm⟩
  have : HasLiftingProperty (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) p :=
    anodyneExtensions_ι₁ _ _ (mem_fibrations p)
  refine ⟨yonedaEquiv (ι₀ ≫ sq.lift), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, sq.fac_right]
  exact (yonedaEquiv_ι_snd e).1

include p in
/-- Liftability of a vertex is invariant under the generated equivalence of `π₀`. -/
theorem lift_of_eqvGen {y y' : B _⦋0⦌} (h : Relation.EqvGen π₀Rel y y') :
    (∃ x, p.app _ x = y) ↔ (∃ x, p.app _ x = y') := by
  induction h with
  | rel a b hab =>
    obtain ⟨ed⟩ := hab
    constructor
    · rintro ⟨x, hx⟩
      rw [← ed.tgt_eq]
      exact exists_lift_tgt p ed.edge x (hx.trans ed.src_eq.symm)
    · rintro ⟨x, hx⟩
      rw [← ed.src_eq]
      exact exists_lift_src p ed.edge x (hx.trans ed.tgt_eq.symm)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include p in
/-- **A fibration surjective on `π₀` is surjective on vertices.** -/
theorem surjective_vertex_of_fibration (h : Function.Surjective (mapπ₀ p)) :
    Function.Surjective (p.app (op ⦋0⦌)) := by
  intro y
  obtain ⟨c, hc⟩ := h (π₀.mk y)
  induction c using π₀.rec with
  | mk x =>
  rw [mapπ₀_mk, π₀.mk_eq_mk_iff] at hc
  exact (lift_of_eqvGen p hc).1 ⟨x, rfl⟩

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKCoefficient
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized in
/-- **The vertex map of `Tot_{s+1} Z ⟶ Tot_s Z` is surjective** for the `Qu`-resolution. -/
theorem surjective_vertex_totSSucc_Qu (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} X)).homology k)) (s : ℕ) :
    Function.Surjective
      (((totSSucc s).app (resolution (simplicialMonad Qu.{u}) X)).app (op ⦋0⦌)) := by
  let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) (s + 1)
  let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) s
  have hF := (totSSucc_fibration (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) s).2
  exact surjective_vertex_of_fibration _ (isConnectedMap_totSSucc_Qu X x₀ c hc hX s).surjective_π₀

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-- **The stage fibre map is bijective over every vertex** once `Tot_{t+2} Z ⟶ Tot_{t+1} Z` is
surjective on vertices. -/
theorem stage_fibre_bijective_of_surj {R : Type u} [CommRing R] {Z : CosimplicialObject SSet.{u}}
    (L : LinearStructure R Z) (t : ℕ)
    (hsurj : Function.Surjective (((totSSucc (t + 1)).app Z).app (Opposite.op ⦋0⦌)))
    (y : ((TotS (t + 1)).obj Z) _⦋0⦌) (y' : (UM (relMod (normS L (t + 1)) t)) _⦋0⦌)
    (hy : (stageBot L t).app _ y = y') (r : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibreMapOverBase ((totSSucc (t + 1)).app Z)
      (Umap (hornRes (normS L (t + 1)) t)) (stageTop L t) (stageBot L t) (stage_square_comm L t)
      y y' hy).app r) := by
  obtain ⟨x₀, hx₀⟩ := hsurj y
  exact stage_fibre_bijective L t y x₀ hx₀ y' hy r

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
