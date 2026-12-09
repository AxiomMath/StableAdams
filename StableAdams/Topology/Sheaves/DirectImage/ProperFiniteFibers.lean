module

public import StableAdams.Topology.Sheaves.Leray.SingularPushforwardExact
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapStalkVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.AcyclicNeighborhood
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalkwise vanishing of higher direct images for proper maps with finite fibres

For a proper continuous map `π : X ⟶ Y` with finite fibres into
a metric space, from a Hausdorff space with arbitrarily small acyclic open neighbourhoods, all higher direct
images vanish stalkwise (`LocVanish π k n` for every `n`, from `proper_base_germ_zero` applied over each
open of the base). For a finite `ℂ`-algebra map `G : ℂ[x₁,…,x_d] → A` this applies to the coordinate map
`coordMapHom G : AffPt A ⟶ ℂ^d`.

* **`locVanish_of_proper_finite`**;
* `coordMapHom`, **`finite_locVanish`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- **Proper maps with finite fibres have stalkwise vanishing higher direct images.** -/
theorem locVanish_of_proper_finite (k : Type) [Field k] {X : TopCat.{0}} [T2Space X] {M : Type} [MetricSpace M]
    (π : X ⟶ TopCat.of M) (hπ : IsProperMap π) (hfin : ∀ y, (π ⁻¹' {y}).Finite)
    (hac : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ (n : ℕ) (c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1)), c' = 0) (n : ℕ) :
    LocVanish π k n := by
  intro V y hy c
  let T : TopCat.{0} := TopCat.of ((Opens.map π).obj V)
  let π' : T → V := fun x => ⟨π x.1, x.2⟩
  have hπ' : IsProperMap π' := hπ.restrictPreimage (V : Set M)
  have hfin' : ∀ z : V, (π' ⁻¹' {z}).Finite := fun z =>
    ((hfin z.1).preimage Subtype.val_injective.injOn).subset fun x hx => by
      have : π' x = z := hx
      exact congrArg Subtype.val this
  have hac' : ∀ (x : T) (O : Set T), IsOpen O → x ∈ O → ∃ N : Set T, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ (n : ℕ) (c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1)), c' = 0 := by
    intro x O hO hxO
    obtain ⟨O₀, hO₀, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨N, hN, hxN, hNO, hNac⟩ := hac x.1 (O₀ ∩ ((Opens.map π).obj V : Set X))
      (hO₀.inter ((Opens.map π).obj V).isOpen) ⟨hxO, x.2⟩
    refine ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, hxN, fun z hz => (hNO hz).1, fun n c' => ?_⟩
    let e : (Subtype.val ⁻¹' N : Set T) ≃ₜ N :=
      { toFun := fun z => ⟨(show ((Opens.map π).obj V) from z.1).1, z.2⟩
        invFun := fun z => ⟨⟨z.1, (hNO z.2).2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact constCoh_eq_zero_of_homeo k e (n + 1) (hNac n) c'
  have : T2Space T := inferInstanceAs (T2Space (Subtype _))
  obtain ⟨ε, hε, h0⟩ := proper_base_germ_zero k (T := T) π' hπ' hfin' hac' ⟨y, hy⟩ c
  let W : Opens (TopCat.of M) := V ⊓ ⟨Metric.ball y ε, Metric.isOpen_ball⟩
  refine ⟨W, inf_le_left, ⟨hy, Metric.mem_ball_self hε⟩, ?_⟩
  let e : TopCat.of ((Opens.map π).obj W) ≅ TopCat.of (π' ⁻¹' Metric.ball (⟨y, hy⟩ : V) ε) :=
    TopCat.isoOfHomeo
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        invFun := fun z => ⟨(show ((Opens.map π).obj V) from z.1).1, (show ((Opens.map π).obj V) from z.1).2, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hfac : inclOp ((Opens.map π).map (homOfLE (inf_le_left : W ≤ V))) =
      e.hom ≫ inclU (π' ⁻¹' Metric.ball (⟨y, hy⟩ : V) ε) := rfl
  rw [hfac, Functor.map_comp, ConstCoh.Hmap_comp_apply, h0, map_zero]

variable {A : Type} [CommRing A] [Algebra ℂ A] {d : ℕ} (G : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)

/-- The coordinate map of a presentation as a map of spaces. -/
def coordMapHom : TopCat.of (AffPt A) ⟶ TopCat.of (Fin d → ℂ) := TopCat.ofHom ⟨AffPt.coordMap G, continuous_coordMap⟩

/-- **Finite projections have stalkwise vanishing higher direct images.** -/
theorem finite_locVanish (k : Type) [Field k] (hG : (G : MvPolynomial (Fin d) ℂ →+* A).Finite) (n : ℕ) :
    LocVanish (coordMapHom G) k n := by
  have : Algebra.FiniteType ℂ A := finiteType_of_finite hG
  have : T2Space (TopCat.of (AffPt A)) := AffPt.isEmbedding_eval.t2Space
  exact locVanish_of_proper_finite k (coordMapHom G) (isProperMap_coordMap hG) (fun z => finite_fibre_coordMap hG z)
    (fun x O hO hxO => exists_acyclic_open_nbhd k x O hO hxO) n

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
