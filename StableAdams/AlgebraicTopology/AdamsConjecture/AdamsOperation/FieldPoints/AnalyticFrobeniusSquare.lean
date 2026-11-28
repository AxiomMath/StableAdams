module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.CompletedEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystemSquares
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Endofunctor
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctorSectionMaps
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.Teichmuller
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The topological Teichmüller arrow commutes with the Adams operation on full nerves

For the integral Adams operation `psiSNHom k` of the `(S, N)` system and every full nerve `J`,
`iotaTop_psi_full` is the square `(E0F F̄_q)(ψ^k) ≫ ι^top_J = ι^top_J ≫ E0an(ψ^k)`, where
`ι^top_J = (iotaTopST E).appF J` is the topological Teichmüller arrow from the `F̄_q`-points to the
analytic sections. It follows from the square of the discrete Teichmüller arrow (`teichDiag_psi`)
and the naturality of `topNat`, through the generic lemmas `sq_paste` (pasting two commuting
squares) and `comp_ofNatTrans_sq`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (k : ℕ) (hk : 0 < k)

/-- Pasting two commuting squares (generic). -/
lemma sq_paste {𝒞 : Type*} [Category 𝒞] {A₁ A₂ A₃ B₁ B₂ B₃ : 𝒞} {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} {h : A₃ ⟶ B₃}
    {t : A₁ ⟶ A₂} {t' : B₁ ⟶ B₂} {u : A₂ ⟶ A₃} {u' : B₂ ⟶ B₃} (h₁ : f ≫ t' = t ≫ g) (h₂ : g ≫ u' = u ≫ h) :
    f ≫ (t' ≫ u') = (t ≫ u) ≫ h := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

omit [Fact p.Prime] in
/-- Composing a structurally natural family with a natural transformation preserves a commuting square with a map of
full nerves (generic). -/
lemma comp_ofNatTrans_sq {P : GradedPermCat (Over ZB)} {C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB)}
    {hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)}
    {hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)} {hpt : P.BasepointFixed}
    {E0 E1 E2 : C.FullSubcategory ⥤ SSet.{0}} (α : StructTrans C hD hR hpt E0 E1) (β : E1 ⟶ E2) {n : ℕ}
    (J : Fin n → ℕ) (g : fullC P C hD J ⟶ fullC P C hD J) (ha : E0.map g ≫ α.appF J = α.appF J ≫ E1.map g) :
    E0.map g ≫ (α.comp (StructTrans.ofNatTrans β)).appF J = (α.comp (StructTrans.ofNatTrans β)).appF J ≫ E2.map g :=
  sq_paste ha (β.naturality g)

omit [Fact p.Prime] in
lemma iotaTop_psi_full {n : ℕ} (J : Fin n → ℕ) :
    (E0F (Fqbar q)).map (homFCC CT hDG hDG (psiSNHom k hk) J) ≫ (iotaTopST E).appF J =
      (iotaTopST E).appF J ≫ E0an.map (homFCC CT hDG hDG (psiSNHom k hk) J) :=
  by
  have h' : (E0F (Fqbar q)).map (homFCC CT hDG hDG (psiSNHom k hk) J) ≫ (teichST E).appF J =
      (teichST E).appF J ≫ (E0F ℂ).map (homFCC CT hDG hDG (psiSNHom k hk) J) := (teichDiag_psi E k hk J).symm
  have h3 := comp_ofNatTrans_sq (teichST E) topNat J (homFCC CT hDG hDG (psiSNHom k hk) J) h'
  exact h3

end StableAdams.ArithmeticFractureSquare.PointNerve
