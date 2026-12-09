/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Germ
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killing classes of `i_* F` through the preimage of a closed subset

Let `S ⊆ X` be closed, with inclusion `i : S ⟶ X`, and `g : Y' ⟶ X` any continuous map. The preimage `g⁻¹ S ⊆ Y'`
with its inclusion `i'` and the restriction `g_S : g⁻¹ S ⟶ S` forms a commutative square `i' ≫ g = g_S ≫ i`
(`preIncl`, `preMap`, `pre_w`). Its fibre reindexings are bijective (`bcFib_pre_bijective`), so the FA-B base change
`g^* i_* F ⟶ i'_* g_S^* F` is an isomorphism (`isIso_bc_pre`).

* **`closedPre_pullTop_eq_zero`**: a global class `x ∈ Hⁿ(X; i_* F)` dies along `g` as soon as the corresponding
  class `anExtEquiv x ∈ Hⁿ(S; F)` dies along `g_S`. This is `pullTop_eq_zero_of_bc` for this square.

This is the `i_*`-direction of the base dévissage: killing a class of the base with coefficients `i_* i^* R` along
an étale tower of the base reduces to killing its stratum class along the restricted tower.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
 StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y' : TopCat.{0}} (S : Set X) (g : Y' ⟶ X)

/-- The inclusion of the preimage `g⁻¹ S ⊆ Y'`. -/
abbrev preIncl : TopCat.of (g ⁻¹' S : Set Y') ⟶ Y' := zIncl (Bs := Y') (g ⁻¹' S)

/-- The restriction `g⁻¹ S ⟶ S` of `g`. -/
def preMap : TopCat.of (g ⁻¹' S : Set Y') ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun z => ⟨g z.1, z.2⟩, (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The preimage square commutes. -/
lemma pre_w : preIncl S g ≫ g = preMap S g ≫ zIncl (Bs := X) S := by
  ext z
  rfl

/-- **The fibre reindexings of the preimage square are bijective.** -/
lemma bcFib_pre_bijective (y' : Y') : Function.Bijective (bcFib (pre_w S g) y') := by
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ _
    apply Subtype.ext
    apply Subtype.ext
    exact ha.trans hb.symm
  · rintro ⟨z, hz⟩
    have hz' : g y' ∈ S := by
      have h1 : (zIncl (Bs := X) S) z = g y' := hz
      rw [← h1]
      exact z.2
    refine ⟨⟨⟨y', hz'⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hz.symm

variable {S}

/-- **The base change along the preimage square is an isomorphism.** -/
theorem isIso_bc_pre (hS : IsClosed S) (F : OSh (TopCat.of S)) : IsIso ((bc (pre_w S g)).app F) :=
  isIso_bc_app (pre_w S g) (isFiniteClosed_of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal)
    (isFiniteClosed_of_isClosedEmbedding (hS.preimage g.hom.continuous).isClosedEmbedding_subtypeVal)
    (bcFib_pre_bijective S g) F

/-- **A class of `i_* F` dies along `g` when its class on `S` dies along `g_S`.** -/
theorem closedPre_pullTop_eq_zero (hS : IsClosed S) (F : OSh (TopCat.of S)) {n : ℕ}
    (x : Ext.{0} (topFree X) ((oPush (zIncl (Bs := X) S)).obj F) n)
    (h : pullTop (preMap S g) (anExtEquiv (zIncl (Bs := X) S)
      (isFiniteClosed_of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal) F n x) = 0) :
    pullTop g x = 0 := by
  have := isIso_bc_pre g hS F
  exact pullTop_eq_zero_of_bc (pre_w S g)
    (isFiniteClosed_of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal)
    (isFiniteClosed_of_isClosedEmbedding (hS.preimage g.hom.continuous).isClosedEmbedding_subtypeVal) F x h

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
