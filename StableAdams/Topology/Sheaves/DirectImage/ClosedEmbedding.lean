module

public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.MayerVietoris
import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisExactness
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closed embeddings have no higher direct images

Sheaf cohomology over the empty open vanishes. For a closed
embedding `i : Z ⟶ X` and any abelian sheaf `G` on `Z`, every class in `H^{n+1}(i⁻¹V; G)` dies near each point of `V`:
near a point of `Z` by local vanishing on `Z` and the subspace topology, and off `Z` because `i⁻¹` of a neighbourhood
missing the closed set `Z` is empty. Hence `R^{>0} i_* G = 0`.

* `freeOpenMap_comp`, `extRes_comp`, `sections_bot_eq_zero`, `secH_bot_eq_zero`, **`ext_bot_eq_zero`**,
  `ext_eq_zero_of_eq_bot`;
* **`extLocVanish_of_isClosedEmbedding`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section bot

variable {X : TopCat.{u}}

lemma freeOpenMap_comp {W V U : Opens X} (a : W ⟶ V) (b : V ⟶ U) :
    freeOpenMap a ≫ freeOpenMap b = freeOpenMap (a ≫ b) := by
  simp only [freeOpenMap, ← CategoryTheory.Functor.map_comp, ← Functor.whiskerRight_comp]

/-- Restriction of `Ext` classes is transitive. -/
lemma extRes_comp (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {W V U : Opens X} (h₁ : W ≤ V)
    (h₂ : V ≤ U) {m : ℕ} (c : Ext.{u} (freeOpen U) F m) : extRes h₁ (extRes h₂ c) = extRes (h₁.trans h₂) c := by
  rw [extRes, extRes, Ext.mk₀_comp_mk₀_assoc, freeOpenMap_comp]
  rfl

/-- Sections of an abelian sheaf over the empty open are zero. -/
lemma sections_bot_eq_zero (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (x : G.obj.obj (op ⊥)) :
    x = 0 := by
  have h := (TopCat.Sheaf.isTerminalOfEmpty (C := AddCommGrpCat.{u}) G).hom_ext (𝟙 _) 0
  exact ConcreteCategory.congr_hom h x

lemma secH_bot_eq_zero (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ) (n : ℕ)
    (c : secH R ⊥ (n + 1)) : c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    have hz : z = 0 := Subtype.ext (sections_bot_eq_zero (R.X (n + 1)) z.1)
    rw [hz]
    rfl

/-- **Sheaf cohomology over the empty open vanishes.** -/
theorem ext_bot_eq_zero (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (c : Ext.{u} (freeOpen (⊥ : Opens X)) G (n + 1)) : c = 0 :=
  (extSecEquiv (injRes_flasque G) (injη G) (injη_d G) (mono_injη G) (injη_exact G) (injRes_exact G) ⊥ n).injective
    ((secH_bot_eq_zero _ n _).trans (map_zero _).symm)

lemma ext_eq_zero_of_eq_bot (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) {U : Opens X}
    (hU : U = ⊥) (c : Ext.{u} (freeOpen U) G (n + 1)) : c = 0 := by
  subst hU
  exact ext_bot_eq_zero G n c

end bot

variable {Z X : TopCat.{u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
  (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})

include hi in
/-- **Closed embeddings have vanishing higher direct images**, for every abelian sheaf. -/
theorem extLocVanish_of_isClosedEmbedding (n : ℕ) : ExtLocVanish i G n := by
  intro V y hy c
  by_cases hyr : y ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hyr
    have hz : z ∈ (Opens.map i).obj V := hy
    obtain ⟨N, hNle, hzN, hN⟩ := ext_locally_zero' G _ n c z hz
    obtain ⟨t, ht, hte⟩ := hi.isInducing.isOpen_iff.1 N.isOpen
    let W : Opens X := ⟨t, ht⟩ ⊓ V
    have hzt : z ∈ i ⁻¹' t := by rw [hte]; exact hzN
    have hWN : (Opens.map i).obj W ≤ N := fun x hx => by
      have hx' : x ∈ i ⁻¹' t := hx.1
      rw [hte] at hx'
      exact hx'
    refine ⟨W, inf_le_right, ⟨hzt, hy⟩, ?_⟩
    refine (extRes_comp G hWN hNle c).symm.trans ?_
    rw [hN, extRes_zero]
  · let O : Opens X := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
    refine ⟨O ⊓ V, inf_le_right, ⟨hyr, hy⟩, ext_eq_zero_of_eq_bot G n ?_ _⟩
    refine le_bot_iff.1 fun x hx => ?_
    exact absurd ⟨x, rfl⟩ hx.1

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
