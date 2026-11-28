module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.TensorAdjunction
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor pushout-product axiom from SM7

For the generic
simplicial model convention `SimplicialModelFunctionComplex.SimplicialModelData M`, a cofibration `i : A ⟶ A'` of `M` and
a monomorphism `u : K ⟶ L` of simplicial sets, the tensor pushout product
`A ⊗ L ⊔_{A ⊗ K} A' ⊗ K ⟶ A' ⊗ L` (any `PushoutObjObj` structure `sq` for `D.tensor`, `i`, `u`)
is a cofibration, and a trivial cofibration if `i` or `u` is a weak equivalence.

By the parametrized adjunction `tensorParamAdj D : D.tensor ⊣₂ sHomFunctor M`, lifting `sq.ι`
against `p` is lifting `u` against the SM7 mapping pullback map of `i` and `p`
(`ParametrizedAdjunction.hasLiftingProperty_iff`); SM7 makes the latter a Kan fibration,
trivial when `i` or `p` is weak.

Only the tensor side is stated here; the cotensor pullback-power form is not.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.SimplicialModelData

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

/-- **The parametrized tensor adjunction** `A ⊗ K ⟶ B ≃ K ⟶ Map(A, B)`, natural in `A`. -/
noncomputable def tensorParamAdj (D : SimplicialModelData M) :
    D.tensor ⊣₂ sHomFunctor M :=
  ParametrizedAdjunction.mk' (fun A => tensorAdj D A)
    (fun {_ _} a {K} {B} g => by
      simp only [tensorAdj, Adjunction.mkOfHomEquiv_homEquiv]
      exact D.tensorEquiv_naturality_A B K a g)

attribute [local instance] KanQuillen.modelCategory

/-- Lifting the tensor pushout product against `p` is lifting `u` against the SM7 map. -/
lemma tensorPushoutProduct_hasLiftingProperty_iff (D : SimplicialModelData M) {A A' : M}
    {i : A ⟶ A'} {K L : SSet.{v}} {u : K ⟶ L} (sq : D.tensor.PushoutObjObj i u)
    {X Y : M} {p : X ⟶ Y} (sq' : (sHomFunctor M).PullbackObjObj i p) :
    HasLiftingProperty sq.ι p ↔ HasLiftingProperty u sq'.π :=
  (tensorParamAdj D).hasLiftingProperty_iff sq sq'

/-- **Tensor pushout-product axiom**: for a cofibration `i` of `M` and a monomorphism `u` of
simplicial sets, the tensor pushout product `sq.ι` is a cofibration, and a trivial cofibration
if `i` or `u` is a weak equivalence. -/
theorem tensorPushoutProduct (D : SimplicialModelData M) {A A' : M} (i : A ⟶ A')
    [Cofibration i] {K L : SSet.{v}} (u : K ⟶ L) [Mono u] (sq : D.tensor.PushoutObjObj i u) :
    Cofibration sq.ι ∧
      (WeakEquivalence i ∨ SSetW.IsWeakEquivalence u → WeakEquivalence sq.ι) := by
  constructor
  · rw [HomotopicalAlgebra.cofibration_iff, ← trivialFibrations_llp]
    intro X Y p hp
    rw [mem_trivialFibrations_iff] at hp
    obtain ⟨_, _⟩ := hp
    let sq' := Functor.PullbackObjObj.ofHasPullback (sHomFunctor M) i p
    rw [tensorPushoutProduct_hasLiftingProperty_iff D sq sq']
    obtain ⟨h1, h2⟩ := D.sm7 i p sq'
    exact hasLiftingProperty_mono_rlp_I u _ (rlp_I_of_kan_weak _ h1 (h2 (Or.inr inferInstance)))
  · intro hw
    have hc : trivialCofibrations M sq.ι := by
      rw [← fibrations_llp]
      intro X Y p hp
      have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
      let sq' := Functor.PullbackObjObj.ofHasPullback (sHomFunctor M) i p
      rw [tensorPushoutProduct_hasLiftingProperty_iff D sq sq']
      obtain ⟨h1, h2⟩ := D.sm7 i p sq'
      rcases hw with hi | hu
      · exact hasLiftingProperty_mono_rlp_I u _ (rlp_I_of_kan_weak _ h1 (h2 (Or.inl hi)))
      · exact hasLiftingProperty_trivCof_kan u hu _ h1
    rw [mem_trivialCofibrations_iff] at hc
    exact hc.2

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization
