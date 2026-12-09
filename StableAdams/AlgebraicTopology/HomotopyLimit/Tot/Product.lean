module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancyComparison
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products of weak equivalences; products of Reedy fibrant objects

* `isWeakEquivalence_whiskerRight`, `isWeakEquivalence_whiskerLeft`,
  `isWeakEquivalence_tensorHom`: for every simplicial set `K`, `X ↦ X × K` preserves
  Kan–Quillen weak equivalences (`StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`), hence so do binary
  products of maps; no Kan hypotheses. Proof: factor `f = p ∘ i` with `i` anodyne and `p` a Kan
  fibration (so a trivial fibration); `i × K` is anodyne and `p × K` is a base change of `p`.
* `isFibrant_tensor`: the objectwise product of two Reedy fibrant cosimplicial simplicial
  sets is Reedy fibrant (the Reedy model structure).
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet SSet.modelCategoryQuillen

lemma isPullback_whiskerRight {X X' : SSet.{u}} (p : X ⟶ X') (K : SSet.{u}) :
    IsPullback (fst X K) (p ▷ K) p (fst X' K) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, k⟩
    rfl
  · rintro ⟨x, k⟩ ⟨y, l⟩ ⟨h₁, h₂⟩
    have h₂' := congrArg Prod.snd h₂
    exact Prod.ext h₁ h₂'
  · intro x z h
    exact ⟨(x, z.2), rfl, Prod.ext h rfl⟩

lemma isPullback_whiskerLeft {X X' : SSet.{u}} (p : X ⟶ X') (K : SSet.{u}) :
    IsPullback (snd K X) (K ◁ p) p (snd K X') := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨k, x⟩
    rfl
  · rintro ⟨k, x⟩ ⟨l, y⟩ ⟨h₁, h₂⟩
    have h₂' := congrArg Prod.fst h₂
    exact Prod.ext h₂' h₁
  · intro x z h
    exact ⟨(z.1, x), rfl, Prod.ext rfl h⟩

lemma rlp_I_of_fibration_weak {X Y : SSet.{u}} (p : X ⟶ Y) (hp : J.rlp p)
    (hw : SSetW.IsWeakEquivalence p) : I.rlp p :=
  keyFacts.trivialFibration_of_fibration p hp hw

/-- Factorization `f = i ≫ p`, `i` anodyne, `p` a Kan fibration and a weak equivalence. -/
lemma exists_anodyne_factorization {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence f) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ anodyneExtensions i ∧ I.rlp p := by
  let d := MorphismProperty.factorizationData anodyneExtensions.{u} (fibrations SSet.{u}) f
  have hi : SSetW.IsWeakEquivalence d.i := anodyneExtensions_le_weakEquivalences _ d.hi
  have hp : SSetW.IsWeakEquivalence d.p :=
    SSetW.IsWeakEquivalence.of_comp_right hi (by rw [d.fac]; exact hf)
  have hJ : J.rlp d.p := (modelCategoryQuillen.fibration_iff d.p).1 ⟨d.hp⟩
  exact ⟨d.Z, d.i, d.p, d.fac, d.hi, rlp_I_of_fibration_weak d.p hJ hp⟩

/-- **`X ↦ X × K` preserves weak equivalences.** -/
theorem isWeakEquivalence_whiskerRight {X X' : SSet.{u}} (f : X ⟶ X')
    (hf : SSetW.IsWeakEquivalence f) (K : SSet.{u}) : SSetW.IsWeakEquivalence (f ▷ K) := by
  obtain ⟨Z, i, p, rfl, hi, hp⟩ := exists_anodyne_factorization f hf
  rw [comp_whiskerRight]
  refine SSetW.IsWeakEquivalence.comp
    (anodyneExtensions_le_weakEquivalences _ (anodyneExtensions.whiskerRight hi K)) ?_
  exact rlp_I_le_weakEquivalences _
    (MorphismProperty.of_isPullback (isPullback_whiskerRight p K) hp)

/-- **`X ↦ K × X` preserves weak equivalences.** -/
theorem isWeakEquivalence_whiskerLeft {X X' : SSet.{u}} (f : X ⟶ X')
    (hf : SSetW.IsWeakEquivalence f) (K : SSet.{u}) : SSetW.IsWeakEquivalence (K ◁ f) := by
  obtain ⟨Z, i, p, rfl, hi, hp⟩ := exists_anodyne_factorization f hf
  rw [whiskerLeft_comp]
  refine SSetW.IsWeakEquivalence.comp
    (anodyneExtensions_le_weakEquivalences _ (anodyneExtensions.whiskerLeft hi K)) ?_
  exact rlp_I_le_weakEquivalences _
    (MorphismProperty.of_isPullback (isPullback_whiskerLeft p K) hp)

/-- **Binary products of weak equivalences are weak equivalences**, with no Kan hypotheses. -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : SSetW.IsWeakEquivalence f) (hg : SSetW.IsWeakEquivalence g) :
    SSetW.IsWeakEquivalence (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (isWeakEquivalence_whiskerRight f hf Y).comp (isWeakEquivalence_whiskerLeft g hg X')

/-! ### Products of Reedy fibrant cosimplicial objects -/

section Reedy

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

/-- **Products of Reedy fibrant objects are Reedy fibrant.** -/
theorem isFibrant_tensor {Z Z' : CosimplicialObject SSet.{u}}
    (hZ : IsFibrant (toReedy Z)) (hZ' : IsFibrant (toReedy Z')) : IsFibrant (toReedy (Z ⊗ Z')) := by
  let f₁ : toReedy (Z ⊗ Z') ⟶ toReedy Z := fst Z Z'
  let f₂ : toReedy (Z ⊗ Z') ⟶ toReedy Z' := snd Z Z'
  have hc : IsLimit (BinaryFan.mk f₁ f₂) := CartesianMonoidalCategory.tensorProductIsBinaryProduct Z Z'
  have hpb := IsPullback.of_isLimit_binaryFan_of_isTerminal hc terminalIsTerminal
  have hsnd : Fibration f₂ := by
    rw [isFibrant_iff, HomotopicalAlgebra.fibration_iff] at hZ
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.of_isPullback hpb hZ
  have := hZ'
  exact isFibrant_of_fibration f₂

end Reedy

end StableAdams.ArithmeticFractureSquare.AffineProducts
