/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.Topology.Sheaves.ExtensionByZero.FiniteDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConnectingClass
public import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Embedding

@[expose] public section

/-!
# The dévissage of a class along a monomorphism into a short exact sequence

* `kill_of_remainder_kill` (generic): for `0 ⟶ A ⟶ B ⟶ C ⟶ 0` short exact, if the image in `B` of a class of `A` dies
  along `h₁`, there is a class `b` of `h₁^* C` of one degree lower such that the class of `A` dies along `h₂ ≫ h₁`
  for every `h₂` along which `b` dies.
* **`kill_devissage`** (generic): for a monomorphism `f : A ⟶ S.X₁` into a short exact `S`, a class of `A` whose image
  in `S.X₂` dies along `h₁` dies along `h₃ ≫ h₂ ≫ h₁` as soon as two remainders of one degree lower die. The first
  remainder lives on `h₁^* S.X₃` and dies along `h₂`; the second lives on the pullback of `coker f` and dies along `h₃`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {X Y₁ : TopCat.{0}}

/-- **Killing the remainder kills the class.** -/
theorem kill_of_remainder_kill {S : ShortComplex (OSh X)} (hS : S.ShortExact) {n : ℕ}
    (e : Ext.{0} (topFree X) S.X₁ (n + 1)) (h₁ : Y₁ ⟶ X)
    (he : pullTop h₁ (e.comp (Ext.mk₀ S.f) (add_zero _)) = 0) :
    ∃ b : Ext.{0} (topFree Y₁) ((oPull h₁).obj S.X₃) n,
      ∀ {Y₂ : TopCat.{0}} (h₂ : Y₂ ⟶ Y₁), pullTop h₂ b = 0 → pullTop (h₂ ≫ h₁) e = 0 := by
  obtain ⟨b, hb⟩ := pullTop_remainder hS e h₁ he
  refine ⟨b, fun h₂ hb0 => ?_⟩
  rw [← pullTop_comp_eq_zero_iff, ← hb]
  have k := pullTop_comp_extClass h₂ (hS.map_of_exact (oPull h₁))
    (show Ext.{0} (topFree Y₁) (S.map (oPull h₁)).X₃ n from b)
  refine k.trans ?_
  change (pullTop h₂ b).comp _ rfl = 0
  rw [hb0]
  apply Ext.zero_comp

/-- **The three-stage dévissage along a monomorphism into a short exact sequence.** -/
theorem kill_devissage {S : ShortComplex (OSh X)} (hS : S.ShortExact) {A : OSh X} (f : A ⟶ S.X₁) [Mono f]
    {n : ℕ} (e : Ext.{0} (topFree X) A (n + 1)) (h₁ : Y₁ ⟶ X)
    (he : pullTop h₁ (e.comp (Ext.mk₀ (f ≫ S.f)) (add_zero _)) = 0) :
    ∃ b₁ : Ext.{0} (topFree Y₁) ((oPull h₁).obj S.X₃) n,
      ∀ {Y₂ : TopCat.{0}} (h₂ : Y₂ ⟶ Y₁), pullTop h₂ b₁ = 0 →
        ∃ b₂ : Ext.{0} (topFree Y₂) ((oPull (h₂ ≫ h₁)).obj (cokernel f)) n,
          ∀ {Y₃ : TopCat.{0}} (h₃ : Y₃ ⟶ Y₂), pullTop h₃ b₂ = 0 → pullTop (h₃ ≫ h₂ ≫ h₁) e = 0 := by
  have he' : pullTop h₁ ((e.comp (Ext.mk₀ f) (add_zero _)).comp (Ext.mk₀ S.f) (add_zero _)) = 0 := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    exact he
  obtain ⟨b₁, hb₁⟩ := kill_of_remainder_kill hS _ h₁ he'
  refine ⟨b₁, fun h₂ hb₁0 => ?_⟩
  have hT : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
  exact kill_of_remainder_kill hT e (h₂ ≫ h₁) (hb₁ h₂ hb₁0)

end generic

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
