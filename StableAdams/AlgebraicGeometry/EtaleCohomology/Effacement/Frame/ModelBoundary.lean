/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Embedding
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.Topology.Sheaves.ExtensionByZero.GlobalSections
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The boundary of the frame model as the points of `S ⧸ (δ)`

* `kernelCongr`, **`isIso_kernelCongr`** (generic): two morphisms out of `H` with the same stalkwise kernels have
  isomorphic kernels, through the actual lift of the inclusion.
* `bdIncl`, **`range_bdIncl`**, `isFiniteClosed_bdIncl`, `injective_bdIncl`: `AffPt(S ⧸ (δ)) ⟶ AffPt(S)` is a finite
  closed injection onto `π̄⁻¹{δ = 0}`.
* `bdPoly`, **`bdPoly_finite`**, **`bdIncl_comp_modelMap`**: `S ⧸ (δ)` is finite over `ℂ[x]`, and its points map to
  `ℂ^m` by the coordinates of `ℂ[x] ⟶ S ⧸ (δ)`.
* **`frameEmbedBd`**, **`mono_frameEmbedBd`**: the frame embedding, followed by `π̄_*` of the identification
  `j'_! G = ker(G ⟶ i'_* i'^* G) ≅ ker(G ⟶ (bdIncl)_* G)`. Its target is the kernel term of the pushed
  restriction sequence `0 ⟶ π̄_* K ⟶ π̄_* G ⟶ (bdIncl ≫ π̄)_* G ⟶ 0`, whose quotient term is by definition the
  finite pushforward of the constant sheaf `G` from `AffPt(S ⧸ (δ))`.
* `stalk_cUnit_eq_zero_iff`, `stalk_restrC_eq_zero_iff`, `bd_stalk_kernel`, `bdKerIso`: the two boundary
  descriptions have the same `j'_!`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {X : TopCat.{0}} {H A₁ A₂ : OSh X} (f₁ : H ⟶ A₁) (f₂ : H ⟶ A₂)
  (hf : ∀ (y : X) (t : (stalkG y).obj H), (stalkG y).map f₁ t = 0 ↔ (stalkG y).map f₂ t = 0)

include hf in
lemma kernelCongr_w : kernel.ι f₁ ≫ f₂ = 0 := by
  apply hom_eq_zero_of_stalk
  intro y t
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  apply (hf y _).1
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]
  rfl

/-- The comparison of kernels with the same stalkwise kernels. -/
def kernelCongr : kernel f₁ ⟶ kernel f₂ := kernel.lift f₂ (kernel.ι f₁) (kernelCongr_w f₁ f₂ hf)

/-- **Morphisms with the same stalkwise kernels have isomorphic kernels.** -/
theorem isIso_kernelCongr : IsIso (kernelCongr f₁ f₂ hf) := by
  have hι : ∀ y (t : (stalkG y).obj (kernel f₁)), (stalkG y).map (kernel.ι f₂)
      ((stalkG y).map (kernelCongr f₁ f₂ hf) t) = (stalkG y).map (kernel.ι f₁) t := fun y t => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernelCongr, kernel.lift_ι]
  have hb : ∀ y, Function.Bijective ((stalkG y).map (kernelCongr f₁ f₂ hf)) := fun y => by
    refine ⟨fun t₁ t₂ h => stalk_kernel_injective f₁ y ?_, fun s => ?_⟩
    · rw [← hι, ← hι, h]
    · have h2 : (stalkG y).map f₂ ((stalkG y).map (kernel.ι f₂) s) = 0 := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]
        rfl
      obtain ⟨t, ht⟩ := (stalk_kernel_exact f₁ y _).1 ((hf y _).2 h2)
      exact ⟨t, stalk_kernel_injective f₂ y ((hι y t).trans ht)⟩
  have h : ∀ y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (kernelCongr f₁ f₂ hf).hom) :=
    fun y => (ConcreteCategory.isIso_iff_bijective _).2 (hb y)
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    (kernel f₁ : TopCat.Sheaf _ X) (kernel f₂ : TopCat.Sheaf _ X) (kernelCongr f₁ f₂ hf) h

end generic

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)

/-- The ideal `(δ) ⊆ S`. -/
abbrev bdIdeal : Ideal S := Ideal.span {modelPoly δ g hS δ}

/-- **The boundary inclusion** `AffPt(S ⧸ (δ)) ⟶ AffPt(S)`. -/
abbrev bdIncl : TopCat.of (AffPt (S ⧸ bdIdeal δ g hS)) ⟶ TopCat.of (AffPt S) :=
  comapHom (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS))

/-- **Its image is `π̄⁻¹{δ = 0}`.** -/
theorem range_bdIncl (χ : AffPt S) :
    χ ∈ Set.range (bdIncl δ g hS) ↔ modelMap δ g hS χ ∉ (complOpen δ : Set (Fin m → ℂ)) := by
  have h := (AffPt.isClosedEmbedding_comap (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS)) Ideal.Quotient.mk_surjective).2
  change χ ∈ Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS))) ↔ _
  rw [h]
  change (∀ a ∈ RingHom.ker (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS)).toRingHom, χ a = 0) ↔
    ¬ (MvPolynomial.eval (AffPt.coordMap (modelPoly δ g hS) χ) δ ≠ 0)
  rw [not_not, ← AffPt.apply_q_eq_eval]
  constructor
  · intro hk
    exact hk _ (by
      change _ ∈ RingHom.ker (Ideal.Quotient.mk (bdIdeal δ g hS))
      rw [Ideal.mk_ker]
      exact Ideal.subset_span rfl)
  · intro h0 a ha
    change a ∈ RingHom.ker (Ideal.Quotient.mk (bdIdeal δ g hS)) at ha
    rw [Ideal.mk_ker] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, h0, mul_zero]

lemma isFiniteClosed_bdIncl : IsFiniteClosed (bdIncl δ g hS) :=
  isFiniteClosed_of_isClosedEmbedding
    (AffPt.isClosedEmbedding_comap (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS)) Ideal.Quotient.mk_surjective).1

lemma injective_bdIncl : Function.Injective (bdIncl δ g hS) :=
  injective_comapHom_quot (bdIdeal δ g hS)

/-- `ℂ[x] ⟶ S ⧸ (δ)`. -/
abbrev bdPoly : MvPolynomial (Fin m) ℂ →ₐ[ℂ] S ⧸ bdIdeal δ g hS :=
  (Ideal.Quotient.mkₐ ℂ (bdIdeal δ g hS)).comp (modelPoly δ g hS)

/-- **`S ⧸ (δ)` is finite over `ℂ[x]`.** -/
theorem bdPoly_finite (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite) :
    (bdPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S ⧸ bdIdeal δ g hS).Finite :=
  RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hfin

/-- **The boundary points map to `ℂ^m` by the coordinates of `ℂ[x] ⟶ S ⧸ (δ)`.** -/
theorem bdIncl_comp_modelMap (χ : AffPt (S ⧸ bdIdeal δ g hS)) :
    modelMap δ g hS (bdIncl δ g hS χ) = AffPt.coordMap (bdPoly δ g hS) χ :=
  rfl

variable (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

/-- **The stalkwise kernel of the unit** `H ⟶ i_* i^* H`: trivial along `range i`, everything off it. -/
theorem stalk_cUnit_eq_zero_iff {Z X : TopCat.{0}} (i : Z ⟶ X) (hi : IsFiniteClosed i) (H : OSh X) (y : X)
    (t : (stalkG y).obj H) : (stalkG y).map (cUnit i H) t = 0 ↔ (y ∈ Set.range i → t = 0) := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨fun h _ => stalk_cUnit_injective i H x (h.trans (map_zero _).symm),
      fun h => by rw [h ⟨x, rfl⟩, map_zero]⟩
  · have : IsEmpty (Fib i y) := ⟨fun x => hy ⟨x.1, x.2⟩⟩
    have e := isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj H) y
    exact ⟨fun _ h => absurd h hy, fun _ => (e.eq_of_tgt ((stalkG y).map (cUnit i H)) 0).symm ▸ rfl⟩

/-- **The stalkwise kernel of `restrC`** is that of the unit. -/
theorem stalk_restrC_eq_zero_iff {Z X : TopCat.{0}} (i : Z ⟶ X) (M : AddCommGrpCat.{0}) (y : X)
    (t : (stalkG y).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) :
    (stalkG y).map (restrC i M) t = 0 ↔ (stalkG y).map (cUnit i _) t = 0 := by
  have hinj : Function.Injective ((stalkG y).map ((oPush i).map (constPullIso i M).hom)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  unfold restrC
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

/-- The two descriptions of the boundary have the same stalkwise kernels on `G`. -/
theorem bd_stalk_kernel (y : TopCat.of (AffPt S))
    (t : (stalkG y).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj G)) :
    (stalkG y).map (cUnit (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS))
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj G)) t = 0 ↔
      (stalkG y).map (restrC (bdIncl δ g hS) G) t = 0 := by
  rw [stalk_restrC_eq_zero_iff, stalk_cUnit_eq_zero_iff _ (isFiniteClosed_of_isClosedEmbedding
      ((complOpen δ).isOpen.isClosed_compl.preimage (modelMap δ g hS).hom.continuous).isClosedEmbedding_subtypeVal),
    stalk_cUnit_eq_zero_iff _ (isFiniteClosed_bdIncl δ g hS), range_bdIncl]
  have hr : y ∈ Set.range (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS)) ↔
      modelMap δ g hS y ∉ (complOpen δ : Set (Fin m → ℂ)) := by
    rw [preIncl_range]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [hr]

set_option maxHeartbeats 1600000 in
/-- **`j'_! G` is the kernel of the restriction to the points of `S ⧸ (δ)`.** -/
def bdKerIso : kernel (cUnit (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS))
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj G)) ≅
    kernel (restrC (bdIncl δ g hS) G) :=
  have := @isIso_kernelCongr (TopCat.of (AffPt S)) _ _ _ _ _ (bd_stalk_kernel δ g hS G)
  asIso (@kernelCongr (TopCat.of (AffPt S)) _ _ _ _ _ (bd_stalk_kernel δ g hS G))

/-- **The frame embedding into the pushed restriction sequence of `S ⧸ (δ)`.** -/
def frameEmbedBd :
    kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R) ⟶
      (pushRestrSeq (bdIncl δ g hS) G (modelMap δ g hS)).X₁ :=
  frameEmbed δ g hS hden hfin R G τ ≫ (oPush (modelMap δ g hS)).map (bdKerIso δ g hS G).hom

/-- **It is a monomorphism** when `Pt(g)` is surjective. -/
theorem mono_frameEmbedBd (hgs : Function.Surjective (ptFunctor.map g)) :
    Mono (frameEmbedBd δ g hS hden hfin R G τ) := by
  have h1 := mono_frameEmbed δ g hS hden hfin R G τ hgs
  have h2 : Mono ((oPush (modelMap δ g hS)).map (bdKerIso δ g hS G).hom) := inferInstance
  exact @mono_comp _ _ _ _ _ _ h1 _ h2

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
