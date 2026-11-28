/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.CokernelReduction
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cokernel of the frame embedding is again an extension by zero

* `stalk_cokernel_eq_zero` (generic): if the stalks of `B` vanish at `y`, so do those of `coker (A ⟶ B)`.
* **`isIso_jShriek_ι_of_stalk`** (generic): if the stalks of `H` vanish along `range i`, then
  `j_! j^* H ⟶ H` is an isomorphism.
* **`isIso_frameCoker_ι`**: the cokernel `Q` of the frame embedding `j_! j^* R ↪ π̄_* K` has vanishing stalks along
  `{δ = 0}`, since `π̄_* K` does. Hence `Q = j_! j^* Q`.
* **`frame_etKill_coker`**: so `frame_etKill` takes as input `EtKill` of `j_! j^* Q`, the same kind of sheaf
  as `j_! j^* R`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
 StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Cokernels inherit vanishing stalks.** -/
theorem stalk_cokernel_eq_zero {X : TopCat.{0}} {A B : OSh X} (φ : A ⟶ B) (y : X)
    (hB : ∀ t : (stalkG y).obj B, t = 0) (t : (stalkG y).obj (cokernel φ)) : t = 0 := by
  have he : Epi (cokernel.π φ) := inferInstance
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π φ).hom) :=
    @epi_stalk_of_epi _ (B : TopCat.Sheaf AddCommGrpCat.{0} X) (cokernel φ : TopCat.Sheaf _ X) (cokernel.π φ) he y
  obtain ⟨s, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hepi t
  change (stalkG y).map (cokernel.π φ) s = 0
  rw [hB s, map_zero]

/-- **`j_! j^* H ⟶ H` is an isomorphism when `H` has vanishing stalks along `Z`.** -/
theorem isIso_jShriek_ι_of_stalk {Z X : TopCat.{0}} (i : Z ⟶ X) (hi : IsFiniteClosed i) (H : OSh X)
    (hH : ∀ (x : Z) (t : (stalkG (i x)).obj H), t = 0) : IsIso (kernel.ι (cUnit i H)) := by
  have h : ∀ y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (kernel.ι (cUnit i H)).hom) := by
    intro y
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨fun t₁ t₂ _ => (stalk_jShriek_eq_zero i H x t₁).trans (stalk_jShriek_eq_zero i H x t₂).symm,
        fun t => ⟨0, (map_zero _).trans (hH x t).symm⟩⟩
    · exact stalk_kernel_ι_bijective_off i hi H y hy
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    (kernel (cUnit i H) : TopCat.Sheaf _ X) (H : TopCat.Sheaf _ X) (kernel.ι (cUnit i H)) h


variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

set_option maxHeartbeats 1600000 in
/-- **The cokernel of the frame embedding is its own `j_! j^*`.** -/
theorem isIso_frameCoker_ι :
    IsIso (kernel.ι (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)
      (cokernel (frameEmbedBd δ g hS hden hfin R G τ)))) := by
  have hi : IsFiniteClosed (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) :=
    isFiniteClosed_of_isClosedEmbedding (complOpen δ).isOpen.isClosed_compl.isClosedEmbedding_subtypeVal
  refine isIso_jShriek_ι_of_stalk _ hi _ fun x t => stalk_cokernel_eq_zero _ _ (fun s => ?_) t
  have hinj : Function.Injective ((stalkG ((zIncl (Bs := TopCat.of (Fin m → ℂ))
      (complOpen δ : Set (Fin m → ℂ))ᶜ) x)).map ((oPush (modelMap δ g hS)).map (bdKerIso δ g hS G).inv)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  apply hinj
  refine Eq.trans ?_ (map_zero _).symm
  exact stalk_push_jShriek_eq_zero (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)
    (modelMap δ g hS) (preIncl _ (modelMap δ g hS)) (isFiniteClosed_modelMap δ g hS hfin)
    (preIncl_range (modelMap δ g hS)) _ _ ⟨x, rfl⟩ _

/-- **The frame recursion step with the cokernel in `j_! j^*` form.** -/
theorem frame_etKill_coker {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1))
    (hgs : Function.Surjective (ptFunctor.map g)) {r : ℕ} (eG : G ≃+ (Fin r → ZMod p)) {n : ℕ}
    (hQ : EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)
      (cokernel (frameEmbedBd δ g hS hden hfin R G τ)))) (n + 1)) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) (n + 2) := by
  have := isIso_frameCoker_ι δ g hS hden hfin R G τ
  exact frame_etKill δ g hS hden hfin R G τ hIH hgs eG (etKill_of_iso (asIso (kernel.ι (cUnit
    (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)
      (cokernel (frameEmbedBd δ g hS hden hfin R G τ))))) hQ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
