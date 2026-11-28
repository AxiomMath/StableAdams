/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TotallySplit
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Devissage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ConstantDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DevissageStages
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame recursion step for `EtKill`, any frame rank

Frame data, with frame group `G ≃+ 𝔽_p^r`, under `IHk p (m + 1)` and `Pt(g)` surjective.

* **`frame_etKill`**: if the cokernel of the frame embedding `j_! j^* R ↪ π̄_* K` satisfies `EtKill` in degree
  `n + 1`, then `j_! j^* R` satisfies `EtKill` in degree `n + 2`. The two constant stages are killed by `etKill_push_rank`: the first with `S`, the second with `S ⧸ (δ)`. Then `etKill_devissage` applies to the
  pushed restriction sequence of `S ⧸ (δ)`.

This is the recursion step on degree for `j_!`-classes with frames of arbitrary rank. It leaves the cokernel, and
degree one.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
 StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)
  {p : ℕ} [Fact p.Prime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **The frame recursion step for `EtKill`.** -/
theorem frame_etKill (hIH : IHk p (m + 1)) (hgs : Function.Surjective (ptFunctor.map g)) {r : ℕ}
    (eG : G ≃+ (Fin r → ZMod p)) {n : ℕ} (hQ : EtKill (cokernel (frameEmbedBd δ g hS hden hfin R G τ)) (n + 1)) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) (n + 2) := by
  have := finiteType_model δ g hS hfin
  have h2 : EtKill (pushRestrSeq (bdIncl δ g hS) G (modelMap δ g hS)).X₂ (n + 2) := by
    let _ : Algebra (MvPolynomial (Fin m) ℂ) S := (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).toAlgebra
    have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) S :=
      IsScalarTower.of_algebraMap_eq fun r => ((modelPoly δ g hS).commutes r).symm
    have : Module.Finite (MvPolynomial (Fin m) ℂ) S := hfin
    exact etKill_push_rank hIH S (n + 1) r G eG
  have h3 : EtKill (pushRestrSeq (bdIncl δ g hS) G (modelMap δ g hS)).X₃ (n + 1) := by
    let _ : Algebra (MvPolynomial (Fin m) ℂ) (S ⧸ bdIdeal δ g hS) :=
      (bdPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S ⧸ bdIdeal δ g hS).toAlgebra
    let _ : Module (MvPolynomial (Fin m) ℂ) (S ⧸ bdIdeal δ g hS) := Algebra.toModule
    have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (S ⧸ bdIdeal δ g hS) :=
      IsScalarTower.of_algebraMap_eq fun r => ((bdPoly δ g hS).commutes r).symm
    have : Module.Finite (MvPolynomial (Fin m) ℂ) (S ⧸ bdIdeal δ g hS) := bdPoly_finite δ g hS hfin
    have : Algebra.FiniteType ℂ (S ⧸ bdIdeal δ g hS) :=
      Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
    exact etKill_push_rank hIH (S ⧸ bdIdeal δ g hS) n r G eG
  exact @etKill_devissage m _ (pushRestrSeq_shortExact (bdIncl δ g hS) G (modelMap δ g hS)
      (isFiniteClosed_modelMap δ g hS hfin) (isFiniteClosed_bdIncl δ g hS) (injective_bdIncl δ g hS)) _
    (frameEmbedBd δ g hS hden hfin R G τ) (mono_frameEmbedBd δ g hS hden hfin R G τ hgs) (n + 1) h2 h3 hQ

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
