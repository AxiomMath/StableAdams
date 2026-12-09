/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.CokernelFiniteStalk
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Existence
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.CokernelExtensionByZero
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame degree recursion for `j_! j^*` of local systems on `{δ ≠ 0}`

* `FrameLocSys p δ F`: the germ maps of `F` are bijective on a basis of contractible opens of `{δ ≠ 0}`, and its
  stalks over `{δ ≠ 0}` are finite and killed by `p`.
* **`frameCoker_frameLocSys`**: the cokernel of the frame embedding `j_! j^* R ↪ π̄_*(j'_! G)` is again
  a `FrameLocSys` (`frameCokerOf_germ_bijective`, `frameCoker_stalk_finite`, `frameCoker_stalk_nsmul`).
* **`jShriek_etKill_succ`**: under `IHk p (m + 1)`, if `EtKill (j_! j^* Q) (n + 1)` holds for every `FrameLocSys`
  `Q`, then `EtKill (j_! j^* R) (n + 2)` holds for every `FrameLocSys` `R`: an algebraic frame cover of `R`
  (`exists_frame_of_locSys`), its finite model (`exists_frame_model`), and `frame_etKill_coker`.
* **`jShriek_etKill_of_one`**: hence the degree-one case for all `FrameLocSys` gives `EtKill (j_! j^* R) (n + 1)` in
  every positive degree.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (p : ℕ) (δ : MvPolynomial (Fin m) ℂ)

/-- **Local systems on `{δ ≠ 0}` with finite `p`-torsion stalks.** -/
def FrameLocSys (F : OSh (TopCat.of (Fin m → ℂ))) : Prop :=
  ∃ Bs : Set (Opens (TopCat.of (Fin m → ℂ))), Bs ⊆ contrOpens (complOpen δ) ∧
    (∀ y ∈ complOpen δ, ∀ W' : Opens (TopCat.of (Fin m → ℂ)), y ∈ W' → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W') ∧
    (∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ F.obj U y hy)) ∧
    (∀ y ∈ complOpen δ, Finite ((stalkG y).obj F)) ∧
    (∀ y ∈ complOpen δ, ∀ t : (stalkG y).obj F, p • t = 0)

/-- **The frame cokernel is again a `FrameLocSys`.** -/
theorem frameCoker_frameLocSys [Fact p.Prime] {W : Over SpecC} [IsAffine W.left] (g : W ⟶ specOver (Localization.Away δ))
    [AlgebraicGeometry.IsFinite g.left] [Etale g.left] {S : Subalgebra ℂ (ZAlg W)}
    (hS : (polyHom δ g).range ≤ S) (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
    (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite) (R : OSh (TopCat.of (Fin m → ℂ)))
    (G : AddCommGrpCat.{0}) {r : ℕ} (eG : G ≃+ (Fin r → ZMod p))
    (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)
    (hR : FrameLocSys p δ R) : FrameLocSys p δ (cokernel (frameEmbedBd δ g hS hden hfin R G τ)) := by
  obtain ⟨Bs, hBs, hbasis, hbij, -, -⟩ := hR
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite G := Finite.of_equiv _ eG.toEquiv.symm
  have hG : ∀ c : G, p • c = 0 := fun c => eG.injective (by
    rw [map_nsmul, map_zero]
    funext i
    simp)
  refine ⟨frameBasisOf δ g hS G Bs, fun U hU => hBs hU.1,
    frameBasisOf_basis δ g hS hden G Bs hfin hBs hbasis,
    frameCokerOf_germ_bijective δ g hS hden G Bs hfin R τ hBs hbasis hbij,
    fun y _ => frameCoker_stalk_finite δ g hS hden G hfin R τ y,
    fun y _ t => frameCoker_stalk_nsmul δ g hS hden G hfin R τ p hG y t⟩

/-- **The frame degree step.** -/
theorem jShriek_etKill_succ [Fact p.Prime] (hIH : IHk p (m + 1)) (hδ : δ ≠ 0) {n : ℕ}
    (ih : ∀ Q : OSh (TopCat.of (Fin m → ℂ)), FrameLocSys p δ Q →
      EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Q)) (n + 1))
    (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) (n + 2) := by
  obtain ⟨Bs, hBs, hbasis, hbij, hfin, htor⟩ := hR
  obtain ⟨r, W, g, hWa, hgf, hge, hgs, ⟨τ⟩⟩ := exists_frame_of_locSys δ p hδ R Bs hBs hbasis hbij hfin htor
  have : IsAffine W.left := hWa
  have : AlgebraicGeometry.IsFinite g.left := hgf
  have : Etale g.left := hge
  obtain ⟨S, hS, hfinS, hden⟩ := exists_frame_model δ g
  exact frame_etKill_coker δ g hS hden hfinS R (AddCommGrpCat.of (Fin r → ZMod p)) τ hIH hgs (AddEquiv.refl _)
    (ih _ (frameCoker_frameLocSys p δ g hS hden hfinS R _ (AddEquiv.refl _) τ
      ⟨Bs, hBs, hbasis, hbij, hfin, htor⟩))

/-- **The degree-one case for all `FrameLocSys` gives every positive degree.** -/
theorem jShriek_etKill_of_one [Fact p.Prime] (hIH : IHk p (m + 1)) (hδ : δ ≠ 0)
    (h1 : ∀ Q : OSh (TopCat.of (Fin m → ℂ)), FrameLocSys p δ Q →
      EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Q)) 1)
    (n : ℕ) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) :
    EtKill (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)) (n + 1) := by
  induction n generalizing R with
  | zero => exact h1 R hR
  | succ n ih => exact jShriek_etKill_succ p δ hIH hδ (fun Q hQ => ih Q hQ) R hR

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
